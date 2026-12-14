import AmericanPut.Analysis.ComplexNormalCDF
import AmericanPut.Analysis.InitialContinuation
import AmericanPut.Analysis.LogStockPremium
import AmericanPut.Analysis.NormalizationTransfer
import AmericanPut.Analysis.SectorIntegral

/-!
# Analyticity of the fixed-stock price

The exercise-premium price equals the payoff on the exercise side. On the
continuation side local complex Gaussian integral estimates prove that the price
is analytic. An analytic differential equation therefore propagates to late times.
-/

namespace AmericanPut

open Filter Set
open scoped Topology

/-- The positive maturities for which a fixed stock price lies in continuation. -/
def continuationMaturities (b : ℝ → ℝ) (stock : ℝ) : Set ℝ :=
  {t | 0 < t ∧ b t < stock}

theorem isOpen_continuationMaturities {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (stock : ℝ) : IsOpen (continuationMaturities b stock) := by
  refine isOpen_iff_mem_nhds.mpr fun t ht ↦ ?_
  have ht' : 0 < t := ht.1
  have hc : ContinuousAt b t := (hb.continuous t ht'.le).continuousAt (Ici_mem_nhds ht')
  exact (show ∀ᶠ u in 𝓝 t, 0 < u from Ioi_mem_nhds ht').and
    (hc.eventually_lt continuousAt_const ht.2)

theorem convex_continuationMaturities {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (stock : ℝ) : Convex ℝ (continuationMaturities b stock) := by
  apply convex_iff_ordConnected.mpr
  refine ⟨fun a ha c _ t ht ↦ ?_⟩
  have ht' : 0 < t := ha.1.trans_le ht.1
  exact ⟨ht', (hb.antitone ha.1.le ht'.le ht.1).trans_lt ha.2⟩

theorem eventually_mem_continuationMaturities {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {stock : ℝ} (hstock : perpetualBoundary p < stock) :
    ∀ᶠ t in atTop, t ∈ continuationMaturities b stock :=
  (eventually_gt_atTop 0).and (hb.perpetual.eventually_lt tendsto_const_nhds hstock)

/-- The exact premium representation gives the intrinsic payoff at positive exercise maturities. -/
theorem premiumPut_eq_sub_of_le_exerciseBoundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {stock t : ℝ} (hstock : 0 < stock) (ht : 0 < t)
    (hstop : stock ≤ b t) : premiumPut p b stock t = p.strike - stock := by
  let s := diffusionTimeScale p * t
  let x := Real.log (stock / p.strike)
  have hs : 0 < s := mul_pos (diffusionTimeScale_pos p) ht
  have htime : s / diffusionTimeScale p = t := by
    dsimp [s]
    field_simp [(diffusionTimeScale_pos p).ne']
  have hlog : x ≤ logStockBoundary p b s := by
    rw [logStockBoundary, htime]
    exact Real.log_le_log (div_pos hstock p.strike_pos)
      (div_le_div_of_nonneg_right hstop p.strike_pos.le)
  have h := logStockPremium_eq_payoff_of_le_logStockBoundary hb hs hlog
  rw [logStockPremium_eq, htime] at h
  have hexp : Real.exp x = stock / p.strike := Real.exp_log (div_pos hstock p.strike_pos)
  have hS : p.strike * (stock / p.strike) = stock := by field_simp [p.strike_pos.ne']
  rw [hexp, hS, max_eq_left] at h
  · have h' : premiumPut p b stock t / p.strike = (p.strike - stock) / p.strike := by
      simpa only [sub_div, div_self p.strike_pos.ne'] using h
    exact (div_left_inj₀ p.strike_pos.ne').mp h'
  · exact sub_nonneg.mpr ((div_le_one p.strike_pos).mpr (hstop.trans (hb.interior _ ht).2.le))

/-- An analytic differential relation on an open subset of the continuation
interval holds eventually if the stock price exceeds the perpetual threshold. -/
theorem premiumPut_relation_eventually_atTop {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {stock : ℝ} (hstock : perpetualBoundary p < stock)
    (hA : AnalyticOnNhd ℝ (premiumPut p b stock) (continuationMaturities b stock))
    {I : Set ℝ} (hI : IsOpen I) (hInonempty : I.Nonempty) (hsub : I ⊆ continuationMaturities b stock)
    {n : ℕ} (P : MvPolynomial (Fin (n + 2)) ℂ)
    (hEq : EqOn (evalDifferentialPolynomial P (premiumPut p b stock)) 0 I) :
    ∀ᶠ t in atTop, evalDifferentialPolynomial P (premiumPut p b stock) t = 0 := by
  obtain ⟨t, ht⟩ := hInonempty
  have hP : AnalyticOnNhd ℝ (evalDifferentialPolynomial P (premiumPut p b stock))
      (continuationMaturities b stock) := fun s hs ↦ analyticAt_evalDifferentialPolynomial (hA s hs) P
  have hall := hP.eqOn_of_preconnected_of_eventuallyEq (fun _ _ ↦ analyticAt_const)
    (convex_continuationMaturities hb stock).isPreconnected (hsub ht)
    (Filter.mem_of_superset (hI.mem_nhds ht) hEq)
  exact (eventually_mem_continuationMaturities hb hstock).mono (fun _ hs ↦ hall hs)

end AmericanPut

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ComplexOrder Interval Topology

set_option maxHeartbeats 1000000

private noncomputable def complexPutArgument (p : Parameters) (stock : ℝ) (level z : ℂ) : ℂ :=
  (level - (Real.log stock : ℂ) - ((p.rate - p.volatility ^ 2 / 2 : ℝ) : ℂ) * z) /
    ((p.volatility : ℂ) * Complex.sqrt z)

private theorem analyticAt_complexPutArgument {p : Parameters} {stock : ℝ}
    {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hpos : 0 < (g z).re) : AnalyticAt ℂ (fun w ↦ complexPutArgument p stock (f w) (g w)) z := by
  have hg₀ : g z ∈ slitPlane := Or.inl hpos
  have hsqrt := (analyticAt_complexSqrt hg₀).comp hg
  have hden : (p.volatility : ℂ) * Complex.sqrt (g z) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast p.volatility_pos.ne')
      (Complex.ne_zero_of_re_pos (complexSqrt_re_pos hg₀))
  exact ((hf.sub analyticAt_const).sub (analyticAt_const.mul hg)).div
    (analyticAt_const.mul hsqrt) hden

private theorem continuousAt_complexPutArgument {X : Type*} [TopologicalSpace X]
    {p : Parameters} {stock : ℝ} {f g : X → ℂ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hpos : 0 < (g x).re) :
    ContinuousAt (fun y ↦ complexPutArgument p stock (f y) (g y)) x := by
  have hg₀ : g x ∈ slitPlane := Or.inl hpos
  have hsqrt := (analyticAt_complexSqrt hg₀).continuousAt.comp hg
  have hden : (p.volatility : ℂ) * Complex.sqrt (g x) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast p.volatility_pos.ne')
      (Complex.ne_zero_of_re_pos (complexSqrt_re_pos hg₀))
  exact ((hf.sub continuousAt_const).sub (continuousAt_const.mul hg)).div
    (continuousAt_const.mul hsqrt) hden

private theorem complexPutArgument_real {p : Parameters} {stock level t : ℝ}
    (hstock : 0 < stock) (hl : 0 < level) (ht : 0 < t) :
    complexPutArgument p stock (Real.log level : ℂ) (t : ℂ) = ((-d₂ p stock level t : ℝ) : ℂ) := by
  rw [complexPutArgument, complexSqrt_ofReal_nonneg ht.le, d₂, Real.log_div hstock.ne' hl.ne']
  push_cast
  ring

private noncomputable def complexDiscountedCDF (p : Parameters) (stock : ℝ) (level z : ℂ) : ℂ :=
  Complex.exp (-(p.rate : ℂ) * z) * complexNormalCDF (complexPutArgument p stock level z)

private theorem analyticAt_complexDiscountedCDF {p : Parameters} {stock : ℝ}
    {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hpos : 0 < (g z).re) : AnalyticAt ℂ (fun w ↦ complexDiscountedCDF p stock (f w) (g w)) z := by
  exact (analyticAt_cexp.comp (analyticAt_const.mul hg)).mul
    ((analyticAt_complexNormalCDF _).comp (analyticAt_complexPutArgument hf hg hpos))

private theorem continuousAt_complexDiscountedCDF {X : Type*} [TopologicalSpace X]
    {p : Parameters} {stock : ℝ} {f g : X → ℂ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hpos : 0 < (g x).re) :
    ContinuousAt (fun y ↦ complexDiscountedCDF p stock (f y) (g y)) x := by
  exact (continuous_exp.continuousAt.comp (continuousAt_const.mul hg)).mul
    ((analyticAt_complexNormalCDF _).continuousAt.comp (continuousAt_complexPutArgument hf hg hpos))

private theorem complexDiscountedCDF_real {p : Parameters} {stock level t : ℝ}
    (hstock : 0 < stock) (hl : 0 < level) (ht : 0 < t) :
    complexDiscountedCDF p stock (Real.log level : ℂ) (t : ℂ) =
      ((Real.exp (-p.rate * t) * normalCDF (-d₂ p stock level t) : ℝ) : ℂ) := by
  rw [complexDiscountedCDF, complexPutArgument_real hstock hl ht, complexNormalCDF_ofReal]
  push_cast
  rfl

private theorem analyticAt_europeanPut {p : Parameters} {stock t : ℝ}
    (hstock : 0 < stock) (ht : 0 < t) : AnalyticAt ℝ (europeanPut p stock) t := by
  let Q := complexPutArgument p stock (Real.log p.strike : ℂ)
  let E := fun z : ℂ ↦ (p.strike : ℂ) * complexDiscountedCDF p stock (Real.log p.strike : ℂ) z -
    (stock : ℂ) * complexNormalCDF (Q z - (p.volatility : ℂ) * Complex.sqrt z)
  have ht' : 0 < (t : ℂ).re := by simpa
  have hQ : AnalyticAt ℂ Q (t : ℂ) := analyticAt_complexPutArgument analyticAt_const analyticAt_id ht'
  have hE : AnalyticAt ℂ E (t : ℂ) := by
    refine (analyticAt_const.mul (analyticAt_complexDiscountedCDF analyticAt_const analyticAt_id ht')).sub
      (analyticAt_const.mul ((analyticAt_complexNormalCDF _).comp (hQ.sub
        (analyticAt_const.mul (analyticAt_complexSqrt (Or.inl ht'))))))
  refine analyticAt_real_of_complex_extension (r := t / 2) (half_pos ht) hE ?_
  intro x hx
  have hx' : 0 < x := by linarith [hx.1]
  have harg : Q (x : ℂ) - (p.volatility : ℂ) * Complex.sqrt (x : ℂ) =
      ((-d₁ p stock p.strike x : ℝ) : ℂ) := by
    rw [show Q (x : ℂ) = _ from complexPutArgument_real hstock p.strike_pos hx',
      complexSqrt_ofReal_nonneg hx'.le, d₁]
    push_cast
    ring
  change (europeanPut p stock x : ℂ) = E (x : ℂ)
  simp only [E, harg, complexNormalCDF_ofReal, complexDiscountedCDF_real hstock p.strike_pos hx', europeanPut]
  push_cast
  ring

private theorem premiumIntegrand_intervalIntegrable {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {stock t : ℝ} (hstock : 0 < stock) (ht : 0 < t) :
    IntervalIntegrable (fun τ ↦ Real.exp (-p.rate * τ) * normalCDF (-d₂ p stock (b (t - τ)) τ))
      volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  let S := Ioc (0 : ℝ) t
  have hb₀ : ContinuousOn (fun τ : ℝ ↦ b (t - τ)) S := hb.continuous.comp
    (continuous_const.sub continuous_id).continuousOn (fun _ h ↦ sub_nonneg.mpr h.2)
  have hpos (τ : ℝ) (hτ : τ ∈ S) : 0 < b (t - τ) :=
    boundary_pos_of_nonneg hb (sub_nonneg.mpr hτ.2)
  have hcont : ContinuousOn (fun τ ↦ Real.exp (-p.rate * τ) * normalCDF (-d₂ p stock (b (t - τ)) τ)) S := by
    have hcdf : Continuous normalCDF := continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_normalCDF x).continuousAt
    have hlog := (continuousOn_const.div hb₀ (fun y hy ↦ (hpos y hy).ne')).log
      (fun y hy ↦ (div_pos hstock (hpos y hy)).ne')
    have hden : Continuous (fun τ : ℝ ↦ p.volatility * Real.sqrt τ) := by fun_prop
    have hnum : Continuous fun τ : ℝ ↦ (p.rate - p.volatility ^ 2 / 2) * τ := by fun_prop
    have harg := ((hlog.add hnum.continuousOn).div hden.continuousOn
      (fun τ hτ ↦ (mul_pos p.volatility_pos (Real.sqrt_pos.mpr hτ.1)).ne')).neg
    exact ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-p.rate * τ)).continuousOn).mul
      (hcdf.comp_continuousOn harg)
  refine (integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := S) (hs := by simp [S])).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hExp : Real.exp (-p.rate * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.rate_pos, hτ.1])
  change ‖Real.exp (-p.rate * τ) * normalCDF (-d₂ p stock (b (t - τ)) τ)‖ ≤ 1
  unfold normalCDF
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (cdf_nonneg _ _))]
  exact (mul_le_mul_of_nonneg_right hExp (cdf_nonneg _ _)).trans (by simpa using cdf_le_one _ _)

private theorem earlyPremium_analytic {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {stock A : ℝ} (hA : 0 ≤ A) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ v in (0 : ℝ)..A,
      complexDiscountedCDF p stock ((Real.log (b v) : ℝ) : ℂ) (z - (v : ℂ)))
      {z | A < z.re} := by
  let U : Set ℂ := {z | A < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  refine analyticOnNhd_intervalIntegral hU ?_ (fun v hv z hz ↦ ?_)
  · rw [uIcc_of_le hA]
    have hlog : ContinuousOn (fun v : ℝ ↦ Real.log (b v)) (Icc 0 A) :=
      (hb.continuous.mono Icc_subset_Ici_self).log fun v hv ↦ (boundary_pos_of_nonneg hb hv.1).ne'
    intro x hx
    have hl : ContinuousWithinAt (fun q : ℂ × ℝ ↦ (Real.log (b q.2) : ℂ))
        (U ×ˢ Icc 0 A) x := continuous_ofReal.continuousAt.comp_continuousWithinAt
      (hlog.continuousWithinAt hx.2 |>.comp continuous_snd.continuousWithinAt (fun _ h ↦ h.2))
    have hg : Continuous (fun q : ℂ × ℝ ↦ q.1 - (q.2 : ℂ)) := by fun_prop
    have hpos : 0 < (x.1 - (x.2 : ℂ)).re := by
      simp only [sub_re, ofReal_re]
      exact sub_pos.mpr (hx.2.2.trans_lt hx.1)
    apply (continuousWithinAt_iff_continuousAt_domRestrict _ hx).mpr
    exact continuousAt_complexDiscountedCDF (X := U ×ˢ Icc 0 A) (x := ⟨x, hx⟩)
      ((continuousWithinAt_iff_continuousAt_domRestrict _ hx).mp hl)
      (hg.comp continuous_subtype_val).continuousAt hpos
  · rw [uIcc_of_le hA] at hv
    have hh : 0 < (z - (v : ℂ)).re := by simpa using sub_pos.mpr (hv.2.trans_lt hz)
    exact analyticAt_complexDiscountedCDF analyticAt_const (analyticAt_id.sub analyticAt_const) hh

private def premiumEndpoint (A : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  z - (u : ℂ) * (z - (A : ℂ))

private noncomputable def endpointArgument (p : Parameters) (stock A : ℝ) (B : ℂ → ℂ)
    (z : ℂ) (u : ℝ) : ℂ :=
  (B (premiumEndpoint A z u) - (Real.log stock : ℂ) -
      ((p.rate - p.volatility ^ 2 / 2 : ℝ) : ℂ) * ((u : ℂ) * (z - (A : ℂ)))) /
    ((p.volatility : ℂ) * Complex.sqrt (z - (A : ℂ)))

private noncomputable def endpointIntegrand (p : Parameters) (stock A : ℝ) (B : ℂ → ℂ)
    (z : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-(p.rate : ℂ) * ((u : ℂ) * (z - (A : ℂ)))) *
    complexNormalCDF (endpointArgument p stock A B z u / (Real.sqrt u : ℂ))

private def normalTailCone : Set ℂ := {z | z.re < 0 ∧ z.im ^ 2 < z.re ^ 2}

private theorem isOpen_normalTailCone : IsOpen normalTailCone :=
  (isOpen_lt continuous_re continuous_const).inter
    (isOpen_lt (continuous_im.pow 2) (continuous_re.pow 2))

private theorem endpointIntegral_analyticAt {p : Parameters} {stock A t R : ℝ} {B : ℂ → ℂ}
    (hAt : A < t) (hB : AnalyticOnNhd ℂ B (ball (t : ℂ) R))
    (hcenter : ∀ u ∈ Icc (0 : ℝ) 1, premiumEndpoint A (t : ℂ) u ∈ ball (t : ℂ) R ∧
      endpointArgument p stock A B (t : ℂ) u ∈ normalTailCone) :
    AnalyticAt ℂ (fun z ↦ ∫ u in Ioo (0 : ℝ) 1, endpointIntegrand p stock A B z u) (t : ℂ) := by
  let V := ball (t : ℂ) R
  let v (q : ℂ × ℝ) := premiumEndpoint A q.1 q.2
  let k (q : ℂ × ℝ) := q.1 - (A : ℂ)
  let arg (q : ℂ × ℝ) := endpointArgument p stock A B q.1 q.2
  have hv : Continuous v := by unfold v premiumEndpoint; fun_prop
  have hk : Continuous k := by unfold k; fun_prop
  have harg (q : ℂ × ℝ) (hV : v q ∈ V) (hK : A < q.1.re) : ContinuousAt arg q := by
    have hKS : k q ∈ slitPlane := Or.inl (by simpa [k] using sub_pos.mpr hK)
    have hden : (p.volatility : ℂ) * Complex.sqrt (k q) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast p.volatility_pos.ne')
        (Complex.ne_zero_of_re_pos (complexSqrt_re_pos hKS))
    have hBq := (hB _ hV).continuousAt.comp hv.continuousAt
    have hu : Continuous (fun q : ℂ × ℝ ↦ (q.2 : ℂ) * k q) := by fun_prop
    change ContinuousAt (fun q : ℂ × ℝ ↦ (B (v q) - (Real.log stock : ℂ) -
      ((p.rate - p.volatility ^ 2 / 2 : ℝ) : ℂ) * ((q.2 : ℂ) * k q)) /
        ((p.volatility : ℂ) * Complex.sqrt (k q))) q
    exact ((hBq.sub continuousAt_const).sub (continuousAt_const.mul hu.continuousAt)).div
      (continuousAt_const.mul ((analyticAt_complexSqrt hKS).continuousAt.comp hk.continuousAt)) hden
  have hTail : ∀ᶠ z in 𝓝 (t : ℂ), ∀ u ∈ Icc (0 : ℝ) 1,
      v (z, u) ∈ V ∧ arg (z, u) ∈ normalTailCone := by
    refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
      (P := fun z u ↦ v (z, u) ∈ V ∧ arg (z, u) ∈ normalTailCone) fun u hu ↦ ?_
    have hV : v ((t : ℂ), u) ∈ V := (hcenter u hu).1
    have hC : arg ((t : ℂ), u) ∈ normalTailCone := (hcenter u hu).2
    have hVnear : ∀ᶠ q : ℂ × ℝ in 𝓝 ((t : ℂ), u), v q ∈ V :=
      hv.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hV)
    have hCnear : ∀ᶠ q : ℂ × ℝ in 𝓝 ((t : ℂ), u), arg q ∈ normalTailCone :=
      (harg ((t : ℂ), u) hV (by simpa)).preimage_mem_nhds (isOpen_normalTailCone.mem_nhds hC)
    exact hVnear.and hCnear
  have hPos : ∀ᶠ z in 𝓝 (t : ℂ), A < z.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by exact hAt)
  obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff.mp (hPos.and hTail)
  let U : Set ℂ := ball (t : ℂ) r
  have hU : IsOpen U := isOpen_ball
  have hzpos (z : ℂ) (hz : z ∈ U) : A < z.re := (hR hz).1
  have hmem (z : ℂ) (hz : z ∈ U) (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :=
    (hR hz).2 u (Ioo_subset_Icc_self hu)
  have hC : AnalyticOnNhd ℂ (fun z ↦ ∫ u in Ioo (0 : ℝ) 1, endpointIntegrand p stock A B z u) U := by
    refine analyticOnNhd_integral_unit_of_local_bound hU ?_ ?_ ?_
    · intro q hq
      have harg' := harg q (hmem q.1 hq.1 q.2 hq.2).1 (hzpos q.1 hq.1)
      have hs : Continuous (fun q : ℂ × ℝ ↦ (Real.sqrt q.2 : ℂ)) := by fun_prop
      have hx : (Real.sqrt q.2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hq.2.1).ne'
      have he : Continuous (fun q : ℂ × ℝ ↦ Complex.exp (-(p.rate : ℂ) * ((q.2 : ℂ) * k q))) := by
        fun_prop
      exact (he.continuousAt.mul ((analyticAt_complexNormalCDF _).continuousAt.comp
        (harg'.div hs.continuousAt hx))).continuousWithinAt
    · intro u hu z hz
      have hK : z - (A : ℂ) ∈ slitPlane := Or.inl (by simpa using sub_pos.mpr (hzpos z hz))
      have hv' : AnalyticAt ℂ (fun z ↦ premiumEndpoint A z u) z := by unfold premiumEndpoint; fun_prop
      have hnum : AnalyticAt ℂ (fun z ↦ B (premiumEndpoint A z u) - (Real.log stock : ℂ) -
          ((p.rate - p.volatility ^ 2 / 2 : ℝ) : ℂ) * ((u : ℂ) * (z - (A : ℂ)))) z :=
        (((hB (premiumEndpoint A z u) (hmem z hz u hu).1).comp
          (f := fun w : ℂ ↦ premiumEndpoint A w u) (g := B) hv').sub analyticAt_const).sub (by fun_prop)
      have hden : AnalyticAt ℂ (fun z ↦ (p.volatility : ℂ) * Complex.sqrt (z - (A : ℂ))) z :=
        analyticAt_const.mul ((analyticAt_complexSqrt hK).comp
          (f := fun w : ℂ ↦ w - (A : ℂ)) (g := Complex.sqrt) (analyticAt_id.sub analyticAt_const))
      have hden₀ : (p.volatility : ℂ) * Complex.sqrt (z - (A : ℂ)) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast p.volatility_pos.ne')
          (Complex.ne_zero_of_re_pos (complexSqrt_re_pos hK))
      have ha : AnalyticAt ℂ (fun z ↦ endpointArgument p stock A B z u) z := hnum.div hden hden₀
      exact (analyticAt_cexp.comp (by fun_prop)).mul
        ((analyticAt_complexNormalCDF _).comp (ha.div_const (c := (Real.sqrt u : ℂ))))
    · intro K hKU _
      let C := (Real.sqrt (2 * Real.pi))⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * y ^ 2)
      refine ⟨fun _ ↦ C, integrableOn_const (hs := by simp), fun z hz u hu ↦ ?_⟩
      have huz := (hmem z (hKU hz) u hu).2
      have hre : (endpointArgument p stock A B z u).re < 0 := huz.1
      have him : (endpointArgument p stock A B z u).im ^ 2 <
          (endpointArgument p stock A B z u).re ^ 2 := huz.2
      let s := Real.sqrt u
      have hs : 0 < s := Real.sqrt_pos.mpr hu.1
      have hc := norm_complexNormalCDF_le (z := endpointArgument p stock A B z u / (s : ℂ))
        (by rw [div_ofReal_re]; exact div_nonpos_of_nonpos_of_nonneg hre.le hs.le)
        (by rw [div_ofReal_re, div_ofReal_im, div_pow, div_pow]; gcongr)
      rw [endpointIntegrand, norm_mul, norm_exp]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_ |>.trans hc
      apply Real.exp_le_one_iff.mpr
      simp only [mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, sub_re, sub_im,
        neg_zero, zero_mul, add_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.rate_pos.le)
        (mul_nonneg hu.1.le (sub_pos.mpr (hzpos z (hKU hz))).le)
  exact hC _ (mem_ball_self hr)

/-- At a fixed stock price, the early-exercise premium is analytic in time
at every continuation point where the exercise boundary is analytic. -/
theorem analyticAt_premiumPut_of_boundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {stock t : ℝ} (ht : t ∈ continuationMaturities b stock)
    (hbA : AnalyticAt ℝ b t) : AnalyticAt ℝ (premiumPut p b stock) t := by
  let ℓ := fun x : ℝ ↦ Real.log (b x)
  let μ := p.rate - p.volatility ^ 2 / 2
  have ht₀ : 0 < t := ht.1
  have hb₀ := boundary_pos_of_nonneg hb ht₀.le
  have hS : 0 < stock := hb₀.trans ht.2
  have hℓ : AnalyticAt ℝ ℓ t := hbA.log hb₀
  obtain ⟨B, hB, hReal⟩ := holomorphic_extension_of_real_analytic hℓ
  obtain ⟨R, hR, hRB⟩ := Metric.eventually_nhds_iff_ball.mp hB.eventually_analyticAt
  let κ := (Real.log stock - ℓ t) / 2
  have hlog : ℓ t < Real.log stock := Real.log_lt_log hb₀ ht.2
  have hκ : 0 < κ := half_pos (sub_pos.mpr hlog)
  have hn : ∀ᶠ v in 𝓝 t, ℓ v - Real.log stock < -κ :=
    (hℓ.continuousAt.sub continuousAt_const).eventually_lt continuousAt_const (by dsimp [κ]; linarith)
  obtain ⟨d, hd, hdmem⟩ := Metric.eventually_nhds_iff_ball.mp (hReal.and hn)
  let ε := min (min R d) (min t (κ / (|μ| + 1))) / 2
  have hμ : 0 < |μ| + 1 := by positivity
  have hε : 0 < ε := half_pos (lt_min (lt_min hR hd) (lt_min ht₀ (div_pos hκ hμ)))
  have hεR : ε < R := by
    have h := (min_le_left (min R d) (min t (κ / (|μ| + 1)))).trans (min_le_left R d)
    dsimp [ε] at *
    linarith
  have hεd : ε < d := by
    have h := (min_le_left (min R d) (min t (κ / (|μ| + 1)))).trans (min_le_right R d)
    dsimp [ε] at *
    linarith
  have hεt : ε < t := by
    have h := (min_le_right (min R d) (min t (κ / (|μ| + 1)))).trans
      (min_le_left t (κ / (|μ| + 1)))
    dsimp [ε] at *
    linarith
  have hεμ : ε * (|μ| + 1) < κ := by
    apply (lt_div_iff₀ hμ).mp
    have h := (min_le_right (min R d) (min t (κ / (|μ| + 1)))).trans
      (min_le_right t (κ / (|μ| + 1)))
    dsimp [ε] at *
    linarith
  let A := t - ε
  have hA₀ : 0 < A := sub_pos.mpr hεt
  have hAt : A < t := sub_lt_self _ hε
  have hTa : t - A = ε := by dsimp [A]; ring
  have hcenter (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      premiumEndpoint A (t : ℂ) u ∈ ball (t : ℂ) R ∧
        endpointArgument p stock A B (t : ℂ) u ∈ normalTailCone := by
    let v := t - u * (t - A)
    have hv : premiumEndpoint A (t : ℂ) u = (v : ℂ) := by push_cast [v, premiumEndpoint]; rfl
    have hdist : |v - t| ≤ ε := by
      change |t - u * (t - A) - t| ≤ ε
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hAt.le)), hTa]
      exact mul_le_of_le_one_left hε.le hu.2
    have hvd : v ∈ ball t d := by rw [mem_ball, Real.dist_eq]; exact hdist.trans_lt hεd
    have hcvR : (v : ℂ) ∈ ball (t : ℂ) R := by
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      exact hdist.trans_lt hεR
    refine ⟨hv ▸ hcvR, ?_⟩
    have hav : endpointArgument p stock A B (t : ℂ) u =
        (((ℓ v - Real.log stock - μ * (u * (t - A))) /
          (p.volatility * Real.sqrt (t - A)) : ℝ) : ℂ) := by
      unfold endpointArgument
      rw [hv, (show B (v : ℂ) = (ℓ v : ℂ) from (hdmem v hvd).1)]
      rw [← ofReal_sub t A, complexSqrt_ofReal_nonneg (sub_nonneg.mpr hAt.le)]
      dsimp [μ]
      push_cast
      rfl
    have hneg : (ℓ v - Real.log stock - μ * (u * (t - A))) /
          (p.volatility * Real.sqrt (t - A)) < 0 := by
      apply div_neg_of_neg_of_pos _ (mul_pos p.volatility_pos (Real.sqrt_pos.mpr (sub_pos.mpr hAt)))
      have hbnd : -μ * (u * (t - A)) ≤ |μ| * ε := by
        apply mul_le_mul (neg_le_abs _) _ (mul_nonneg hu.1 (sub_nonneg.mpr hAt.le)) (abs_nonneg _)
        rw [hTa]
        exact mul_le_of_le_one_left hε.le hu.2
      linarith [(hdmem v hvd).2]
    rw [hav]
    refine ⟨by simpa only [ofReal_re] using hneg, ?_⟩
    simpa only [ofReal_re, ofReal_im, zero_pow (by decide : 2 ≠ 0)] using sq_pos_of_ne_zero hneg.ne
  have hLate := endpointIntegral_analyticAt hAt hRB hcenter
  have hEarly := earlyPremium_analytic (stock := stock) hb hA₀.le (t : ℂ) hAt
  let F := fun z : ℂ ↦ (∫ v in (0 : ℝ)..A,
        complexDiscountedCDF p stock ((ℓ v : ℝ) : ℂ) (z - (v : ℂ))) +
      (z - (A : ℂ)) * ∫ u in Ioo (0 : ℝ) 1, endpointIntegrand p stock A B z u
  have hF : AnalyticAt ℂ F (t : ℂ) := hEarly.add ((analyticAt_id.sub analyticAt_const).mul hLate)
  have hEq : ∀ᶠ x : ℝ in 𝓝 t,
      ((∫ τ in (0 : ℝ)..x, Real.exp (-p.rate * τ) * normalCDF (-d₂ p stock (b (x - τ)) τ) : ℝ) : ℂ) =
        F (x : ℂ) := by
    filter_upwards [Ioi_mem_nhds hAt, ball_mem_nhds t hd] with x hx hxd
    have hx₀ : 0 < x := hA₀.trans hx
    let G := fun τ : ℝ ↦ Real.exp (-p.rate * τ) * normalCDF (-d₂ p stock (b (x - τ)) τ)
    have hG := premiumIntegrand_intervalIntegrable hb hS hx₀
    have hG' : IntervalIntegrable (fun v ↦ G (x - v)) volume 0 x := by
      simpa only [sub_zero, sub_self] using (hG.comp_sub_left x).symm
    have hG₁ := hG'.mono_set (by rw [uIcc_of_le hA₀.le, uIcc_of_le hx₀.le]; exact Icc_subset_Icc_right hx.le)
    have hG₂ := hG'.mono_set (c := A) (d := x) (by rw [uIcc_of_le hx.le, uIcc_of_le hx₀.le]; exact Icc_subset_Icc_left hA₀.le)
    have hFirst : ((∫ v in (0 : ℝ)..A, G (x - v) : ℝ) : ℂ) = ∫ v in (0 : ℝ)..A,
        complexDiscountedCDF p stock ((ℓ v : ℝ) : ℂ) ((x : ℂ) - (v : ℂ)) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le hA₀.le] at hv
      have hxs : 0 < x - v := sub_pos.mpr (hv.2.trans_lt hx)
      rw [← ofReal_sub, complexDiscountedCDF_real hS (boundary_pos_of_nonneg hb hv.1) hxs]
      dsimp [G]
      rw [sub_sub_cancel]
    have hLast : (∫ u in Ioo (0 : ℝ) 1, endpointIntegrand p stock A B (x : ℂ) u) =
        ((∫ u in (0 : ℝ)..1, G (u * (x - A)) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      let v := x - u * (x - A)
      have huv : 0 ≤ u * (x - A) := mul_nonneg hu.1.le (sub_nonneg.mpr hx.le)
      have huv' : u * (x - A) ≤ x - A := mul_le_of_le_one_left (sub_nonneg.mpr hx.le) hu.2.le
      have hAv : A ≤ v := by dsimp [v]; linarith
      have hvx : v ≤ x := by dsimp [v]; linarith
      have hv : v ∈ ball t d := by
        rw [mem_ball, Real.dist_eq, abs_lt]
        rw [mem_ball, Real.dist_eq, abs_lt] at hxd
        dsimp [A] at hAv
        exact ⟨by linarith, by linarith [hxd.2]⟩
      have he : premiumEndpoint A (x : ℂ) u = (v : ℂ) := by push_cast [v, premiumEndpoint]; rfl
      have hpos : 0 < u * (x - A) := mul_pos hu.1 (sub_pos.mpr hx)
      have harg : endpointArgument p stock A B (x : ℂ) u / (Real.sqrt u : ℂ) =
          complexPutArgument p stock (ℓ v : ℂ) ((u * (x - A) : ℝ) : ℂ) := by
        unfold endpointArgument complexPutArgument
        rw [he, (show B (v : ℂ) = (ℓ v : ℂ) from (hdmem v hv).1)]
        rw [← ofReal_sub x A]
        rw [complexSqrt_ofReal_nonneg (x := x - A) (sub_nonneg.mpr hx.le),
          complexSqrt_ofReal_nonneg (x := u * (x - A)) hpos.le,
          Real.sqrt_mul hu.1.le, ofReal_mul]
        push_cast
        rw [div_div]
        congr 1
        ring
      rw [endpointIntegrand, harg, ← ofReal_sub, ← ofReal_mul,
        ← complexDiscountedCDF, complexDiscountedCDF_real hS
          (boundary_pos_of_nonneg hb (hA₀.le.trans hAv)) hpos]
    have hsplit : (∫ τ in (0 : ℝ)..x, G τ) = (∫ v in (0 : ℝ)..A, G (x - v)) +
        (x - A) * ∫ u in (0 : ℝ)..1, G (u * (x - A)) := by
      have hsplit' := (intervalIntegral.integral_add_adjacent_intervals hG₁ hG₂).symm
      rw [intervalIntegral.integral_comp_sub_left (a := 0) (b := x) G x, sub_zero, sub_self] at hsplit'
      rw [hsplit', intervalIntegral.integral_comp_sub_left (a := A) (b := x) G x, sub_self]
      congr 1
      simpa only [zero_mul, one_mul, smul_eq_mul] using
        (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) G (x - A)).symm
    change ((∫ τ in (0 : ℝ)..x, G τ : ℝ) : ℂ) = F (x : ℂ)
    rw [hsplit, ofReal_add, ofReal_mul, ofReal_sub, hFirst, ← hLast]
  have hintegral : AnalyticAt ℝ (fun x : ℝ ↦ ∫ τ in (0 : ℝ)..x,
      Real.exp (-p.rate * τ) * normalCDF (-d₂ p stock (b (x - τ)) τ)) t :=
    (Complex.reCLM.analyticAt _ |>.comp
      (hF.restrictScalars.comp (Complex.ofRealCLM.analyticAt _))).congr
        (hEq.mono fun _ h ↦ (congrArg Complex.re h).symm)
  exact (analyticAt_europeanPut hS ht₀).add (analyticAt_const.mul hintegral)

/-- The exact fixed-stock premium price is analytic throughout continuation
when the exercise boundary is analytic at positive maturities. -/
theorem analyticOnNhd_premiumPut_continuation {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hbA : AnalyticOnNhd ℝ b (Ioi 0)) (stock : ℝ) :
    AnalyticOnNhd ℝ (premiumPut p b stock) (continuationMaturities b stock) :=
  fun t ht ↦ analyticAt_premiumPut_of_boundary hb ht (hbA t ht.1)

end AmericanPut.Analysis
