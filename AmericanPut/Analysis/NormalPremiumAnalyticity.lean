import AmericanPut.Analysis.AnalyticExtension
import AmericanPut.Analysis.TailRegularity
import AmericanPut.Analysis.ComplexNormalCDF
import AmericanPut.Analysis.InitialContinuation
import AmericanPut.Analysis.SectorIntegral

/-! # Analyticity of a discounted moving normal tail -/

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ComplexOrder Interval Topology

/-- The volatility, drift and discount in a Gaussian pricing term. -/
structure NormalPremiumParameters where
  volatility : ℝ
  volatility_pos : 0 < volatility
  drift : ℝ
  rate : ℝ
  rate_nonneg : 0 ≤ rate

/-- The normal argument of the discounted tail at a log level. -/
noncomputable def normalPremiumArgument (p : NormalPremiumParameters) (stock logLevel time : ℝ) : ℝ :=
  (logLevel - Real.log stock - p.drift * time) / (p.volatility * Real.sqrt time)

/-- The discounted Gaussian tail at a log level. -/
noncomputable def discountedNormalTail (p : NormalPremiumParameters) (stock logLevel time : ℝ) : ℝ :=
  Real.exp (-p.rate * time) * normalCDF (normalPremiumArgument p stock logLevel time)

set_option maxHeartbeats 1000000

private noncomputable def complexPutArgument (p : NormalPremiumParameters) (stock : ℝ) (level z : ℂ) : ℂ :=
  (level - (Real.log stock : ℂ) - ((p.drift : ℝ) : ℂ) * z) /
    ((p.volatility : ℂ) * Complex.sqrt z)

private theorem analyticAt_complexPutArgument {p : NormalPremiumParameters} {stock : ℝ}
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
    {p : NormalPremiumParameters} {stock : ℝ} {f g : X → ℂ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hpos : 0 < (g x).re) :
    ContinuousAt (fun y ↦ complexPutArgument p stock (f y) (g y)) x := by
  have hg₀ : g x ∈ slitPlane := Or.inl hpos
  have hsqrt := (analyticAt_complexSqrt hg₀).continuousAt.comp hg
  have hden : (p.volatility : ℂ) * Complex.sqrt (g x) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast p.volatility_pos.ne')
      (Complex.ne_zero_of_re_pos (complexSqrt_re_pos hg₀))
  exact ((hf.sub continuousAt_const).sub (continuousAt_const.mul hg)).div
    (continuousAt_const.mul hsqrt) hden

private noncomputable def complexDiscountedCDF (p : NormalPremiumParameters) (stock : ℝ) (level z : ℂ) : ℂ :=
  Complex.exp (-(p.rate : ℂ) * z) * complexNormalCDF (complexPutArgument p stock level z)

private theorem analyticAt_complexDiscountedCDF {p : NormalPremiumParameters} {stock : ℝ}
    {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hpos : 0 < (g z).re) : AnalyticAt ℂ (fun w ↦ complexDiscountedCDF p stock (f w) (g w)) z := by
  exact (analyticAt_cexp.comp (analyticAt_const.mul hg)).mul
    ((analyticAt_complexNormalCDF _).comp (analyticAt_complexPutArgument hf hg hpos))

private theorem continuousAt_complexDiscountedCDF {X : Type*} [TopologicalSpace X]
    {p : NormalPremiumParameters} {stock : ℝ} {f g : X → ℂ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hpos : 0 < (g x).re) :
    ContinuousAt (fun y ↦ complexDiscountedCDF p stock (f y) (g y)) x := by
  exact (continuous_exp.continuousAt.comp (continuousAt_const.mul hg)).mul
    ((analyticAt_complexNormalCDF _).continuousAt.comp (continuousAt_complexPutArgument hf hg hpos))

private theorem complexDiscountedCDF_real {p : NormalPremiumParameters} {stock logLevel t : ℝ}
    (ht : 0 < t) :
    complexDiscountedCDF p stock (logLevel : ℂ) (t : ℂ) =
      (discountedNormalTail p stock logLevel t : ℂ) := by
  rw [complexDiscountedCDF, complexPutArgument, complexSqrt_ofReal_nonneg ht.le, discountedNormalTail,
    normalPremiumArgument, Complex.ofReal_mul, Complex.ofReal_exp, ← complexNormalCDF_ofReal]
  push_cast
  rfl

theorem analyticAt_discountedNormalTail (p : NormalPremiumParameters) (stock logLevel : ℝ)
    {t : ℝ} (ht : 0 < t) : AnalyticAt ℝ (discountedNormalTail p stock logLevel) t := by
  have h := analyticAt_complexDiscountedCDF (p := p) (stock := stock)
    (f := fun _ ↦ (logLevel : ℂ)) analyticAt_const (g := id) analyticAt_id
    (show 0 < ((t : ℂ)).re by simpa)
  refine analyticAt_real_of_complex_extension (r := t / 2) (half_pos ht) h ?_
  intro x hx
  have hx' : 0 < x := by linarith [hx.1]
  exact (complexDiscountedCDF_real hx').symm

theorem normalPremiumIntegrand_intervalIntegrable {p : NormalPremiumParameters}
    {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (stock : ℝ) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun s ↦ discountedNormalTail p stock (ℓ (t - s)) s) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  let S := Ioc (0 : ℝ) t
  have hcdf : Continuous normalCDF := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_normalCDF x).continuousAt
  have hcont : ContinuousOn (fun s ↦ discountedNormalTail p stock (ℓ (t - s)) s) S := by
    have hnum : Continuous (fun s : ℝ ↦ ℓ (t - s) - Real.log stock - p.drift * s) := by fun_prop
    have hden : Continuous (fun s : ℝ ↦ p.volatility * Real.sqrt s) := by fun_prop
    have harg : ContinuousOn (fun s ↦ normalPremiumArgument p stock (ℓ (t - s)) s) S :=
      hnum.continuousOn.div hden.continuousOn
        (fun s hs ↦ (mul_pos p.volatility_pos (Real.sqrt_pos.mpr hs.1)).ne')
    exact ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-p.rate * s)).continuousOn).mul
      (hcdf.comp_continuousOn harg)
  refine (integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := S) (hs := by simp [S])).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hExp : Real.exp (-p.rate * s) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.rate_nonneg) hs.1.le)
  unfold discountedNormalTail normalCDF
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (cdf_nonneg _ _))]
  exact (mul_le_mul_of_nonneg_right hExp (cdf_nonneg _ _)).trans (by simpa using cdf_le_one _ _)

private theorem earlyPremium_analytic {p : NormalPremiumParameters} {ℓ : ℝ → ℝ}
    (hℓ : Continuous ℓ) {stock A : ℝ} (hA : 0 ≤ A) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ v in (0 : ℝ)..A,
      complexDiscountedCDF p stock (ℓ v : ℂ) (z - (v : ℂ)))
      {z | A < z.re} := by
  let U : Set ℂ := {z | A < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  refine analyticOnNhd_intervalIntegral hU ?_ (fun v hv z hz ↦ ?_)
  · rw [uIcc_of_le hA]
    intro x hx
    have hl : ContinuousWithinAt (fun q : ℂ × ℝ ↦ (ℓ q.2 : ℂ))
        (U ×ˢ Icc 0 A) x := continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((hℓ.comp continuous_snd).continuousAt.continuousWithinAt)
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

private noncomputable def endpointArgument (p : NormalPremiumParameters) (stock A : ℝ) (B : ℂ → ℂ)
    (z : ℂ) (u : ℝ) : ℂ :=
  (B (premiumEndpoint A z u) - (Real.log stock : ℂ) -
      ((p.drift : ℝ) : ℂ) * ((u : ℂ) * (z - (A : ℂ)))) /
    ((p.volatility : ℂ) * Complex.sqrt (z - (A : ℂ)))

private noncomputable def endpointIntegrand (p : NormalPremiumParameters) (stock A : ℝ) (B : ℂ → ℂ)
    (z : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-(p.rate : ℂ) * ((u : ℂ) * (z - (A : ℂ)))) *
    complexNormalCDF (endpointArgument p stock A B z u / (Real.sqrt u : ℂ))

private def normalTailCone : Set ℂ := {z | z.re < 0 ∧ z.im ^ 2 < z.re ^ 2}

private theorem isOpen_normalTailCone : IsOpen normalTailCone :=
  (isOpen_lt continuous_re continuous_const).inter
    (isOpen_lt (continuous_im.pow 2) (continuous_re.pow 2))

private theorem endpointIntegral_analyticAt {p : NormalPremiumParameters} {stock A t R : ℝ} {B : ℂ → ℂ}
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
      ((p.drift : ℝ) : ℂ) * ((q.2 : ℂ) * k q)) /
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
          ((p.drift : ℝ) : ℂ) * ((u : ℂ) * (z - (A : ℂ)))) z :=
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
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.rate_nonneg)
        (mul_nonneg hu.1.le (sub_pos.mpr (hzpos z (hKU hz))).le)
  exact hC _ (mem_ball_self hr)

/-- A positive log-level gap gives an analytic maturity integral whenever
the moving log level is analytic at that maturity. -/
theorem analyticAt_discountedNormalPremium (p : NormalPremiumParameters) {ℓ : ℝ → ℝ}
    (hℓc : Continuous ℓ) {stock t : ℝ} (ht₀ : 0 < t) (hlog : ℓ t < Real.log stock)
    (hℓ : AnalyticAt ℝ ℓ t) :
    AnalyticAt ℝ (fun t ↦ ∫ s in (0 : ℝ)..t, discountedNormalTail p stock (ℓ (t - s)) s) t := by
  let μ := p.drift
  obtain ⟨B, hB, hReal⟩ := holomorphic_extension_of_real_analytic hℓ
  obtain ⟨R, hR, hRB⟩ := Metric.eventually_nhds_iff_ball.mp hB.eventually_analyticAt
  let κ := (Real.log stock - ℓ t) / 2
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
  have hEarly := earlyPremium_analytic (stock := stock) (p := p) hℓc hA₀.le (t : ℂ) hAt
  let F := fun z : ℂ ↦ (∫ v in (0 : ℝ)..A,
        complexDiscountedCDF p stock ((ℓ v : ℝ) : ℂ) (z - (v : ℂ))) +
      (z - (A : ℂ)) * ∫ u in Ioo (0 : ℝ) 1, endpointIntegrand p stock A B z u
  have hF : AnalyticAt ℂ F (t : ℂ) := hEarly.add ((analyticAt_id.sub analyticAt_const).mul hLate)
  have hEq : ∀ᶠ x : ℝ in 𝓝 t,
      ((∫ τ in (0 : ℝ)..x, discountedNormalTail p stock (ℓ (x - τ)) τ : ℝ) : ℂ) =
        F (x : ℂ) := by
    filter_upwards [Ioi_mem_nhds hAt, ball_mem_nhds t hd] with x hx hxd
    have hx₀ : 0 < x := hA₀.trans hx
    let G := fun τ : ℝ ↦ discountedNormalTail p stock (ℓ (x - τ)) τ
    have hG := normalPremiumIntegrand_intervalIntegrable (p := p) hℓc stock hx₀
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
      rw [← ofReal_sub, complexDiscountedCDF_real hxs]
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
        ← complexDiscountedCDF, complexDiscountedCDF_real hpos]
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
      discountedNormalTail p stock (ℓ (x - τ)) τ) t :=
    (Complex.reCLM.analyticAt _ |>.comp
      (hF.restrictScalars.comp (Complex.ofRealCLM.analyticAt _))).congr
        (hEq.mono fun _ h ↦ (congrArg Complex.re h).symm)
  exact hintegral

end AmericanPut.Analysis
