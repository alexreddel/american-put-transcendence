import AmericanPut.Analysis.PriceResolvent
import AmericanPut.Analysis.PriceStripLaplace

/-! # Holomorphic continuation of the Dirichlet price resolvent -/

namespace AmericanPut

open Complex MeasureTheory Set

/-- The expiry density in distance from the perpetual exercise level. -/
noncomputable def priceInitialProfile (p : Parameters) (v : ℝ) : ℂ :=
  (initialHeatDensity p (mu p - v) : ℂ)

noncomputable def priceInitialEnvelope (p : Parameters) : ℝ :=
  (1 + rho p) / 2 * Real.exp (rho p * mu p)

private theorem priceEnvelope_eq (p : Parameters) {v : ℝ} (hv : 0 ≤ v) :
    perpetualHeatEnvelope p (mu p - v) = priceInitialEnvelope p * Real.exp (-v) := by
  rw [perpetualHeatEnvelope, indicator_of_mem (show mu p - v ∈ Iic (mu p) from sub_le_self _ hv)]
  unfold priceInitialEnvelope
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem continuousOn_priceInitialProfile (p : Parameters) :
    ContinuousOn (priceInitialProfile p) (Ici 0) := by
  have he (v : ℝ) (hv : v ∈ Ici (0 : ℝ)) :
      priceInitialProfile p v = ((priceInitialEnvelope p * Real.exp (-v) -
        heatPayoff p 0 (mu p - v) : ℝ) : ℂ) := by
    rw [priceInitialProfile, ← perpetualHeatProfile_sub_payoff, perpetualHeatProfile,
      indicator_of_notMem (show mu p - v ∉ Ioi (mu p) from by
        change ¬mu p < mu p - v
        exact not_lt_of_ge (sub_le_self _ hv)),
      add_zero, priceEnvelope_eq p hv]
  refine (show ContinuousOn (fun v : ℝ ↦ ((priceInitialEnvelope p * Real.exp (-v) -
    heatPayoff p 0 (mu p - v) : ℝ) : ℂ)) (Ici 0) by unfold heatPayoff; fun_prop).congr ?_
  exact he

theorem norm_priceInitialProfile_le (p : Parameters) {v : ℝ} (hv : 0 ≤ v) :
    ‖priceInitialProfile p v‖ ≤ priceInitialEnvelope p * Real.exp (-v) := by
  rw [priceInitialProfile, norm_real, Real.norm_of_nonneg (initialHeatDensity_nonneg _ _),
    ← priceEnvelope_eq p hv]
  exact initialHeatDensity_le_envelope _ _

/-- The expiry contribution to the price Laplace transform. -/
noncomputable def priceInitialTransform (p : Parameters) (K : ℂ → ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ v in Ioi (0 : ℝ), K z v * priceInitialProfile p v

theorem analyticOnNhd_priceInitialTransform (p : Parameters) {K : ℂ → ℝ → ℂ}
    (hK : Continuous (Function.uncurry K)) (hKa : ∀ v, AnalyticOnNhd ℂ (fun z ↦ K z v) univ)
    {B : ℝ} (hB : 0 ≤ B)
    (hKb : ∀ z : ℂ, -(1 / 2 : ℝ) < z.re → ∀ v ≥ 0, ‖K z v‖ ≤ B * Real.exp (v / 2)) :
    AnalyticOnNhd ℂ (priceInitialTransform p K) {z | -(1 / 2 : ℝ) < z.re} := by
  let V := {z : ℂ | -(1 / 2 : ℝ) < z.re}
  have hV : IsOpen V := isOpen_lt continuous_const continuous_re
  apply analyticOnNhd_integral_Ioi_of_local_bound hV
  · exact hK.continuousOn.mul ((continuousOn_priceInitialProfile p).comp continuous_snd.continuousOn
      (fun _ hz ↦ hz.2))
  · intro v _ z hz
    exact (hKa v z (mem_univ _)).mul analyticAt_const
  · intro Q hQV hQ
    refine ⟨fun v ↦ (B * priceInitialEnvelope p) * Real.exp (-(1 / 2 : ℝ) * v),
      (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0).const_mul _, ?_⟩
    intro z hz v hv
    rw [norm_mul]
    calc
      _ ≤ (B * Real.exp (v / 2)) * (priceInitialEnvelope p * Real.exp (-v)) :=
        mul_le_mul (hKb z (hQV hz) v hv.le) (norm_priceInitialProfile_le p hv.le)
          (norm_nonneg _) (by positivity)
      _ = _ := by
        dsimp
        rw [show -(1 / 2 : ℝ) * v = v / 2 + -v by ring, Real.exp_add]
        ring

theorem analyticOnNhd_priceInitialMoment (p : Parameters) :
    AnalyticOnNhd ℂ (priceInitialTransform p (fun z v ↦ exp (-z * (v : ℂ))))
      {z | -(1 / 2 : ℝ) < z.re} := by
  apply analyticOnNhd_priceInitialTransform p (by unfold Function.uncurry; fun_prop)
    (fun _ _ _ ↦ by fun_prop) (B := 1) zero_le_one
  intro z hz v hv
  rw [norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero, one_mul]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (1 / 2 : ℝ) * v := mul_le_mul_of_nonneg_right (by linarith) hv
    _ = _ := by ring

noncomputable def priceGreenSourceKernel (p : Parameters) (d : ℝ) (z : ℂ) (v : ℝ) : ℂ :=
  exp (-(rho p : ℂ) * (v : ℂ)) * priceDirichletGreen d v z

theorem continuous_priceGreenSourceKernel (p : Parameters) (d : ℝ) :
    Continuous (Function.uncurry (priceGreenSourceKernel p d)) :=
  (by fun_prop : Continuous (fun a : ℂ × ℝ ↦ exp (-(rho p : ℂ) * (a.2 : ℂ)))
    ).mul (continuous_priceDirichletGreen d)

private theorem analyticOnNhd_priceGreenSourceKernel (p : Parameters) (d v : ℝ) :
    AnalyticOnNhd ℂ (fun z ↦ priceGreenSourceKernel p d z v) univ :=
  analyticOnNhd_const.mul (analyticOnNhd_priceDirichletGreen d v)

theorem norm_priceGreenSourceKernel_le (p : Parameters) {d R : ℝ}
    (hd : 0 ≤ d) (hR : 0 ≤ R) {z : ℂ} (hz : -R ≤ z.re) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) (mu p)) :
    ‖priceGreenSourceKernel p d z v‖ ≤
      (Real.exp (|rho p| * mu p) * Real.exp (R * (d + mu p))) * v := by
  rw [priceGreenSourceKernel, norm_mul]
  have hE : ‖exp (-(rho p : ℂ) * (v : ℂ))‖ ≤ Real.exp (|rho p| * mu p) := by
    simp only [norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul (neg_le_abs _) hv.2 hv.1 (abs_nonneg _))
  calc
    _ ≤ Real.exp (|rho p| * mu p) * (min d v * Real.exp (R * (d + v))) :=
      mul_le_mul hE (norm_priceDirichletGreen_le_exp hd hv.1 hR hz) (norm_nonneg _) (by positivity)
    _ ≤ Real.exp (|rho p| * mu p) * (v * Real.exp (R * (d + mu p))) := by
      have h := min_le_right d v
      gcongr <;> first | exact hv.1 | exact hv.2
    _ = _ := by ring

/-- The normalizing factor between the financial heat difference and the
unit-amplitude strip source. -/
noncomputable def priceStripScale (p : Parameters) : ℝ :=
  (1 - rho p ^ 2) * Real.exp (rho p * mu p)

/-- The full price resolvent as a function of the root of the Laplace variable. -/
noncomputable def priceGreenInRoot (p : Parameters) (b : ℝ → ℝ) (d : ℝ) (z : ℂ) : ℂ :=
  priceInitialTransform p (fun w v ↦ priceDirichletGreen d v w) z -
    (priceStripScale p : ℂ) * priceStripLaplace (extendedBoundaryGap p b) (priceGreenSourceKernel p d) z

noncomputable def priceGreenContinuation (p : Parameters) (b : ℝ → ℝ) (d : ℝ) (s : ℂ) : ℂ :=
  priceGreenInRoot p b d (Complex.sqrt s)

noncomputable def priceGreenBank (p : Parameters) (b : ℝ → ℝ) (d : ℝ) (upper : Bool) (s : ℂ) : ℂ :=
  priceGreenInRoot p b d (bankSqrt upper (gapBankArgument upper s))

theorem analyticOnNhd_priceGreenInRoot {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    {d : ℝ} (hd : 0 ≤ d) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t)) :
    AnalyticOnNhd ℂ (priceGreenInRoot p b d) ({z | -(1 / 2 : ℝ) < z.re} ∩ {z | -1 < (z ^ 2).re}) := by
  have hcont : Continuous (Function.uncurry (fun (w : ℂ) (v : ℝ) ↦ priceDirichletGreen d v w)) :=
    continuous_priceDirichletGreen d
  have hA := analyticOnNhd_priceInitialTransform p hcont (analyticOnNhd_priceDirichletGreen d)
    (B := d * Real.exp (d / 2)) (by positivity) (by
      intro z hz v hv
      have h := norm_priceDirichletGreen_le_exp hd hv (R := 1 / 2) (by norm_num) hz.le
      refine h.trans ?_
      rw [show (1 / 2 : ℝ) * (d + v) = d / 2 + v / 2 by ring, Real.exp_add, ← mul_assoc]
      gcongr
      exact min_le_left _ _)
  have hS := analyticOnNhd_priceStripLaplace (continuous_extendedBoundaryGap hb)
    (continuous_priceGreenSourceKernel p d) (analyticOnNhd_priceGreenSourceKernel p d)
    hM (fun t _ ↦ extendedBoundaryGap_mem_Icc hb t) hdecay (by
      intro Q hQ
      obtain ⟨A, hA⟩ := hQ.exists_bound_of_continuousOn (f := fun z : ℂ ↦ z) continuousOn_id
      let R := max 0 A
      have hR : 0 ≤ R := le_max_left _ _
      refine ⟨Real.exp (|rho p| * mu p) * Real.exp (R * (d + mu p)), by positivity, ?_⟩
      intro z hz v hv
      apply norm_priceGreenSourceKernel_le p hd hR _ hv
      have hn : ‖z‖ ≤ R := (hA z hz).trans (le_max_right _ _)
      exact (neg_le_neg ((abs_re_le_norm z).trans hn)).trans (neg_abs_le _))
  exact (hA.mono inter_subset_left).sub (analyticOnNhd_const.mul (hS.mono inter_subset_right))

theorem analyticOnNhd_priceGreenContinuation {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {d : ℝ} (hd : 0 ≤ d) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t)) :
    AnalyticOnNhd ℂ (priceGreenContinuation p b d) (slitHalfPlane 1) := by
  intro s hs
  have hroot : Complex.sqrt s ∈
      ({z | -(1 / 2 : ℝ) < z.re} ∩ {z | -1 < (z ^ 2).re}) := by
    change -(1 / 2 : ℝ) < (Complex.sqrt s).re ∧ -1 < ((Complex.sqrt s) ^ 2).re
    exact ⟨by have h := complexSqrt_re_pos hs.2; linarith, by
      rw [complexSqrt_sq]
      exact hs.1⟩
  exact ((analyticOnNhd_priceGreenInRoot hb hd hM hdecay) (Complex.sqrt s) hroot
    ).comp (analyticAt_complexSqrt hs.2)

alias priceBankSqrt_re_nonneg := bankSqrt_re_nonneg

theorem continuousOn_priceGreenBank {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {d : ℝ} (hd : 0 ≤ d) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t)) (upper : Bool) :
    ContinuousOn (priceGreenBank p b d upper) (gapBankStrip upper 1) := by
  apply (analyticOnNhd_priceGreenInRoot hb hd hM hdecay).continuousOn.comp
    ((continuous_bankSqrt upper).comp (continuous_gapBankArgument upper)).continuousOn
  intro s hs
  change -(1 / 2 : ℝ) < (bankSqrt upper (gapBankArgument upper s)).re ∧
    -1 < ((bankSqrt upper (gapBankArgument upper s)) ^ 2).re
  exact ⟨by have h := bankSqrt_re_nonneg upper (gapBankArgument upper s); linarith, by
    rw [bankSqrt_gapBankArgument_sq upper hs.1]
    exact hs.2⟩

theorem priceGreenBank_eq {p : Parameters} {b : ℝ → ℝ} (d : ℝ) (upper : Bool) {s : ℂ}
    (hs : 0 < s.im) :
    priceGreenBank p b d upper s = priceGreenContinuation p b d (gapBankArgument upper s) := by
  rw [priceGreenBank, priceGreenContinuation, bankSqrt_gapBankArgument_eq upper hs]

theorem heatPremiumDifference_eq_zero_at_perpetual {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) :
    heatPremiumDifference p b t (mu p) = 0 :=
  heatPremiumDifference_eq_zero_on_perpetual_side hb ht le_rfl

theorem priceGreenBank_nonneg_real (p : Parameters) (b : ℝ → ℝ) (d : ℝ) (upper : Bool)
    {x : ℝ} (hx : 0 ≤ x) :
    priceGreenBank p b d upper (gapBankArgument upper (x : ℂ)) =
      priceGreenInRoot p b d (Real.sqrt x : ℂ) := by
  simp [priceGreenBank, bankSqrt_ofReal_nonneg upper hx]

end AmericanPut
