import AmericanPut.Analysis.CauchyTrace
import AmericanPut.Analysis.CutApproximation
import AmericanPut.Analysis.DensityTaper
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Continuation of the nonlinear Laplace terms

For a compact positive density, its repeated convolutions represent the powers
of its Laplace transform. The double Laplace formula identifies the resulting
power transform with an ordinary Cauchy transform. This gives the continuation
of a Laplace power when a finite-cut approximation has an exponential error.
-/

open Complex MeasureTheory Set
open scoped Interval

namespace AmericanPut

/-- The real-time Laplace transform of a candidate cut density. -/
noncomputable def densityLaplace (D : ℝ → ℂ) (t : ℝ) : ℂ :=
  oneSidedLaplace D (t : ℂ)

private theorem integrableOn_exp_mul_of_integrable {D : ℝ → ℂ} (hD : Integrable D)
    {s : ℂ} (hs : 0 ≤ s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * D t) (Ioi 0) := by
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-s * t)) := by fun_prop
  refine hD.integrableOn.bdd_mul (c := 1) hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_exp, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (mem_Ioi.mp ht).le))

/-- The Laplace transform of a convolution power is the corresponding power of
the original Laplace transform. -/
theorem oneSidedLaplace_rayConvolutionPower {D : ℝ → ℂ} (hD : Integrable D)
    (hD0 : ∀ x ≤ 0, D x = 0) (k : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    oneSidedLaplace (rayConvolutionPower D k) s = (oneSidedLaplace D s) ^ (k + 1) := by
  induction k with
  | zero => simp [rayConvolutionPower]
  | succ k ih =>
    rw [rayConvolutionPower]
    change oneSidedLaplace (posConvolution D (rayConvolutionPower D k) (ContinuousLinearMap.mul ℝ ℂ) volume) s = _
    have h1 := integrableOn_exp_mul_of_integrable (D := D) (s := s) hD hs
    have h2 := integrableOn_exp_mul_of_integrable (D := rayConvolutionPower D k) (s := s)
      (integrable_rayConvolutionPower hD hD0 k) hs
    rw [oneSidedLaplace_posConvolution (f := D) (g := rayConvolutionPower D k) (s := s) h1 h2, ih]
    exact (pow_succ' (oneSidedLaplace D s) (k + 1)).symm

set_option maxHeartbeats 1000000 in
/-- The double Laplace transform of the power of a cut-density representation is
the Cauchy transform of the corresponding convolution power. -/
theorem oneSidedLaplace_densityLaplace_pow {D : ℝ → ℂ} (hD : Continuous D) (hDi : Integrable D)
    (hD0 : ∀ x ≤ 0, D x = 0) (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    oneSidedLaplace (fun t ↦ (densityLaplace D t) ^ (k + 1)) s =
      cauchyDensityTransform (rayConvolutionPower D k) s := by
  let Dk := rayConvolutionPower D k
  have hp : IntegrableOn Dk (Ioi (0 : ℝ)) := (integrable_rayConvolutionPower hDi hD0 k).integrableOn
  have hCut := oneSidedLaplace_cutDensity (D := Dk)
    (continuous_rayConvolutionPower hD k).measurable hp hs
  have heq (t : ℝ) (ht : 0 < t) :
      (densityLaplace D t) ^ (k + 1) = ∫ x in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * t) * Dk x := by
    have ht0 : 0 ≤ (t : ℂ).re := by simpa using ht.le
    rw [densityLaplace, ← oneSidedLaplace_rayConvolutionPower (D := D) hDi hD0 k ht0]
    unfold oneSidedLaplace
    simp_rw [show ∀ x : ℝ, -(t : ℂ) * x = -(x : ℂ) * t from fun x ↦ by ring, Dk]
  calc
    _ = oneSidedLaplace (fun t : ℝ ↦ ∫ x in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * t) * Dk x) s := by
      unfold oneSidedLaplace
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact congrArg (fun z ↦ Complex.exp (-s * (t : ℂ)) * z) (heq t ht)
    _ = _ := by
      rw [hCut, ← integral_indicator measurableSet_Ioi, cauchyDensityTransform]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : 0 < x
      · rw [indicator_of_mem (mem_Ioi.mpr hx)]
      · rw [indicator_of_notMem (mem_Ioi.not.mpr hx),
          rayConvolutionPower_eq_zero_of_nonpos hD0 k (le_of_not_gt hx), zero_div]

/-- The compactly supported cut-density Laplace transform is continuous on the real axis. -/
theorem continuous_densityLaplace {D : ℝ → ℂ} {L : ℝ} (hD : Continuous D) (hL : 0 ≤ L)
    (hD0 : ∀ x ≥ L, D x = 0) : Continuous (densityLaplace D) := by
  have heq : densityLaplace D = fun t : ℝ ↦ ∫ x : ℝ in 0..L, Complex.exp (-(t : ℂ) * x) * D x := by
    ext t
    rw [densityLaplace, oneSidedLaplace, intervalIntegral.integral_of_le hL,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : 0 < x
    · rw [indicator_of_mem (mem_Ioi.mpr hx)]
      by_cases hxL : x ≤ L
      · rw [indicator_of_mem (show x ∈ Ioc (0 : ℝ) L from ⟨hx, hxL⟩)]
      · rw [indicator_of_notMem (fun h : x ∈ Ioc (0 : ℝ) L ↦ hxL h.2), hD0 _ (lt_of_not_ge hxL).le,
          mul_zero]
    · rw [indicator_of_notMem (mem_Ioi.not.mpr hx),
        indicator_of_notMem (fun h : x ∈ Ioc (0 : ℝ) L ↦ hx h.1)]
  rw [heq]
  have h : Continuous (Function.uncurry (fun t x : ℝ ↦ Complex.exp (-(t : ℂ) * x) * D x)) := by
    unfold Function.uncurry
    fun_prop
  exact continuousOn_univ.mp (continuousOn_intervalIntegral_closed isClosed_univ h.continuousOn)

/-- The cut-density transform is uniformly bounded at positive real times. -/
theorem norm_densityLaplace_le {D : ℝ → ℂ} (hDi : Integrable D) {t : ℝ} (ht : 0 ≤ t) :
    ‖densityLaplace D t‖ ≤ ∫ x in Ioi (0 : ℝ), ‖D x‖ := by
  unfold densityLaplace oneSidedLaplace
  apply norm_integral_le_of_norm_le hDi.norm.integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [norm_mul, norm_exp, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg ht (mem_Ioi.mp hx).le)))

/-- The approximating error in the `(k+1)`-st Laplace power. -/
noncomputable def laplacePowerError (f D : ℝ → ℂ) (k : ℕ) : ℂ → ℂ :=
  oneSidedLaplace (fun t ↦ f t ^ (k + 1) - densityLaplace D t ^ (k + 1))

/-- The continuation of the `(k+1)`-st nonlinear term of the transformed boundary equation. -/
noncomputable def continuedPowerTransform (f D : ℝ → ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  cauchyDensityTransform (rayConvolutionPower D k) (s + k) + laplacePowerError f D k (s + k)

/-- The continued power agrees with the original Laplace transform in its
right half-plane of absolute convergence. -/
theorem continuedPowerTransform_eq {f D : ℝ → ℂ} (hf : Measurable f) (hD : Continuous D)
    (hDi : Integrable D) (hD0 : ∀ x ≤ 0, D x = 0) {L B : ℝ} (hL : 0 ≤ L)
    (hDL : ∀ x ≥ L, D x = 0) (hfb : ∀ t > 0, ‖f t‖ ≤ B)
    (k : ℕ) {s : ℂ} (hs : 0 < (s + (k : ℂ)).re) :
    continuedPowerTransform f D k s = oneSidedLaplace (fun t ↦ f t ^ (k + 1)) (s + k) := by
  rw [continuedPowerTransform, ← oneSidedLaplace_densityLaplace_pow hD hDi hD0 k hs, laplacePowerError]
  have hgb (t : ℝ) (ht : 0 < t) : ‖densityLaplace D t‖ ≤ ∫ x in Ioi (0 : ℝ), ‖D x‖ :=
    norm_densityLaplace_le hDi ht.le
  have hpow {g : ℝ → ℂ} (hm : Measurable g) {C : ℝ} (hC : ∀ t > 0, ‖g t‖ ≤ C) :
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s + (k : ℂ)) * t) * g t ^ (k + 1)) (Ioi (0 : ℝ)) := by
    have hi : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s + (k : ℂ)).re * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
    refine (hi.mul_const (C ^ (k + 1))).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_pow, norm_exp, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC t ht) _) (Real.exp_nonneg _)
  unfold oneSidedLaplace
  simp_rw [mul_sub]
  rw [integral_sub (hpow hf hfb) (hpow (continuous_densityLaplace hD hL hDL).measurable hgb),
    add_sub_cancel]

/-- The original exponential gap transform is a shifted Laplace power. -/
theorem gapTransform_eq_shiftedLaplacePower (u : ℝ → ℝ) (k : ℕ) (s : ℂ) :
    gapTransform u (k + 1) s =
      oneSidedLaplace (fun t ↦ (Complex.exp (t : ℂ) * (u t : ℂ)) ^ (k + 1)) (s + k) := by
  unfold gapTransform oneSidedLaplace laplaceWeight
  apply integral_congr_ae
  filter_upwards with t
  rw [mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The error term is holomorphic up to the real depth allowed by the cut error. -/
theorem analyticOnNhd_laplacePowerError_density {f D : ℝ → ℂ} (hf : Measurable f)
    (hD : Continuous D) {L B C l : ℝ} (hL : 0 ≤ L) (hDL : ∀ x ≥ L, D x = 0)
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hfB : ∀ t > 0, ‖f t‖ ≤ B)
    (hgB : ∀ t > 0, ‖densityLaplace D t‖ ≤ B)
    (herr : ∀ t > 0, ‖f t - densityLaplace D t‖ ≤ C * Real.exp (-l * t)) (k : ℕ) :
    AnalyticOnNhd ℂ (laplacePowerError f D k) {s | -l < s.re} :=
  analyticOnNhd_laplacePowerError hf (continuous_densityLaplace hD hL hDL).measurable
    (k + 1) hB hC hfB hgB herr

/-- The continued power is holomorphic on its slit half-plane. -/
theorem analyticOnNhd_continuedPowerTransform {f D : ℝ → ℂ}
    (hD : Continuous D) (hD0 : ∀ x ≤ 0, D x = 0) {L l : ℝ} (hL : 0 ≤ L)
    (hDL : ∀ x ≥ L, D x = 0) (k : ℕ)
    (hErr : AnalyticOnNhd ℂ (laplacePowerError f D k) {s | -l < s.re}) :
    AnalyticOnNhd ℂ (continuedPowerTransform f D k)
      {s : ℂ | -l < (s + (k : ℂ)).re ∧ s + (k : ℂ) ∈ slitPlane} := by
  let Lk := ((k + 1 : ℕ) : ℝ) * L
  have hLk : 0 ≤ Lk := by dsimp [Lk]; positivity
  have hK (x : ℝ) (hx : x ∉ Icc 0 Lk) : rayConvolutionPower D k x = 0 := by
    by_cases h0 : x ≤ 0
    · exact rayConvolutionPower_eq_zero_of_nonpos hD0 _ h0
    · exact rayConvolutionPower_eq_zero_of_ge hDL k (show Lk ≤ x from
        le_of_not_ge (fun h ↦ hx ⟨le_of_not_ge h0, h⟩))
  have hc := analyticOnNhd_cauchyDensityTransform (continuous_rayConvolutionPower hD k) hLk hK
  intro s hs
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ z + (k : ℂ)) s := analyticAt_id.add analyticAt_const
  unfold continuedPowerTransform
  apply AnalyticAt.add
  · have hmem : s + (k : ℂ) ∈ ((fun t : ℝ ↦ -(t : ℂ)) '' Icc 0 Lk)ᶜ := by
      rintro ⟨t, ht, he⟩
      have hslit := hs.2
      rw [← he] at hslit
      exact (neg_ofReal_mem_slitPlane.mp hslit).not_ge ht.1
    exact AnalyticAt.comp (f := fun z : ℂ ↦ z + (k : ℂ)) (x := s) (hc _ hmem) ha
  · exact AnalyticAt.comp (f := fun z : ℂ ↦ z + (k : ℂ)) (x := s) (hErr _ hs.1) ha

/-- Upper-bank extension of the continued power including its real-axis value. -/
noncomputable def continuedPowerUpperBank (f D : ℝ → ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  cauchyUpperBank (rayConvolutionPower D k) (s + k) + laplacePowerError f D k (s + k)

/-- Rotated lower-bank extension of the continued power including its real-axis value. -/
noncomputable def continuedPowerReflectedLowerBank (f D : ℝ → ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  cauchyReflectedLowerBank (rayConvolutionPower D k) (s - k) + laplacePowerError f D k (-s + k)

/-- The real-axis jump of the continued power is the shifted convolution power. -/
theorem continuedPowerBanks_sub_eq_jump (f D : ℝ → ℂ) (k : ℕ) (x : ℝ) :
    continuedPowerReflectedLowerBank f D k (x : ℂ) - continuedPowerUpperBank f D k (-(x : ℂ)) =
      (2 * (Real.pi : ℂ) * I) * rayConvolutionPower D k (x - k) := by
  have he : -(x : ℂ) + (k : ℂ) = -((x - (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
  unfold continuedPowerReflectedLowerBank continuedPowerUpperBank
  rw [add_sub_add_right_eq_sub, he, ← ofReal_natCast, ← ofReal_sub, cauchyBanks_sub_eq_jump]

/-- Both continued banks are continuous on the corresponding closed half-planes up to the
real depth allowed by the approximation error. -/
theorem continuousOn_continuedPowerBanks {f D : ℝ → ℂ}
    (hD : Continuous D) (hDi : Integrable D) (hD0 : ∀ x ≤ 0, D x = 0)
    {L l α B M : ℝ} (hL : 0 ≤ L) (hDL : ∀ x ≥ L, D x = 0)
    (hα : 0 < α) (hM : ∀ x, ‖D x‖ ≤ M)
    (hHolder : ∀ x y, ‖D x - D y‖ ≤ B * |x - y| ^ α) (k : ℕ)
    (hErr : AnalyticOnNhd ℂ (laplacePowerError f D k) {s | -l < s.re}) :
    ContinuousOn (continuedPowerUpperBank f D k) {s : ℂ | 0 ≤ s.im ∧ -l < (s + (k : ℂ)).re} ∧
      ContinuousOn (continuedPowerReflectedLowerBank f D k)
        {s : ℂ | 0 ≤ s.im ∧ -l < (-s + (k : ℂ)).re} := by
  let Lk := ((k + 1 : ℕ) : ℝ) * L
  have hLk : 0 ≤ Lk := by dsimp [Lk]; positivity
  have hK (x : ℝ) (hx : Lk < |x|) : rayConvolutionPower D k x = 0 := by
    by_cases h0 : x ≤ 0
    · exact rayConvolutionPower_eq_zero_of_nonpos hD0 _ h0
    · rw [abs_of_pos (lt_of_not_ge h0)] at hx
      exact rayConvolutionPower_eq_zero_of_ge hDL k hx.le
  obtain ⟨hKi, hKM, hKB⟩ := rayConvolutionPower_holder_growth hD hDi hD0 hM hHolder k
  have hU := continuousOn_cauchyUpperBank (continuous_rayConvolutionPower hD k) hKi hα hLk hKM hK hKB
  have hLw := continuousOn_cauchyReflectedLowerBank (continuous_rayConvolutionPower hD k) hKi hα hLk hKM hK hKB
  have hEc : ContinuousOn (laplacePowerError f D k) {s | -l < s.re} := hErr.continuousOn
  constructor
  · apply ContinuousOn.add
    · exact hU.comp (f := fun s : ℂ ↦ s + (k : ℂ)) (by fun_prop) (fun s hs ↦ by
        change 0 ≤ (s + (k : ℂ)).im
        simpa using hs.1)
    · exact hEc.comp (f := fun s : ℂ ↦ s + (k : ℂ)) (by fun_prop) (fun _ hs ↦ hs.2)
  · apply ContinuousOn.add
    · exact hLw.comp (f := fun s : ℂ ↦ s - (k : ℂ)) (by fun_prop) (fun s hs ↦ by
        change 0 ≤ (s - (k : ℂ)).im
        simpa using hs.1)
    · exact hEc.comp (f := fun s : ℂ ↦ -s + (k : ℂ)) (by fun_prop) (fun _ hs ↦ hs.2)

/-- The upper extension is the continued transform above the cut. -/
theorem continuedPowerUpperBank_eq {f D : ℝ → ℂ} (k : ℕ) {s : ℂ} (hs : 0 < s.im) :
    continuedPowerUpperBank f D k s = continuedPowerTransform f D k s := by
  unfold continuedPowerUpperBank continuedPowerTransform
  rw [cauchyUpperBank_eq]
  simpa using hs.ne'

/-- The rotated lower extension is the continued transform at the corresponding lower point. -/
theorem continuedPowerReflectedLowerBank_eq {f D : ℝ → ℂ} (k : ℕ) {s : ℂ} (hs : 0 < s.im) :
    continuedPowerReflectedLowerBank f D k s = continuedPowerTransform f D k (-s) := by
  unfold continuedPowerReflectedLowerBank continuedPowerTransform
  rw [cauchyReflectedLowerBank_eq (by simpa using hs.ne')]
  rw [show -(s - (k : ℂ)) = -s + (k : ℂ) by ring]

/-- The continued power is bounded away from the edge of its convergence
half-plane at large imaginary heights. -/
theorem exists_bound_continuedPowerTransform {f D : ℝ → ℂ}
    (hDi : Integrable D) (hD0 : ∀ x ≤ 0, D x = 0) (k : ℕ) {B C l δ : ℝ}
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hfB : ∀ t > 0, ‖f t‖ ≤ B) (hgB : ∀ t > 0, ‖densityLaplace D t‖ ≤ B)
    (herr : ∀ t > 0, ‖f t - densityLaplace D t‖ ≤ C * Real.exp (-l * t)) :
    ∃ K ≥ (0 : ℝ), ∀ s : ℂ, δ ≤ (s + (k : ℂ)).re + l → 1 ≤ |s.im| →
      ‖continuedPowerTransform f D k s‖ ≤ K := by
  let P := rayConvolutionPower D k
  let N := ∫ x : ℝ, ‖P x‖
  let E := ((k + 1 : ℕ) : ℝ) * B ^ (k + 1) * C / δ
  have hN : 0 ≤ N := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  refine ⟨N + E, by dsimp [E]; positivity, fun s hs hi ↦ ?_⟩
  let z : ℂ := s + (k : ℂ)
  have hzIm : z.im = s.im := by simp [z]
  have hzAbs : 1 ≤ |z.im| := by rwa [hzIm]
  have hzNe : z.im ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hzAbs)
  have hCauchy : ‖cauchyDensityTransform P z‖ ≤ N * |z.im|⁻¹ :=
    norm_cauchyDensityTransform_le (integrable_rayConvolutionPower hDi hD0 k) hzNe
  have hE : ‖laplacePowerError f D k z‖ ≤ E :=
    norm_laplacePowerError_le (k + 1) hB hC hδ hfB hgB herr hs
  have hInv : |z.im|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hzAbs
  calc
    ‖continuedPowerTransform f D k s‖ ≤ ‖cauchyDensityTransform P z‖ + ‖laplacePowerError f D k z‖ :=
      norm_add_le _ _
    _ ≤ N + E := add_le_add (hCauchy.trans (mul_le_of_le_one_right hN hInv)) hE

end AmericanPut
