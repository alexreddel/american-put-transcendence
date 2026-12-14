import AmericanPut.Analysis.ExponentialRemainder
import AmericanPut.Analysis.LaplaceAnalytic
import AmericanPut.Analysis.MomentKernel
import AmericanPut.Analysis.SegmentConvolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Fourier inversion after smoothing

Exponentially damping and extending by zero puts a one-sided Laplace transform
on a Fourier line. Convolution with a smooth compact kernel gives an integrable
Fourier transform and permits pointwise Fourier inversion on that line.
-/

open Complex Filter Function MeasureTheory Metric Set
open scoped FourierTransform Convolution ContDiff BigOperators

namespace AmericanPut

/-- The Laplace variable on the vertical line with real part `c`, parametrized according to
Mathlib's Fourier normalization. -/
noncomputable def laplaceFrequency (c ξ : ℝ) : ℂ := (c : ℂ) + (2 * Real.pi * ξ : ℝ) * I

/-- Exponentially damp the zero extension of the input from positive times. -/
noncomputable def dampedPositive (f : ℝ → ℂ) (c : ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (fun t ↦ Complex.exp (-(c : ℂ) * t) * f t)

/-- Entire multiplier used for smoothing. -/
noncomputable def smoothingMultiplier (η : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ v : ℝ, (η v : ℂ) * Complex.exp (s * v)

private noncomputable def dampedKernel (η : ℝ → ℝ) (c h : ℝ) (u : ℝ) : ℂ :=
  ((h⁻¹ * η (-u / h) : ℝ) : ℂ) * Complex.exp (-(c : ℂ) * u)

private theorem fourier_dampedPositive (f : ℝ → ℂ) (c ξ : ℝ) :
    𝓕 (dampedPositive f c) ξ = oneSidedLaplace f (laplaceFrequency c ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, oneSidedLaplace, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · simp only [dampedPositive, indicator_of_mem ht, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    unfold laplaceFrequency
    push_cast
    ring
  · simp [dampedPositive, indicator_of_notMem ht]

private theorem hasCompactSupport_dampedKernel {η : ℝ → ℝ} (hη : HasCompactSupport η)
    (c h : ℝ) (hh : h ≠ 0) : HasCompactSupport (dampedKernel η c h) := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.smul (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hh))).unit
  have heq : (fun u : ℝ ↦ η (-u / h)) = η ∘ e := by
    ext u
    change η (-u / h) = η (-(h⁻¹) * u)
    congr 1
    ring
  have hsupport : HasCompactSupport (fun u : ℝ ↦ η (-u / h)) := heq ▸ hη.comp_homeomorph e
  apply HasCompactSupport.of_support_subset_isCompact hsupport
  intro u hu
  by_contra hnot
  have hz : η (-u / h) = 0 := image_eq_zero_of_notMem_tsupport (f := fun u : ℝ ↦ η (-u / h)) hnot
  exact hu (by simp [dampedKernel, hz])

private theorem contDiff_dampedKernel {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (c h : ℝ) :
    ContDiff ℝ ∞ (dampedKernel η c h) := by
  have hc : ContDiff ℝ ∞ (fun v : ℝ ↦ (v : ℂ)) := Complex.ofRealCLM.contDiff
  have ha : ContDiff ℝ ∞ (fun u : ℝ ↦ h⁻¹ * η (-u / h)) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun u : ℝ ↦ -(c : ℂ) * (u : ℂ)) := contDiff_const.mul hc
  exact (hc.comp ha).mul hb.cexp

private theorem fourier_dampedKernel (η : ℝ → ℝ) (c h ξ : ℝ) (hh : 0 < h) :
    𝓕 (dampedKernel η c h) ξ = smoothingMultiplier η ((h : ℂ) * laplaceFrequency c ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let J := fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * u * ξ) * I) • dampedKernel η c h u
  have hchange := Measure.integral_comp_mul_left J (-h)
  rw [inv_neg, abs_neg, abs_of_pos (inv_pos.mpr hh)] at hchange
  have hchange' := congrArg (fun z : ℂ ↦ h • z) hchange
  simp only [smul_smul, mul_inv_cancel₀ hh.ne', one_smul] at hchange'
  change (∫ u : ℝ, J u) = _
  rw [← hchange', ← integral_smul, smoothingMultiplier]
  apply integral_congr_ae
  filter_upwards with v
  have hv : -(-h * v) / h = v := by
    field_simp
  unfold J dampedKernel laplaceFrequency
  simp only [hv, real_smul, smul_eq_mul]
  rw [ofReal_mul (h⁻¹) (η v), ofReal_inv]
  have hexp : Complex.exp (↑(-2 * Real.pi * (-h * v) * ξ : ℝ) * I) *
      Complex.exp (-(c : ℂ) * ↑(-h * v)) =
    Complex.exp ((h : ℂ) * ((c : ℂ) + (2 * Real.pi * ξ : ℝ) * I) * v) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [show (h : ℂ) * (Complex.exp (↑(-2 * Real.pi * (-h * v) * ξ : ℝ) * I) *
        ((h : ℂ)⁻¹ * (η v : ℂ) * Complex.exp (-(c : ℂ) * ↑(-h * v)))) =
      ((h : ℂ) * (h : ℂ)⁻¹) * (η v : ℂ) *
        (Complex.exp (↑(-2 * Real.pi * (-h * v) * ξ : ℝ) * I) *
          Complex.exp (-(c : ℂ) * ↑(-h * v))) from by ring]
  rw [mul_inv_cancel₀ (ofReal_ne_zero.mpr hh.ne'), one_mul, hexp]

private theorem fourierInv_smoothingConvolution {g ψ : ℝ → ℂ} (hg : Integrable g)
    (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ) :
    𝓕⁻ (fun ξ ↦ 𝓕 g ξ * 𝓕 ψ ξ) = convolution g ψ (ContinuousLinearMap.mul ℂ ℂ) volume := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψs
  have heq : 𝓕 (convolution g ψ B volume) = fun ξ ↦ 𝓕 g ξ * 𝓕 ψ ξ := by
    ext ξ
    exact Real.fourier_bilin_convolution_eq B hg hψi ξ
  have hψF : Integrable (𝓕 ψ) := (𝓕 (hψs.toSchwartzMap hψ)).integrable
  have hp : Integrable (fun ξ ↦ 𝓕 g ξ * 𝓕 ψ ξ) := by
    apply hψF.bdd_mul (c := ∫ t, ‖g t‖)
    · have hcont : Continuous (𝓕 g) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hg
      exact hcont.aestronglyMeasurable
    · exact Eventually.of_forall fun ξ ↦ Real.norm_fourier_le_integral_norm g ξ
  rw [← heq]
  apply (hψs.continuous_convolution_right B hg.locallyIntegrable hψ.continuous).fourierInv_fourier_eq
  · exact hg.integrable_convolution B hψi
  · rw [heq]
    exact hp

/-- Pointwise Fourier inversion of the smoothed, damped input on a fixed vertical line.
The undamped form follows by expanding the convolution and multiplying by `exp (c*t)`. -/
theorem smoothed_laplace_fourier_damped (f : ℝ → ℂ) (q : ℕ) (c h t : ℝ) (hh : 0 < h)
    (hf : Integrable (dampedPositive f c)) :
    convolution (dampedPositive f c) (dampedKernel (momentKernel q) c h)
        (ContinuousLinearMap.mul ℂ ℂ) volume t =
      ∫ ξ : ℝ, Complex.exp ((2 * Real.pi * ξ * t : ℝ) * I) *
        (oneSidedLaplace f (laplaceFrequency c ξ) *
          smoothingMultiplier (momentKernel q) ((h : ℂ) * laplaceFrequency c ξ)) := by
  have hs := hasCompactSupport_dampedKernel (hasCompactSupport_momentKernel q) c h hh.ne'
  have hd := contDiff_dampedKernel (contDiff_momentKernel q (n := ⊤)) c h
  rw [← fourierInv_smoothingConvolution hf hd hs, Real.fourierInv_eq']
  simp_rw [fourier_dampedPositive, fourier_dampedKernel _ _ _ _ hh, smul_eq_mul,
    Real.inner_apply, mul_assoc]

private theorem convolution_dampedKernel_eq (f : ℝ → ℂ) (q : ℕ) (c h t : ℝ)
    (hh : 0 < h) (ht : h < t) :
    convolution (dampedPositive f c) (dampedKernel (momentKernel q) c h)
        (ContinuousLinearMap.mul ℂ ℂ) volume t =
      Complex.exp (-(c : ℂ) * t) * ∫ v : ℝ, (momentKernel q v : ℂ) * f (t + h * v) := by
  rw [convolution_mul_swap]
  let J := fun u : ℝ ↦ dampedPositive f c (t - u) * dampedKernel (momentKernel q) c h u
  have hchange := Measure.integral_comp_mul_left J (-h)
  rw [inv_neg, abs_neg, abs_of_pos (inv_pos.mpr hh)] at hchange
  have hchange' := congrArg (fun z : ℂ ↦ h • z) hchange
  simp only [smul_smul, mul_inv_cancel₀ hh.ne', one_smul] at hchange'
  change (∫ u : ℝ, J u) = _
  rw [← hchange', ← integral_smul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  have harg : -(-h * v) / h = v := by field_simp
  have hvarg : t - (-h * v) = t + h * v := by ring
  by_cases hη : momentKernel q v = 0
  · unfold J dampedKernel
    rw [harg, hη]
    simp
  · have hv : |v| ≤ 1 / 2 := by
      have hmem := momentKernel_support q (show v ∈ support (momentKernel q) from hη)
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hmem
    have hpos : 0 < t + h * v := by
      have hvlow : -v ≤ (1 / 2 : ℝ) := (neg_le_abs v).trans hv
      nlinarith [mul_nonneg hh.le (show 0 ≤ v + 1 / 2 by linarith)]
    unfold J dampedKernel dampedPositive
    simp only [harg, real_smul, hvarg, indicator_of_mem (mem_Ioi.mpr hpos)]
    rw [ofReal_mul (h⁻¹) (momentKernel q v), ofReal_inv]
    have hexp : Complex.exp (-(c : ℂ) * ↑(t + h * v)) * Complex.exp (-(c : ℂ) * ↑(-h * v)) =
        Complex.exp (-(c : ℂ) * t) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      _ = ((h : ℂ) * (h : ℂ)⁻¹) * ((momentKernel q v : ℂ) * f (t + h * v)) *
          (Complex.exp (-(c : ℂ) * ↑(t + h * v)) * Complex.exp (-(c : ℂ) * ↑(-h * v))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (ofReal_ne_zero.mpr hh.ne'), one_mul, hexp, mul_comm]

/-- Smoothing gives pointwise inversion on the vertical line, in the Fourier parametrization.
The scale must be positive and smaller than the evaluation time. -/
theorem smoothed_laplace_fourier (f : ℝ → ℂ) (q : ℕ) (c h t : ℝ) (hh : 0 < h) (ht : h < t)
    (hf : Integrable (dampedPositive f c)) :
    (∫ v : ℝ, (momentKernel q v : ℂ) * f (t + h * v)) =
      ∫ ξ : ℝ, Complex.exp (laplaceFrequency c ξ * t) *
        (oneSidedLaplace f (laplaceFrequency c ξ) *
          smoothingMultiplier (momentKernel q) ((h : ℂ) * laplaceFrequency c ξ)) := by
  have hct : Complex.exp ((c : ℂ) * t) * Complex.exp (-(c : ℂ) * t) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  calc
    _ = Complex.exp ((c : ℂ) * t) *
        (convolution (dampedPositive f c) (dampedKernel (momentKernel q) c h)
          (ContinuousLinearMap.mul ℂ ℂ) volume t) := by
      rw [convolution_dampedKernel_eq f q c h t hh ht, ← mul_assoc, hct, one_mul]
    _ = _ := by
      rw [smoothed_laplace_fourier_damped f q c h t hh hf, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      unfold laplaceFrequency
      push_cast
      ring

private theorem integrable_momentKernel_mul (q : ℕ) {g : ℝ → ℂ} (hg : Continuous g) :
    Integrable (fun v : ℝ ↦ (momentKernel q v : ℂ) * g v) := by
  have hη := (contDiff_momentKernel q (n := 0)).continuous
  apply (Complex.continuous_ofReal.comp hη |>.mul hg).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 2)) ?_
  intro v hv
  apply momentKernel_support q
  by_contra hηv
  exact hv (by simp [notMem_support.mp hηv])

/-- Each of the first `q` Taylor terms after the constant integrates to zero against the kernel.
The integrated remainder gives the error bound for the multiplier near the cut. -/
theorem norm_smoothingMultiplier_sub_one_le (q : ℕ) (z : ℂ) :
    ‖smoothingMultiplier (momentKernel q) z - 1‖ ≤
      (∫ v : ℝ, ‖momentKernel q v‖) * (‖z‖ ^ (q + 1) * Real.exp ‖z‖) := by
  let a (k : ℕ) (v : ℝ) := (z * (v : ℂ)) ^ k / (k.factorial : ℂ)
  have ha (k : ℕ) : Continuous (a k) := by unfold a; fun_prop
  have hi (k : ℕ) : Integrable (fun v : ℝ ↦ (momentKernel q v : ℂ) * a k v) :=
    integrable_momentKernel_mul q (ha k)
  have heval (k : ℕ) : (∫ v : ℝ, (momentKernel q v : ℂ) * a k v) =
      (z ^ k / (k.factorial : ℂ)) * (kernelMoment (momentKernel q) k : ℂ) := by
    unfold kernelMoment
    rw [← integral_complex_ofReal, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    unfold a
    rw [ofReal_mul, ofReal_pow, mul_pow]
    ring
  have hsum : (∫ v : ℝ, (momentKernel q v : ℂ) * ∑ k ∈ Finset.range (q + 1), a k v) = 1 := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (fun k _ ↦ hi k), Finset.sum_eq_single 0]
    · simp [heval]
    · intro k hk hk0
      rw [heval, kernelMoment_momentKernel_pos (Nat.pos_of_ne_zero hk0)
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      simp
    · intro hzero
      exact (hzero (Finset.mem_range.mpr (Nat.succ_pos _))).elim
  have hleft : Integrable (fun v : ℝ ↦ (momentKernel q v : ℂ) * Complex.exp (z * v)) :=
    integrable_momentKernel_mul q (by fun_prop)
  have hright : Integrable (fun v : ℝ ↦ (momentKernel q v : ℂ) *
      ∑ k ∈ Finset.range (q + 1), a k v) :=
    integrable_momentKernel_mul q (continuous_finsetSum _ fun k _ ↦ ha k)
  have hηi : Integrable (momentKernel q) :=
    (contDiff_momentKernel q (n := 0)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_momentKernel q)
  let C := ‖z‖ ^ (q + 1) * Real.exp ‖z‖
  unfold smoothingMultiplier
  rw [← hsum, ← integral_sub hleft hright, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hηi.norm.mul_const C)
  filter_upwards with v
  by_cases hv : momentKernel q v = 0
  · simp [hv]
  have hmem := momentKernel_support q (show v ∈ support (momentKernel q) from hv)
  have hvbound : ‖(v : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (by simpa [Metric.mem_closedBall, Real.dist_eq] using hmem : |v| ≤ 1 / 2).trans (by norm_num)
  have hznorm : ‖z * (v : ℂ)‖ ≤ ‖z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hvbound
  have hreal : max 0 (z * (v : ℂ)).re ≤ ‖z‖ :=
    max_le (norm_nonneg _) ((re_le_norm _).trans hznorm)
  change ‖_‖ ≤ ‖momentKernel q v‖ * C
  rw [← mul_sub, norm_mul, Complex.norm_real]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_cexp_sub_partialSum_le (z * (v : ℂ)) q).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hznorm _) (Real.exp_le_exp.mpr hreal)
      (Real.exp_nonneg _) (by positivity))

private theorem integral_weighted_iteratedDeriv {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgs : HasCompactSupport g) (n : ℕ) (z : ℂ) :
    (∫ v : ℝ, iteratedDeriv n g v * Complex.exp (z * v)) =
      (-z) ^ n * ∫ v : ℝ, g v * Complex.exp (z * v) := by
  have hs (k : ℕ) : HasCompactSupport (iteratedDeriv k g) := by
    induction k with
    | zero => simpa using hgs
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hc (k : ℕ) : Continuous (iteratedDeriv k g) :=
    ContDiff.continuous_iteratedDeriv k hg (WithTop.coe_le_coe.mpr le_top)
  have hce : Continuous (fun v : ℝ ↦ Complex.exp (z * v)) := by fun_prop
  have hcz : Continuous (fun v : ℝ ↦ z * Complex.exp (z * v)) := continuous_const.mul hce
  have he (v : ℝ) : HasDerivAt (fun x : ℝ ↦ Complex.exp (z * x))
      (z * Complex.exp (z * v)) v := by
    simpa only [ofReal_one, mul_one, one_mul, id_eq, mul_comm z] using
      ((hasDerivAt_id v).ofReal_comp.const_mul z).cexp
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : Differentiable ℝ (iteratedDeriv n g) :=
      ContDiff.differentiable_iteratedDeriv n hg (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
    have hdc : Continuous (deriv (iteratedDeriv n g)) := by
      rw [← iteratedDeriv_succ]
      exact hc (n + 1)
    have hint := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := iteratedDeriv n g) (u' := deriv (iteratedDeriv n g))
      (v := fun x : ℝ ↦ Complex.exp (z * x)) (v' := fun x : ℝ ↦ z * Complex.exp (z * x))
      (fun v _ ↦ (hn v).hasDerivAt) (fun v _ ↦ he v)
      (((hc n).mul hcz).integrable_of_hasCompactSupport (hs n).mul_right)
      ((hdc.mul hce).integrable_of_hasCompactSupport (hs n).deriv.mul_right)
      (((hc n).mul hce).integrable_of_hasCompactSupport (hs n).mul_right)
    simp_rw [show ∀ x : ℝ, iteratedDeriv n g x * (z * Complex.exp (z * x)) =
      z * (iteratedDeriv n g x * Complex.exp (z * x)) from fun x ↦ by ring,
      integral_const_mul, ih] at hint
    rw [iteratedDeriv_succ, ← neg_eq_iff_eq_neg.mpr hint, pow_succ]
    ring

/-- The smoothing multiplier decays faster than any inverse power in every vertical strip.
The real-part dependence is explicit for use with the scaled argument `h*s`. -/
theorem smoothingMultiplier_rapid_decay (q n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ z : ℂ,
    (1 + ‖z‖) ^ n * ‖smoothingMultiplier (momentKernel q) z‖ ≤ C * Real.exp |z.re| := by
  let g := fun v : ℝ ↦ (momentKernel q v : ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp (contDiff_momentKernel q (n := ⊤))
  have hgsub : support g ⊆ closedBall (0 : ℝ) (1 / 2) := by
    intro v hv
    apply momentKernel_support q
    by_contra hv'
    exact hv (by simp [g, notMem_support.mp hv'])
  have hgs := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hgsub
  have hds (m : ℕ) : tsupport (iteratedDeriv m g) ⊆ closedBall (0 : ℝ) (1 / 2) := by
    induction m with
    | zero =>
      rw [iteratedDeriv_zero]
      exact closure_minimal hgsub isClosed_closedBall
    | succ m ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
  let L (m : ℕ) : ℝ := ∫ v : ℝ, ‖iteratedDeriv m g v‖
  have hL (m : ℕ) : 0 ≤ L m := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hpow (m : ℕ) (z : ℂ) :
      ‖z‖ ^ m * ‖smoothingMultiplier (momentKernel q) z‖ ≤ L m * Real.exp |z.re| := by
    rw [show ‖z‖ ^ m * ‖smoothingMultiplier (momentKernel q) z‖ =
      ‖(-z) ^ m * smoothingMultiplier (momentKernel q) z‖ from by simp only [norm_mul, norm_pow, norm_neg]]
    change ‖(-z) ^ m * (∫ v : ℝ, g v * Complex.exp (z * v))‖ ≤ _
    rw [← integral_weighted_iteratedDeriv hg hgs m z]
    have hsc : HasCompactSupport (iteratedDeriv m g) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        ((subset_tsupport _).trans (hds m))
    have hcont := ContDiff.continuous_iteratedDeriv m hg (WithTop.coe_le_coe.mpr le_top)
    unfold L
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le ((hcont.integrable_of_hasCompactSupport hsc).norm.mul_const _)
    filter_upwards with v
    by_cases hv : v ∈ tsupport (iteratedDeriv m g)
    · rw [norm_mul, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      rw [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have habs : |v| ≤ 1 := by
        have ht := hds m hv
        exact (by simpa [Metric.mem_closedBall, Real.dist_eq] using ht : |v| ≤ 1 / 2).trans (by norm_num)
      calc
        z.re * v ≤ |z.re * v| := le_abs_self _
        _ = |z.re| * |v| := abs_mul _ _
        _ ≤ |z.re| := mul_le_of_le_one_right (abs_nonneg _) habs
    · simp [image_eq_zero_of_notMem_tsupport hv]
  refine ⟨(2 : ℝ) ^ n * (L 0 + L n), by positivity [hL 0, hL n], fun z ↦ ?_⟩
  by_cases hz : ‖z‖ ≤ 1
  · calc
      _ ≤ (2 : ℝ) ^ n * ‖smoothingMultiplier (momentKernel q) z‖ := by
        gcongr
        linarith
      _ ≤ _ := by
        have h0 := hpow 0 z
        simp only [pow_zero, one_mul] at h0
        calc
          _ ≤ (2 : ℝ) ^ n * (L 0 * Real.exp |z.re|) := by gcongr
          _ ≤ _ := by rw [mul_assoc]; gcongr; linarith [hL n]
  · calc
      _ ≤ (2 * ‖z‖) ^ n * ‖smoothingMultiplier (momentKernel q) z‖ := by
        gcongr
        linarith
      _ = (2 : ℝ) ^ n * (‖z‖ ^ n * ‖smoothingMultiplier (momentKernel q) z‖) := by rw [mul_pow, mul_assoc]
      _ ≤ (2 : ℝ) ^ n * (L n * Real.exp |z.re|) :=
        mul_le_mul_of_nonneg_left (hpow n z) (by positivity)
      _ ≤ _ := by rw [mul_assoc]; gcongr; linarith [hL 0]

/-- The multiplier is entire. Compact support makes the parameter integral a finite interval
integral of jointly continuous holomorphic integrands. -/
theorem analyticOnNhd_smoothingMultiplier (q : ℕ) :
    AnalyticOnNhd ℂ (smoothingMultiplier (momentKernel q)) univ := by
  have hη := (contDiff_momentKernel q (n := 0)).continuous
  have heq : smoothingMultiplier (momentKernel q) = fun z : ℂ ↦
      ∫ v : ℝ in (-1)..1, (momentKernel q v : ℂ) * Complex.exp (z * v) := by
    ext z
    rw [intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num),
      ← integral_indicator measurableSet_Ioc]
    unfold smoothingMultiplier
    apply integral_congr_ae
    filter_upwards with v
    by_cases hv : v ∈ Ioc (-1 : ℝ) 1
    · rw [indicator_of_mem hv]
    · rw [indicator_of_notMem hv]
      have hη0 : momentKernel q v = 0 := by
        apply notMem_support.mp
        intro hmem
        have habs : |v| ≤ 1 / 2 := by
          simpa [Metric.mem_closedBall, Real.dist_eq] using (momentKernel_support q hmem)
        apply hv
        rw [mem_Ioc, abs_le] at *
        constructor <;> linarith
      simp [hη0]
  rw [heq]
  apply analyticOnNhd_intervalIntegral isOpen_univ
  · have hcont : Continuous (uncurry (fun (z : ℂ) (v : ℝ) ↦
        (momentKernel q v : ℂ) * Complex.exp (z * v))) := by
      unfold uncurry
      fun_prop
    exact hcont.continuousOn
  · intro v _
    exact analyticOnNhd_const.mul ((analyticOnNhd_id.mul analyticOnNhd_const).cexp)

/-- The smoothed Fourier integrand is integrable after multiplication by any power of
the vertical Laplace variable. -/
theorem integrable_smoothingSpectralWeight {f : ℝ → ℂ} (q m : ℕ) (c h : ℝ) (hh : 0 < h)
    (hf : Integrable (dampedPositive f c)) :
    Integrable (fun ξ : ℝ ↦ (laplaceFrequency c ξ) ^ m *
      (oneSidedLaplace f (laplaceFrequency c ξ) *
        smoothingMultiplier (momentKernel q) ((h : ℂ) * laplaceFrequency c ξ))) := by
  let ψ := dampedKernel (momentKernel q) c h
  have hψs := hasCompactSupport_dampedKernel (hasCompactSupport_momentKernel q) c h hh.ne'
  have hψd := contDiff_dampedKernel (contDiff_momentKernel q (n := ⊤)) c h
  let Ψ := 𝓕 (hψs.toSchwartzMap hψd)
  have hcast : (fun v : ℝ ↦ (v : ℂ)).HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth
  have hlin : (laplaceFrequency c).HasTemperateGrowth := by
    have hp : (fun ξ : ℝ ↦ (2 : ℂ) * (Real.pi : ℂ) * (ξ : ℂ) * I).HasTemperateGrowth :=
      ((Function.HasTemperateGrowth.const _).mul hcast).mul (Function.HasTemperateGrowth.const _)
    unfold laplaceFrequency
    simp only [ofReal_mul]
    exact (Function.HasTemperateGrowth.const _).add hp
  have hΨ : Integrable (fun ξ : ℝ ↦ (laplaceFrequency c ξ) ^ m * 𝓕 ψ ξ) := by
    have h := (SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ ↦ (laplaceFrequency c ξ) ^ m) Ψ).integrable (μ := volume)
    refine h.congr (Eventually.of_forall fun ξ ↦ ?_)
    have hpow : (fun ξ : ℝ ↦ (laplaceFrequency c ξ) ^ m).HasTemperateGrowth := hlin.pow m
    rw [SchwartzMap.smulLeftCLM_apply_apply hpow, smul_eq_mul]
    rfl
  have hG : Continuous (𝓕 (dampedPositive f c)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  refine (hΨ.bdd_mul (c := ∫ t, ‖dampedPositive f c t‖) hG.aestronglyMeasurable
    (Eventually.of_forall (Real.norm_fourier_le_integral_norm (dampedPositive f c)))).congr ?_
  filter_upwards with ξ
  rw [fourier_dampedPositive, show 𝓕 ψ ξ = _ from fourier_dampedKernel _ _ _ _ hh]
  ring

end AmericanPut
