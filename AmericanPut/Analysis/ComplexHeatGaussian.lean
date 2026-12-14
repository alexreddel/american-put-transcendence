import AmericanPut.Analysis.SectorDuhamel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complex-time Gaussian bounds

On the heat sector the inverse time has positive real part comparable
to the reciprocal of the norm of time. The resulting real Gaussian
majorant controls spatial integration.
-/

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory Set

/-- The heat kernel with complex time in the right half-plane. -/
noncomputable def complexHeatGaussian (z : ℂ) (x : ℝ) : ℂ :=
  ((Real.sqrt (4 * Real.pi))⁻¹ : ℝ) * (z ^ ((-((1 : ℝ) / 2)) : ℂ)) *
    Complex.exp (-((x : ℂ) ^ 2) / (4 * z))

theorem timeSector_re_pos {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ) : 0 < z.re :=
  (abs_nonneg z.im).trans_lt hz.1

theorem timeSector_ne_zero {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ) : z ≠ 0 :=
  fun h ↦ (timeSector_re_pos hz).ne' (by rw [h, zero_re])

private theorem norm_le_two_re {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ) : ‖z‖ ≤ 2 * z.re := by
  have h := norm_le_abs_re_add_abs_im z
  rw [abs_of_pos (timeSector_re_pos hz)] at h
  linarith [hz.1]

/-- A pointwise Gaussian majorant uniform in the argument of the time. -/
theorem norm_complexHeatGaussian_le {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ) (x : ℝ) :
    ‖complexHeatGaussian z x‖ ≤ ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt ‖z‖)⁻¹) *
      Real.exp (-(1 / (8 * ‖z‖)) * x ^ 2) := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr (timeSector_ne_zero hz)
  have hRe : (1 / (8 * ‖z‖)) ≤ (4 * z)⁻¹.re := by
    rw [inv_re, normSq_eq_norm_sq, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num, mul_re]
    rw [show (4 : ℂ).re = 4 by norm_num, show (4 : ℂ).im = 0 by norm_num, zero_mul, sub_zero]
    apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos (mul_pos (by norm_num) hzp))).2
    nlinarith [mul_le_mul_of_nonneg_left (norm_le_two_re hz) hzp.le]
  have he : (-((x : ℂ) ^ 2) / (4 * z)).re = -(x ^ 2) * (4 * z)⁻¹.re := by
    rw [div_eq_mul_inv, ← ofReal_pow, ← ofReal_neg, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [complexHeatGaussian, norm_mul, norm_mul,
    show (-(↑(1 : ℝ) / 2) : ℂ) = ((-((1 : ℝ) / 2) : ℝ) : ℂ) by norm_num,
    norm_cpow_real, norm_exp, he, norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (4 * Real.pi))⁻¹),
    Real.rpow_neg (norm_nonneg z), ← Real.sqrt_eq_rpow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hRe (sq_nonneg x)])

theorem integrable_complexHeatGaussian {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ) :
    Integrable (complexHeatGaussian z) := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr (timeSector_ne_zero hz)
  apply ((integrable_exp_neg_mul_sq (b := 1 / (8 * ‖z‖)) (by positivity)).const_mul
    ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt ‖z‖)⁻¹)).mono'
  · unfold complexHeatGaussian
    fun_prop
  · exact Eventually.of_forall (norm_complexHeatGaussian_le hz)

/-- The complex heat Gaussian has a uniformly bounded spatial L¹ norm
on every sector with opening angle π/2. -/
theorem integral_norm_complexHeatGaussian_le {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ) :
    (∫ x : ℝ, ‖complexHeatGaussian z x‖) ≤
      (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt (8 * Real.pi) := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr (timeSector_ne_zero hz)
  have hI := (integrable_exp_neg_mul_sq (b := 1 / (8 * ‖z‖)) (by positivity)).const_mul
    ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt ‖z‖)⁻¹)
  refine (integral_mono (integrable_complexHeatGaussian hz).norm hI
      (norm_complexHeatGaussian_le hz)).trans_eq ?_
  rw [integral_const_mul, integral_gaussian]
  have he : Real.pi / (1 / (8 * ‖z‖)) = (8 * Real.pi) * ‖z‖ := by
    field_simp [hzp.ne']
  rw [he, Real.sqrt_mul (by positivity : 0 ≤ 8 * Real.pi)]
  field_simp [(Real.sqrt_pos.2 hzp).ne']

/-- The spatial derivative of the complex-time heat kernel. -/
noncomputable def complexHeatGaussianDx (z : ℂ) (x : ℝ) : ℂ :=
  - (x : ℂ) / (2 * z) * complexHeatGaussian z x

theorem hasDerivAt_complexHeatGaussian (z : ℂ) (x : ℝ) :
    HasDerivAt (complexHeatGaussian z) (complexHeatGaussianDx z x) x := by
  let A : ℂ := ((Real.sqrt (4 * Real.pi))⁻¹ : ℝ) * z ^ ((-((1 : ℝ) / 2)) : ℂ)
  have h : HasDerivAt (fun y : ℂ ↦ A * cexp (-y ^ 2 / (4 * z)))
      (A * (cexp (-(x : ℂ) ^ 2 / (4 * z)) * (-(2 * (x : ℂ)) / (4 * z)))) (x : ℂ) := by
    exact ((((hasDerivAt_pow 2 (x : ℂ)).neg.div_const (4 * z)).cexp).const_mul A).congr_deriv
      (by norm_num)
  apply h.comp_ofReal.congr_deriv
  change A * (cexp (-(x : ℂ) ^ 2 / (4 * z)) * (-(2 * (x : ℂ)) / (4 * z))) =
    -(x : ℂ) / (2 * z) * (A * cexp (-(x : ℂ) ^ 2 / (4 * z)))
  calc
    _ = (-(2 * (x : ℂ)) / (4 * z)) * (A * cexp (-(x : ℂ) ^ 2 / (4 * z))) := by ring
    _ = _ := by
      congr 1
      by_cases hz : z = 0
      · simp [hz]
      · field_simp
        ring

private theorem integrable_abs_mul_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ |x| * Real.exp (-b * x ^ 2)) := by
  convert (integrable_mul_exp_neg_mul_sq hb).norm using 1
  funext x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

private theorem integral_abs_mul_gaussian {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, |x| * Real.exp (-b * x ^ 2)) = b⁻¹ := by
  let f : ℝ → ℝ := fun x ↦ |x| * Real.exp (-b * x ^ 2)
  have hd : (∫ x : ℝ in Iic 0, f x) = ∫ x : ℝ in Ioi 0, f x := by
    calc
      _ = ∫ x : ℝ in Ioi 0, f (-x) := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 f).symm
      _ = _ := by simp [f]
  have hh : (∫ x : ℝ in Ioi 0, f x) = (2 * b)⁻¹ := by
    calc
      _ = ∫ x : ℝ in Ioi 0, x * Real.exp (-b * x ^ 2) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        change |x| * Real.exp (-b * x ^ 2) = x * Real.exp (-b * x ^ 2)
        rw [abs_of_pos (show 0 < x from hx)]
      _ = _ := by
        apply Complex.ofReal_injective
        rw [← integral_complex_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
          (f := fun x : ℝ ↦ x * Real.exp (-b * x ^ 2))]
        push_cast
        exact integral_mul_cexp_neg_mul_sq (show 0 < (b : ℂ).re by simpa using hb)
  change ∫ x, f x = _
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi (integrable_abs_mul_gaussian hb),
    compl_Ioi, hd, hh]
  field_simp [hb.ne']
  norm_num

theorem norm_complexHeatGaussianDx_le {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ) (x : ℝ) :
    ‖complexHeatGaussianDx z x‖ ≤
      (((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt ‖z‖)⁻¹) / (2 * ‖z‖)) *
        (|x| * Real.exp (-(1 / (8 * ‖z‖)) * x ^ 2)) := by
  rw [complexHeatGaussianDx, norm_mul, norm_div, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (mul_le_mul_of_nonneg_left (norm_complexHeatGaussian_le hz x) (by positivity)).trans_eq
    (by ring)

theorem integrable_complexHeatGaussianDx {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ) :
    Integrable (complexHeatGaussianDx z) := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr (timeSector_ne_zero hz)
  apply ((integrable_abs_mul_gaussian (b := 1 / (8 * ‖z‖)) (by positivity)).const_mul
    (((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt ‖z‖)⁻¹) / (2 * ‖z‖))).mono'
  · unfold complexHeatGaussianDx complexHeatGaussian
    fun_prop
  · exact Eventually.of_forall (norm_complexHeatGaussianDx_le hz)

theorem integral_norm_complexHeatGaussianDx_le {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ) :
    (∫ x : ℝ, ‖complexHeatGaussianDx z x‖) ≤
      4 * (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt ‖z‖)⁻¹ := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr (timeSector_ne_zero hz)
  have hI := (integrable_abs_mul_gaussian (b := 1 / (8 * ‖z‖)) (by positivity)).const_mul
    (((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt ‖z‖)⁻¹) / (2 * ‖z‖))
  refine (integral_mono (integrable_complexHeatGaussianDx hz).norm hI
    (norm_complexHeatGaussianDx_le hz)).trans_eq ?_
  rw [integral_const_mul, integral_abs_mul_gaussian (by positivity), one_div, inv_inv]
  field_simp [hzp.ne']
  norm_num

@[simp]
theorem complexHeatGaussian_neg (z : ℂ) (x : ℝ) :
    complexHeatGaussian z (-x) = complexHeatGaussian z x := by
  simp [complexHeatGaussian]

@[simp]
theorem complexHeatGaussianDx_neg (z : ℂ) (x : ℝ) :
    complexHeatGaussianDx z (-x) = -complexHeatGaussianDx z x := by
  simp [complexHeatGaussianDx, ← neg_div, ← neg_mul]

set_option maxHeartbeats 900000 in
theorem analyticOnNhd_complexHeatGaussian (δ x : ℝ) :
    AnalyticOnNhd ℂ (fun z ↦ complexHeatGaussian z x) (timeSector δ) := by
  have hpow : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ ((-((1 : ℝ) / 2)) : ℂ)) (timeSector δ) :=
    fun z hz ↦ (Complex.hasStrictDerivAt_cpow_const (Or.inl (timeSector_re_pos hz))).hasDerivAt
      |>.differentiableAt |>.differentiableWithinAt
  have hpow' := hpow.analyticOnNhd (isOpen_timeSector δ)
  intro z hz
  have hd : AnalyticAt ℂ (fun w : ℂ ↦ 4 * w) z :=
    (analyticAt_const (v := (4 : ℂ))).mul analyticAt_id
  have hb : AnalyticAt ℂ (fun w : ℂ ↦ -((x : ℂ) ^ 2) / (4 * w)) z :=
    (analyticAt_const (v := -((x : ℂ) ^ 2))).div hd
      (mul_ne_zero (by norm_num) (timeSector_ne_zero hz))
  exact ((analyticAt_const (v := (((Real.sqrt (4 * Real.pi))⁻¹ : ℝ) : ℂ))).mul
      (hpow' z hz)).mul (analyticAt_cexp.comp hb)

theorem analyticOnNhd_complexHeatGaussianDx (δ x : ℝ) :
    AnalyticOnNhd ℂ (fun z ↦ complexHeatGaussianDx z x) (timeSector δ) := by
  intro z hz
  exact (analyticAt_const.div (analyticAt_const.mul analyticAt_id)
    (mul_ne_zero (by norm_num) (timeSector_ne_zero hz))).mul
      (analyticOnNhd_complexHeatGaussian δ x z hz)

end AmericanPut.Analysis
