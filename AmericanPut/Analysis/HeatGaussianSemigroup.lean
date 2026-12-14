import AmericanPut.Analysis.StefanGaussian
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Real Gaussian convolution

Completing the square gives the real heat semigroup law and its first
spatial derivative. The drifted variants account for each Gaussian pulse
in the moving-boundary representation.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Topology

private theorem heatGaussian_mul_eq {h ℓ : ℝ} (hh : 0 < h) (hℓ : 0 < ℓ) (x y z : ℝ) :
    heatGaussian h (x - y) * heatGaussian ℓ (y + z) =
      heatGaussian (h + ℓ) (x + z) *
        heatGaussian (h * ℓ / (h + ℓ)) (y - (ℓ * x - h * z) / (h + ℓ)) := by
  have hs : 0 < h + ℓ := add_pos hh hℓ
  have hp : 0 < h * ℓ / (h + ℓ) := div_pos (mul_pos hh hℓ) hs
  have hroot : Real.sqrt (4 * Real.pi * h) * Real.sqrt (4 * Real.pi * ℓ) =
      Real.sqrt (4 * Real.pi * (h + ℓ)) * Real.sqrt (4 * Real.pi * (h * ℓ / (h + ℓ))) := by
    rw [← Real.sqrt_mul (by positivity [Real.pi_pos] : 0 ≤ 4 * Real.pi * h),
      ← Real.sqrt_mul (by positivity [Real.pi_pos] : 0 ≤ 4 * Real.pi * (h + ℓ))]
    congr 1
    field_simp [hs.ne']
  have he : -((x - y) ^ 2) / (4 * h) + -((y + z) ^ 2) / (4 * ℓ) =
      -((x + z) ^ 2) / (4 * (h + ℓ)) +
        -((y - (ℓ * x - h * z) / (h + ℓ)) ^ 2) / (4 * (h * ℓ / (h + ℓ))) := by
    field_simp [hs.ne', hh.ne', hℓ.ne', hp.ne']
    ring
  unfold heatGaussian
  nth_rw 1 [mul_mul_mul_comm]
  nth_rw 2 [mul_mul_mul_comm]
  rw [← mul_inv, ← mul_inv, ← Real.exp_add, ← Real.exp_add, hroot, he]

/-- Convolution of two real heat kernels adds their elapsed times. -/
theorem integral_heatGaussian_convolution {h ℓ : ℝ} (hh : 0 < h) (hℓ : 0 < ℓ) (x z : ℝ) :
    (∫ y : ℝ, heatGaussian h (x - y) * heatGaussian ℓ (y + z)) =
      heatGaussian (h + ℓ) (x + z) := by
  have hp : 0 < h * ℓ / (h + ℓ) := div_pos (mul_pos hh hℓ) (add_pos hh hℓ)
  simp_rw [heatGaussian_mul_eq hh hℓ, integral_const_mul, integral_heatGaussian hp, mul_one]

theorem abs_deriv_heatGaussian_le {h : ℝ} (hh : 0 < h) (x : ℝ) :
    |deriv (heatGaussian h) x| ≤ (Real.sqrt (4 * Real.pi))⁻¹ / h := by
  have hb := abs_deriv_stefanGaussian_le_of_time_le (k := 0) (h := h) (x + h) le_rfl hh le_rfl
  rw [(hasDerivAt_stefanGaussian_space 0 h (x + h)).deriv] at hb
  rw [(hasDerivAt_heatGaussian_space h x).deriv]
  simpa [stefanGaussian] using hb

set_option maxHeartbeats 800000 in
/-- A derivative on the first convolution factor differentiates the
resulting heat kernel. -/
theorem integral_deriv_heatGaussian_convolution {h ℓ : ℝ}
    (hh : 0 < h) (hℓ : 0 < ℓ) (x z : ℝ) :
    (∫ y : ℝ, deriv (heatGaussian h) (x - y) * heatGaussian ℓ (y + z)) =
      deriv (heatGaussian (h + ℓ)) (x + z) := by
  let F (x y : ℝ) := heatGaussian h (x - y) * heatGaussian ℓ (y + z)
  let D (x y : ℝ) := deriv (heatGaussian h) (x - y) * heatGaussian ℓ (y + z)
  let C := (Real.sqrt (4 * Real.pi))⁻¹ / h
  have hℓI : Integrable (fun y : ℝ ↦ heatGaussian ℓ (y + z)) := by
    simpa only [zero_mul, Real.exp_zero, one_mul, sub_neg_eq_add] using
      integrable_exp_mul_heatGaussian hℓ 0 (-z)
  have hFM (x : ℝ) : Measurable (F x) := by unfold F heatGaussian; fun_prop
  have hDM : Measurable (D x) := by
    have he (y : ℝ) := (hasDerivAt_heatGaussian_space h (x - y)).deriv
    simp_rw [D, he]
    unfold heatGaussian
    fun_prop
  have hFI : Integrable (F x) := by
    have hp : 0 < h * ℓ / (h + ℓ) := div_pos (mul_pos hh hℓ) (add_pos hh hℓ)
    simp_rw [F, heatGaussian_mul_eq hh hℓ]
    have hI := integrable_exp_mul_heatGaussian hp 0 ((ℓ * x - h * z) / (h + ℓ))
    simp only [zero_mul, Real.exp_zero, one_mul] at hI
    exact hI.const_mul _
  have hBound (x y : ℝ) : ‖D x y‖ ≤ C * heatGaussian ℓ (y + z) := by
    simp only [D, norm_mul, Real.norm_eq_abs, abs_of_nonneg (heatGaussian_nonneg ℓ (y + z))]
    exact mul_le_mul_of_nonneg_right (abs_deriv_heatGaussian_le hh _) (heatGaussian_nonneg _ _)
  have hD (x y : ℝ) : HasDerivAt (F · y) (D x y) x := by
    simpa only [F, D, Function.comp_apply, id_eq, mul_one] using
      ((((hasDerivAt_heatGaussian_space h (x - y)).congr_deriv
        (hasDerivAt_heatGaussian_space h (x - y)).deriv.symm).comp x
          ((hasDerivAt_id x).sub_const y)).mul_const (heatGaussian ℓ (y + z)))
  have hInt := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := univ) (F := F) (F' := D)
      (bound := fun y ↦ C * heatGaussian ℓ (y + z)) univ_mem
      (Eventually.of_forall fun q ↦ (hFM q).aestronglyMeasurable) hFI hDM.aestronglyMeasurable
      (Eventually.of_forall fun y q _ ↦ hBound q y) (hℓI.const_mul C)
      (Eventually.of_forall fun y q _ ↦ hD q y)).2
  have hEq : (fun q ↦ ∫ y : ℝ, F q y) = fun q ↦ heatGaussian (h + ℓ) (q + z) :=
    funext fun q ↦ integral_heatGaussian_convolution hh hℓ q z
  rw [hEq] at hInt
  have hE : HasDerivAt (fun q ↦ heatGaussian (h + ℓ) (q + z))
      (deriv (heatGaussian (h + ℓ)) (x + z)) x := by
    change HasDerivAt (heatGaussian (h + ℓ) ∘ (fun q ↦ id q + z)) _ x
    simpa only [mul_one] using
      (((hasDerivAt_heatGaussian_space (h + ℓ) (x + z)).congr_deriv
        (hasDerivAt_heatGaussian_space (h + ℓ) (x + z)).deriv.symm).comp x
          ((hasDerivAt_id x).add_const z))
  exact hInt.unique hE

theorem integral_heatGaussian_stefanGaussian {h ℓ : ℝ}
    (hh : 0 < h) (hℓ : 0 < ℓ) (k x z : ℝ) :
    (∫ y : ℝ, heatGaussian h (x - y) * stefanGaussian k ℓ (y + z)) =
      Real.exp (-k * ℓ) * heatGaussian (h + ℓ) (x + (z + (k - 1) * ℓ)) := by
  simp_rw [stefanGaussian, mul_left_comm (heatGaussian h _) (Real.exp _), add_assoc,
    integral_const_mul, integral_heatGaussian_convolution hh hℓ]

theorem integral_deriv_heatGaussian_stefanGaussian {h ℓ : ℝ}
    (hh : 0 < h) (hℓ : 0 < ℓ) (k x z : ℝ) :
    (∫ y : ℝ, deriv (heatGaussian h) (x - y) * stefanGaussian k ℓ (y + z)) =
      Real.exp (-k * ℓ) * deriv (heatGaussian (h + ℓ)) (x + (z + (k - 1) * ℓ)) := by
  simp_rw [stefanGaussian, mul_left_comm (deriv (heatGaussian h) _) (Real.exp _), add_assoc,
    integral_const_mul, integral_deriv_heatGaussian_convolution hh hℓ]

end AmericanPut
