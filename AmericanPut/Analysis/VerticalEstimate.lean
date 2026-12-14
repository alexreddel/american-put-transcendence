import AmericanPut.Analysis.FourierSmoothing
import AmericanPut.Analysis.ScaledContourEstimate

/-!
# Vertical integral after smoothing

An (m)th power of the Laplace variable adds (m) to the polynomial
growth exponent of the transform.
-/

namespace AmericanPut

open Complex MeasureTheory

/-- Uniform control of a smoothed vertical line integral at real coordinate
`x`. The constant is independent of time and smoothing width. -/
theorem norm_smoothed_vertical_le (F : ℂ → ℂ) (q m B : ℕ) (x : ℝ)
    {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ y : ℝ, ‖F (x + y * I)‖ ≤ A * (1 + |y|) ^ B) :
    ∃ C ≥ (0 : ℝ), ∀ h t : ℝ, 0 < h → h ≤ 1 →
      ‖∫ y : ℝ, exp (((x : ℂ) + y * I) * t) *
        (((x : ℂ) + y * I) ^ m * F (x + y * I) *
          smoothingMultiplier (momentKernel q) ((h : ℂ) * ((x : ℂ) + y * I)))‖ ≤
        C * Real.exp (x * t) / h ^ (B + m + 1) := by
  obtain ⟨T, hT, hrapid⟩ := smoothingMultiplier_rapid_decay q (B + m + 2)
  let C := A * (1 + |x|) ^ m * (T * Real.exp |x|)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C * Real.pi, by positivity, fun h t hh hh' ↦ ?_⟩
  let G := fun y : ℝ ↦ exp (((x : ℂ) + y * I) * t) *
        (((x : ℂ) + y * I) ^ m * F (x + y * I) *
          smoothingMultiplier (momentKernel q) ((h : ℂ) * ((x : ℂ) + y * I)))
  have hpt (y : ℝ) :
      ‖G y‖ ≤ (C * Real.exp (x * t)) * (1 + |y|) ^ (B + m) /
        (1 + h * |y|) ^ (B + m + 2) := by
    let s : ℂ := x + y * I
    have hsre : s.re = x := by simp [s, mul_re]
    have hsim : s.im = y := by simp [s, mul_im]
    have hsN : ‖s‖ ≤ (1 + |x|) * (1 + |y|) := by
      have hadd := norm_add_le (x : ℂ) ((y : ℂ) * I)
      have hadd' : ‖s‖ ≤ |x| + |y| := by
        simpa [s, norm_mul, Real.norm_eq_abs] using hadd
      exact hadd'.trans (by nlinarith [abs_nonneg x, abs_nonneg y, mul_nonneg (abs_nonneg x) (abs_nonneg y)])
    have hse : ‖exp (s * t)‖ = Real.exp (x * t) := by simp [norm_exp, mul_re, hsre]
    have hzre : |((h : ℂ) * s).re| ≤ |x| := by
      rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hsre, abs_mul, abs_of_pos hh]
      exact mul_le_of_le_one_left (abs_nonneg _) hh'
    have hm : (1 + h * |y|) ^ (B + m + 2) ≤ (1 + ‖(h : ℂ) * s‖) ^ (B + m + 2) := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hh]
      gcongr
      simpa [hsim] using abs_im_le_norm s
    have hmult : ‖smoothingMultiplier (momentKernel q) ((h : ℂ) * s)‖ ≤
        T * Real.exp |x| / (1 + h * |y|) ^ (B + m + 2) := by
      apply (le_div_iff₀ (by positivity)).2
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans
        ((hrapid _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hzre) hT))
    change ‖exp (s * t) * (s ^ m * F s * _)‖ ≤ _
    rw [norm_mul, hse, norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ Real.exp (x * t) * ((((1 + |x|) * (1 + |y|)) ^ m * (A * (1 + |y|) ^ B)) *
          (T * Real.exp |x| / (1 + h * |y|) ^ (B + m + 2))) := by
        gcongr
        exact hF y
      _ = _ := by dsimp [C]; rw [mul_pow, pow_add]; ring
  have h := norm_integral_scaled_tail_le (B + m) (mul_nonneg hC (Real.exp_nonneg _))
    hh hh' hpt
  change ‖∫ y : ℝ, G y‖ ≤ _
  exact h.trans_eq (by ring)

end AmericanPut
