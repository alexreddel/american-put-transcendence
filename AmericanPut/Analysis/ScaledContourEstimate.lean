import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp

/-!
# Bounding the smoothed vertical contour

Polynomial growth of the transform combines with rapid decay of the
multiplier. Scaling the resulting integrable majorant costs one additional
power of the inverse smoothing width.
-/

namespace AmericanPut

open Complex MeasureTheory Real

theorem norm_integral_scaled_tail_le {f : ℝ → ℂ} {C h : ℝ} (B : ℕ)
    (hC : 0 ≤ C) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hf : ∀ y, ‖f y‖ ≤ C * (1 + |y|) ^ B / (1 + h * |y|) ^ (B + 2)) :
    ‖∫ y : ℝ, f y‖ ≤ C * Real.pi / h ^ (B + 1) := by
  let g := fun y : ℝ ↦ (1 + y ^ 2)⁻¹
  have hg : Integrable g := integrable_inv_one_add_sq
  have hgs : Integrable (fun y ↦ g (h * y)) := hg.comp_mul_left' hh.ne'
  have hG : Integrable (fun y ↦ (C / h ^ B) * g (h * y)) := hgs.const_mul _
  have hpt (y : ℝ) : ‖f y‖ ≤ (C / h ^ B) * g (h * y) := by
    have hhy : 0 ≤ h * |y| := by positivity
    have hb : 0 < 1 + h * |y| := by linarith
    have hb₁ : 1 + |y| ≤ (1 + h * |y|) / h := by
      apply (le_div_iff₀ hh).2
      linarith
    have hbpow := pow_le_pow_left₀ (show 0 ≤ 1 + |y| by positivity) hb₁ B
    have hden := pow_pos hb (B + 2)
    calc
      _ ≤ C * (1 + |y|) ^ B / (1 + h * |y|) ^ (B + 2) := hf y
      _ ≤ C * ((1 + h * |y|) / h) ^ B / (1 + h * |y|) ^ (B + 2) :=
        (div_le_div_iff_of_pos_right hden).2 (mul_le_mul_of_nonneg_left hbpow hC)
      _ = C / h ^ B * ((1 + h * |y|) ^ 2)⁻¹ := by
        rw [div_pow, pow_add]
        field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply inv_anti₀ (by positivity)
        have he : (h * |y|) ^ 2 = (h * y) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
        nlinarith
  apply (norm_integral_le_of_norm_le hG (Filter.Eventually.of_forall hpt)).trans_eq
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hh)]
  change (C / h ^ B) * (h⁻¹ * (∫ y : ℝ, g y)) = _
  unfold g
  rw [integral_univ_inv_one_add_sq, pow_succ]
  field_simp

end AmericanPut
