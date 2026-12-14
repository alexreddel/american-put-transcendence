import AmericanPut.Analysis.ShiftSeparation
import Mathlib.Analysis.Convolution

/-!
# Convolution of integer shifts

For functions on the positive ray, integer shifts add under forward convolution.
Multiplication by the negative argument of a translated function gives the corresponding
integer correction in the shifted coordinate.
-/

open MeasureTheory Set
open scoped Convolution

namespace AmericanPut

private theorem integerShift_eq_translate {E : Type*} [Zero E]
    (n : ℕ) (f : ℝ → E) (x : ℝ) :
    integerShift n f x = indicator (Ioi (0 : ℝ)) f (x - n) := by
  simp only [integerShift, indicator, mem_Ioi, sub_pos]

private theorem indicator_integerShift {A : Type*} [Zero A] (j : ℕ) (u : ℝ → A) (y : ℝ) :
    indicator (Ioi (0 : ℝ)) (integerShift j u) y = integerShift j u y := by
  by_cases hy : 0 < y
  · exact indicator_of_mem hy _
  · simp [indicator_of_notMem (mem_Ioi.not.mpr hy), integerShift,
      show ¬ (j : ℝ) < y from fun h ↦ hy ((Nat.cast_nonneg j).trans_lt h)]

/-- A forward convolution of two integer translates is translated by the sum of their indices. -/
theorem posConvolution_integerShift {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) (m n : ℕ) (f : ℝ → E) (g : ℝ → F) :
    posConvolution (integerShift m f) (integerShift n g) L =
      integerShift (m + n) (posConvolution f g L) := by
  ext x
  rw [posConvolution_eq_convolution_indicator _ _ L volume, convolution_def]
  simp_rw [indicator_integerShift]
  simp only [integerShift_eq_translate]
  let f₀ := indicator (Ioi (0 : ℝ)) f
  let g₀ := indicator (Ioi (0 : ℝ)) g
  calc
    (∫ t : ℝ, L (f₀ (t - m)) (g₀ (x - t - n))) =
        ∫ t : ℝ, L (f₀ t) (g₀ (x - (m + n : ℕ) - t)) := by
      rw [← integral_add_right_eq_self
        (fun t : ℝ ↦ L (f₀ t) (g₀ (x - (m + n : ℕ) - t))) (-(m : ℝ))]
      apply integral_congr_ae
      filter_upwards with t
      simp only [Nat.cast_add, ← sub_eq_add_neg]
      congr 2
      ring
    _ = _ := by
      by_cases hx : (↑(m + n) : ℝ) < x
      · rw [indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr hx)),
          posConvolution_eq_convolution_indicator _ _ L volume, convolution_def]
      · rw [indicator_of_notMem (mem_Ioi.not.mpr (not_lt.mpr (sub_nonpos.mpr (le_of_not_gt hx))))]
        have hzero (t : ℝ) : L (f₀ t) (g₀ (x - (↑(m + n) : ℝ) - t)) = 0 := by
          by_cases ht : 0 < t
          · have hxt : ¬ 0 < x - (↑(m + n) : ℝ) - t := by
              linarith [le_of_not_gt hx]
            dsimp only [g₀]
            rw [indicator_of_notMem (mem_Ioi.not.mpr hxt), map_zero]
          · dsimp only [f₀]
            rw [indicator_of_notMem (mem_Ioi.not.mpr ht), map_zero]
            rfl
        simp only [hzero, integral_zero]

/-- Multiplication by a power of the negative argument before taking a shift can be moved
inside the shift by subtracting the integer shift from the new argument. -/
theorem neg_pow_mul_integerShift (n j : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    (- (x : ℂ)) ^ j * integerShift n f x =
      integerShift n (fun y ↦ (-(y : ℂ) - n) ^ j * f y) x := by
  by_cases hx : (n : ℝ) < x
  · simp only [integerShift, ite_eq_left hx, Complex.ofReal_sub, Complex.ofReal_natCast]
    congr 2
    ring
  · simp [integerShift, hx]

end AmericanPut
