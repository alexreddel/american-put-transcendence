import AmericanPut.Analysis.PerpetualHeat

/-!
# Comparison of the perpetual price and the expiry payoff

In the normalized variables the two stock-price exponentials meet the payoff
with equal first derivatives at the perpetual exercise boundary.
-/

namespace AmericanPut

open Set

theorem initialHeatDensity_nonneg (p : Parameters) (X : ℝ) : 0 ≤ initialHeatDensity p X := by
  by_cases hX : X ∈ Ioc 0 (mu p)
  · have hXμ : X ∈ Iic (mu p) := hX.2
    have hA : 0 ≤ (1 + rho p) / 2 := div_nonneg (one_add_rho_pos p).le (by norm_num)
    have hB : 0 ≤ (1 - rho p) / 2 := div_nonneg (one_sub_rho_pos p).le (by norm_num)
    let y := X - mu p
    have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((1 - rho p) * y)) hA
    have hr := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(1 + rho p) * y)) hB
    have hsum : 1 ≤ (1 + rho p) / 2 * Real.exp ((1 - rho p) * y) +
        (1 - rho p) / 2 * Real.exp (-(1 + rho p) * y) := by
      calc
        1 = (1 + rho p) / 2 * ((1 - rho p) * y + 1) +
            (1 - rho p) / 2 * (-(1 + rho p) * y + 1) := by ring
        _ ≤ _ := add_le_add hl hr
    have he₀ : Real.exp (rho p * X) * ((1 + rho p) / 2 * Real.exp ((1 - rho p) * y)) =
        perpetualHeatEnvelope p X := by
      simp only [perpetualHeatEnvelope, indicator_of_mem hXμ]
      rw [mul_left_comm (Real.exp (rho p * X)), ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [y]
      ring
    have he₁ : Real.exp (rho p * X) * ((1 - rho p) / 2 * Real.exp (-(1 + rho p) * y)) =
        Real.exp (-X) := by
      rw [← exp_log_scale, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [y]
      ring
    have hweighted := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (rho p * X)).le
    rw [mul_one, mul_add, he₀, he₁] at hweighted
    simp only [initialHeatDensity, indicator_of_mem hX]
    linarith
  · by_cases hXμ : X ∈ Iic (mu p)
    · simp only [initialHeatDensity, perpetualHeatEnvelope, indicator_of_notMem hX,
        indicator_of_mem hXμ, sub_zero, add_zero]
      have := one_add_rho_pos p
      positivity
    · simp [initialHeatDensity, perpetualHeatEnvelope, hX, hXμ]

theorem initialHeatDensity_le_envelope (p : Parameters) (X : ℝ) :
    initialHeatDensity p X ≤ perpetualHeatEnvelope p X := by
  by_cases hX : X ∈ Ioc 0 (mu p)
  · have h : Real.exp (-X) ≤ Real.exp (rho p * X) := by
      apply Real.exp_le_exp.mpr
      have hX' : 0 < X := hX.1
      simpa using mul_le_mul_of_nonneg_right (rho_mem_Ioo p).1.le hX'.le
    simp only [initialHeatDensity, indicator_of_mem hX]
    linarith
  · simp [initialHeatDensity, hX]

end AmericanPut
