import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential loss in finite-cut inversion

The smoothing width decays exponentially in time. Its decay rate is
chosen to control the vertical integral before choosing enough moments to
control removal of the smoothing.
-/

namespace AmericanPut

/-- Choose one smoothing rate and Taylor order for a fixed cut, strip
growth exponent, and permitted loss. -/
theorem exists_inversion_smoothing_parameters (L B ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ q : ℕ, δ * B < ε ∧ L + 1 < δ * (q + 1 : ℕ) := by
  let δ := ε / (2 * (max B 0 + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hbound : δ * B < ε := by
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).2
    have hb : B < 2 * (max B 0 + 1) := by
      linarith [le_max_left B (0 : ℝ), le_max_right B (0 : ℝ)]
    exact mul_lt_mul_of_pos_left hb hε
  obtain ⟨q, hq⟩ := exists_nat_gt ((L + 1) / δ)
  refine ⟨δ, hδ, q, hbound, ?_⟩
  have hq' := (div_lt_iff₀ hδ).mp hq
  push_cast
  nlinarith

/-- The smoothing, cut, and vertical contributions all meet the target
exponential rate using the same width. -/
theorem finiteCut_inversion_exponential_estimates {L B ε δ t : ℝ} {q : ℕ}
    (hε : 0 < ε) (hδB : δ * B < ε) (hQ : L + 1 < δ * (q + 1 : ℕ))
    (ht : 0 ≤ t) :
    let h := Real.exp (-δ * t)
    Real.exp t * h ^ (q + 1) ≤ Real.exp (-(L - ε) * t) ∧
    h ^ (q + 1) ≤ Real.exp (-(L - ε) * t) ∧
    Real.exp (-L * t) * Real.exp (δ * B * t) ≤ Real.exp (-(L - ε) * t) := by
  dsimp only
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  constructor
  · apply Real.exp_le_exp.mpr
    calc
      t + (↑(q + 1) : ℝ) * (-δ * t) =
          (1 - δ * (↑(q + 1) : ℝ)) * t := by ring
      _ ≤ -(L - ε) * t := mul_le_mul_of_nonneg_right (by linarith) ht
  constructor
  · apply Real.exp_le_exp.mpr
    calc
      (↑(q + 1) : ℝ) * (-δ * t) = -(δ * (↑(q + 1) : ℝ)) * t := by ring
      _ ≤ -(L - ε) * t := mul_le_mul_of_nonneg_right (by linarith) ht
  · apply Real.exp_le_exp.mpr
    calc
      -L * t + δ * B * t = (-L + δ * B) * t := by ring
      _ ≤ -(L - ε) * t := mul_le_mul_of_nonneg_right (by linarith) ht

/-- Combine the three error estimates at the width chosen for a fixed cut. -/
theorem norm_finiteCut_error_le {L B ε δ t C₁ C₂ C₃ : ℝ} {q : ℕ}
    {actual smoothed cut smoothedCut vertical : ℂ}
    (hε : 0 < ε) (hδB : δ * B < ε) (hQ : L + 1 < δ * (q + 1 : ℕ))
    (ht : 0 ≤ t) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hInv : smoothed = smoothedCut + vertical)
    (h₁ : ‖actual - smoothed‖ ≤ C₁ * (Real.exp t * (Real.exp (-δ * t)) ^ (q + 1)))
    (h₂ : ‖smoothedCut - cut‖ ≤ C₂ * (Real.exp (-δ * t)) ^ (q + 1))
    (h₃ : ‖vertical‖ ≤ C₃ * (Real.exp (-L * t) * Real.exp (δ * B * t))) :
    ‖actual - cut‖ ≤ (C₁ + C₂ + C₃) * Real.exp (-(L - ε) * t) := by
  obtain ⟨hE₁, hE₂, hE₃⟩ := finiteCut_inversion_exponential_estimates hε hδB hQ ht
  have he : actual - cut = (actual - smoothed) + (smoothedCut - cut) + vertical := by
    rw [hInv]
    ring
  calc
    _ ≤ ‖actual - smoothed‖ + ‖smoothedCut - cut‖ + ‖vertical‖ := by
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C₁ * Real.exp (-(L - ε) * t) + C₂ * Real.exp (-(L - ε) * t) +
        C₃ * Real.exp (-(L - ε) * t) :=
      add_le_add (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hE₁ hC₁))
        (h₂.trans (mul_le_mul_of_nonneg_left hE₂ hC₂)))
        (h₃.trans (mul_le_mul_of_nonneg_left hE₃ hC₃))
    _ = _ := by ring

end AmericanPut
