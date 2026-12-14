import AmericanPut.Analysis.PremiumBoundaryHalfHolder
import AmericanPut.Analysis.PremiumBoundaryLipschitz
import AmericanPut.Analysis.PremiumPayoffComparison
import AmericanPut.Analysis.PremiumVelocityDiffusion

/-!
# Positive-time Lipschitz regularity of the premium boundary
-/

namespace AmericanPut

open Filter Set
open scoped Topology

/-- The exercise-premium characterization forces a uniform Lipschitz
bound on every positive-time tail. -/
theorem extendedLogBoundary_tail_lipschitz_of_isExerciseBoundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) :
    ∀ ε > 0, ∃ C ≥ (0 : ℝ), ∀ s ≥ ε, ∀ t ≥ s,
      extendedLogBoundary p b t - extendedLogBoundary p b s ≤ C * (t - s) := by
  intro ε hε
  obtain ⟨H, hH, hHolder⟩ := extendedLogBoundary_sub_le_sqrt_of_payoff_domination hb
    (fun _ ht x ↦ heatPayoff_le_heatPremiumPutWithExpiry hb ht x) hε
  exact extendedLogBoundary_sub_le_of_halfHolder hb hε hH hHolder

theorem logStockBoundary_eq_extendedLogBoundary_div_time (p : Parameters) (b : ℝ → ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    logStockBoundary p b s =
      -(1 + rho p) * extendedLogBoundary p b (s / normalizedToDiffusionTime p) := by
  have hτ := normalizedToDiffusionTime_pos p
  have htime : normalizedToDiffusionTime p * (s / normalizedToDiffusionTime p) = s := by
    field_simp [hτ.ne']
  rw [extendedLogBoundary_eq_logStockBoundary (div_nonneg hs hτ.le),
    htime]
  field_simp [(one_add_rho_pos p).ne']

/-- The tail Lipschitz bound in diffusion-time log-stock coordinates. -/
theorem logStockBoundary_tail_lipschitz_of_isExerciseBoundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) :
    ∀ ε > 0, ∃ C ≥ (0 : ℝ), ∀ s ≥ ε, ∀ t ≥ s,
      logStockBoundary p b s - logStockBoundary p b t ≤ C * (t - s) := by
  intro ε hε
  have hτ := normalizedToDiffusionTime_pos p
  have hα := one_add_rho_pos p
  obtain ⟨C, hC, hLip⟩ := extendedLogBoundary_tail_lipschitz_of_isExerciseBoundary hb
    (ε / normalizedToDiffusionTime p) (div_pos hε hτ)
  refine ⟨(1 + rho p) * C / normalizedToDiffusionTime p, by positivity, fun s hs t ht ↦ ?_⟩
  rw [logStockBoundary_eq_extendedLogBoundary_div_time p b (hε.le.trans hs),
    logStockBoundary_eq_extendedLogBoundary_div_time p b ((hε.le.trans hs).trans ht)]
  calc
    _ = (1 + rho p) * (extendedLogBoundary p b (t / normalizedToDiffusionTime p) -
        extendedLogBoundary p b (s / normalizedToDiffusionTime p)) := by ring
    _ ≤ (1 + rho p) * (C * (t / normalizedToDiffusionTime p - s / normalizedToDiffusionTime p)) :=
      mul_le_mul_of_nonneg_left (hLip _ (div_le_div_of_nonneg_right hs hτ.le) _
        (div_le_div_of_nonneg_right ht hτ.le)) hα.le
    _ = _ := by ring

end AmericanPut
