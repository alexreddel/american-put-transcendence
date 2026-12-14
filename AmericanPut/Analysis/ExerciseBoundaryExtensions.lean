import AmericanPut.Analysis.DirichletHeatRegularity
import AmericanPut.Analysis.ExerciseDirichletEquation
import AmericanPut.Analysis.LogStockDirichletContinuity
import AmericanPut.Analysis.LogStockGapTransfer

/-! # Holomorphic extensions of the exercise boundary -/

namespace AmericanPut.Analysis

open Complex Set

/-- The premium equation gives uniformly controlled holomorphic extensions
of the log-stock boundary on every strictly positive time tail. -/
theorem uniform_logStockBoundary_extensions {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : HasUniformLogStockBoundaryExtensions p b := by
  let w := logStockDirichletFlow hb
  have hw : ContinuousOn w (Ioi 0) := continuousOn_logStockDirichletFlow hb
  have hbound : ∀ ε > 0, ∃ B ≥ 0, ∀ t ≥ ε, ‖w t‖ ≤ B := by
    intro ε hε
    simpa only [show 2 * (ε / 2) = ε by ring] using
      uniform_logStockDirichletFlow_norm hb (half_pos hε)
  have hvalue t (ht : 0 < t) x (hx : 0 ≤ x) :
      (w t).val.1 x = (logStockStefanProfile p b (diffusionDiscountRate p) t x : ℂ) :=
    logStockDirichletFlow_value hb ht ⟨x, hx⟩
  have htrace t (ht : 0 < t) : dirichletBoundaryDerivative (w t) =
      ((-diffusionDiscountRate p * deriv (logStockBoundary p b) t : ℝ) : ℂ) := by
    change dirichletDerivative (w t) ⟨0, self_mem_Ici⟩ = _
    exact logStockDirichletFlow_deriv_at_zero hb ht
  obtain ⟨A, hA, ha⟩ := exists_bound_logStockBoundary hb
  exact uniform_extensions_of_dirichlet_mild (logStockBoundary p b) w _ _ hA
    (fun t ht ↦ ha t ht.le) hw hbound
    (fun _ hs _ ht ↦ logStock_dirichlet_mild_of_profile hb w hw hbound hvalue htrace hs ht)
    (fun _ ht ↦ hasDerivAt_logStockBoundary_dirichletFlow hb ht)

end AmericanPut.Analysis
