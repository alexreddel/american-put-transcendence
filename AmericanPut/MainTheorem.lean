import AmericanPut.BoundaryReduction
import AmericanPut.PriceObstruction
import AmericanPut.Analysis.ExerciseBoundaryExtensions

/-!
# Main theorems

The American put exercise boundary and the fixed-stock price in continuation
are differentially transcendental in time to maturity. The hypothesis
`IsExerciseBoundary` characterizes the boundary by the early exercise premium equation.
-/

namespace AmericanPut

open Analysis Set

/-- For every positive strike, rate, and volatility, no nonzero complex
polynomial in time, `b`, and finitely many of its derivatives vanishes
identically on a nonempty open set of positive maturities. -/
theorem theoremA :
    ∀ (p : Parameters) (b : ℝ → ℝ), IsExerciseBoundary p b →
      ∀ I : Set ℝ, IsOpen I → I.Nonempty → I ⊆ Ioi 0 →
        DifferentiallyTranscendentalOn b I := by
  intro p b hb I hI hInonempty hIpos
  exact boundary_transcendental_of_logStockBoundary_extensions hb
    (uniform_logStockBoundary_extensions hb) hI hInonempty hIpos

/-- At any fixed stock price above the perpetual exercise level, the American
put price satisfies no nonzero complex polynomial in maturity and finitely
many of its time derivatives on a nonempty open set of continuation maturities. -/
theorem putPrice_differentiallyTranscendental
    (p : Parameters) (b : ℝ → ℝ) (hb : IsExerciseBoundary p b)
    (stock : ℝ) (hstock : perpetualBoundary p < stock)
    (I : Set ℝ) (hI : IsOpen I) (hInonempty : I.Nonempty)
    (hIcont : I ⊆ continuationMaturities b stock) :
    DifferentiallyTranscendentalOn (premiumPut p b stock) I :=
  premiumPut_transcendental_of_logStockBoundary_extensions hb
    (uniform_logStockBoundary_extensions hb) hstock hI hInonempty hIcont

end AmericanPut
