import AmericanPut.BoundaryObstruction
import AmericanPut.Analysis.LogStockGapTransfer
import AmericanPut.Analysis.PremiumGapInputs
import AmericanPut.Analysis.PremiumStopping

/-!
# Reduction of Theorem A to positive-time boundary regularity

The premium equation supplies both normalized gap inputs. The remaining
hypothesis is the existence of controlled holomorphic extensions of the
log-stock boundary on every positive diffusion-time tail.
-/

namespace AmericanPut

open Set

/-- Positive-time holomorphic regularity in diffusion time suffices for
differential transcendence of the boundary specified by the premium equation. -/
theorem boundary_transcendental_of_logStockBoundary_extensions
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hExt : HasUniformLogStockBoundaryExtensions p b)
    {I : Set ℝ} (hI : IsOpen I) (hInonempty : I.Nonempty) (hIpos : I ⊆ Ioi 0) :
    DifferentiallyTranscendentalOn b I := by
  obtain ⟨hmass, hEq⟩ := normalizedGapInputs_of_isExerciseBoundary hb
  obtain ⟨hA, hreg, hderiv⟩ := boundary_regular_of_logStockBoundary_extensions hb hExt
  exact boundary_transcendental_of_gap_inputs p b hb hA hmass hEq hreg hderiv
    I hI hInonempty hIpos

end AmericanPut
