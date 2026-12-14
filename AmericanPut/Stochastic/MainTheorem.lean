import AmericanPut.Stochastic.Bridge
import AmericanPut.Stochastic.PremiumRepresentation

/-! # Differential transcendence for the optimal stopping model

The American put value and exercise threshold come from optimal stopping
in the usual Brownian filtration with zero dividends. The stopping model
gives the boundary properties and early-exercise premium formula used in
the differential transcendence theorems.
-/

namespace AmericanPut.Stochastic

open Analysis Set
open MathFin.BlackScholes.AmericanPut.Boundary

/-- The stopping value satisfies the early-exercise premium formula. -/
theorem hasEarlyExercisePremium (p : Parameters) : HasEarlyExercisePremium p :=
  hasEarlyExercisePremium_of_gaussianPremium p fun _ _ htime ↦
    canonicalPrice_eq_gaussianPremiumPut (normalizedRate_pos p.rate_pos p.volatility_pos) htime

theorem optimalStoppingPut_eq_premiumPut (p : Parameters) {stock time : ℝ}
    (hstock : 0 < stock) (htime : 0 < time) :
    optimalStoppingPut p stock time = premiumPut p (optimalStoppingBoundary p) stock time :=
  hasEarlyExercisePremium p stock hstock time htime

theorem optimalStoppingBoundary_isExerciseBoundary (p : Parameters) :
    IsExerciseBoundary p (optimalStoppingBoundary p) :=
  optimalStoppingBoundary_isExerciseBoundary_of_premium p (hasEarlyExercisePremium p)

/-- The fixed-stock optimal stopping price is differentially transcendental on
every nonempty open set of continuation maturities. -/
theorem optimalStoppingPut_differentiallyTranscendental (p : Parameters) (stock : ℝ)
    (I : Set ℝ) (hI : IsOpen I) (hInonempty : I.Nonempty)
    (hIcont : I ⊆ continuationMaturities (optimalStoppingBoundary p) stock) :
    DifferentiallyTranscendentalOn (optimalStoppingPut p stock) I := by
  obtain ⟨time, htime⟩ := hInonempty
  have hstock := (perpetualBoundary_le_optimalStoppingBoundary p time).trans_lt (hIcont htime).2
  exact optimalStoppingPut_differentiallyTranscendental_of_premium p (hasEarlyExercisePremium p)
    stock hstock I hI ⟨time, htime⟩ hIcont

/-- The optimal stopping exercise boundary is differentially transcendental on
every nonempty open set of positive maturities. -/
theorem optimalStoppingBoundary_differentiallyTranscendental (p : Parameters) (I : Set ℝ)
    (hI : IsOpen I) (hInonempty : I.Nonempty) (hIpos : I ⊆ Ioi 0) :
    DifferentiallyTranscendentalOn (optimalStoppingBoundary p) I :=
  optimalStoppingBoundary_differentiallyTranscendental_of_premium p (hasEarlyExercisePremium p)
    I hI hInonempty hIpos

end AmericanPut.Stochastic
