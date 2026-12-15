import AmericanPut.Stochastic.ContinuousPremium
import AmericanPut.Stochastic.StoppingPremiumGeometry

/-! # Differential transcendence in the Black–Scholes stopping model -/

namespace AmericanPut.Stochastic

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

section

variable (p : Dividends.Parameters) (μ : Measure Ω) [IsProbabilityMeasure μ]
  (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W μ)
  (hm : ∀ t, StronglyMeasurable (W t)) (hpaths : ∀ ω, Continuous (W · ω))

include hW hpaths

private theorem natural_premium_and_boundary :
    let F := Filtration.natural W hm
    Measurable W.uncurry ∧
    (∀ stock > 0, ∀ t > 0, Dividends.premiumPut p (brownianExerciseBoundary p μ F W) stock t =
      optimalStoppingPut p μ F W stock t.toNNReal) ∧
    Dividends.IsExerciseBoundary p (brownianExerciseBoundary p μ F W) := by
  let F := Filtration.natural W hm
  have hWm : Measurable W.uncurry :=
    measurable_uncurry_of_continuous_of_measurable hpaths (fun t ↦ (hm t).measurable)
  have hrep (stock : ℝ) (hs : 0 < stock) (t : ℝ) (ht : 0 < t) :
      Dividends.premiumPut p (brownianExerciseBoundary p μ F W) stock t =
        optimalStoppingPut p μ F W stock t.toNNReal := by
    have he := premiumPut_eq_optimalStoppingPut_natural p μ W hW hm hWm hs
      (Real.toNNReal_pos.mpr ht)
    simpa only [Real.coe_toNNReal t ht.le] using he
  have hM := martingale_brownianExponential_natural hW.toIsPreBrownianReal hm
    (-Dividends.perpetualExponent p * p.volatility)
  exact ⟨hWm, hrep, brownianExerciseBoundary_isExerciseBoundary_of_premium_representation
    p μ F W hWm hW (Filtration.stronglyAdapted_natural hm) hpaths hM hrep⟩

/-- The Black–Scholes American put value at a fixed spot is differentially
transcendental on every nonempty open set of continuation maturities.
The dividend yield may be any nonnegative constant. -/
theorem optimalStoppingPut_differentiallyTranscendental
    {stock : ℝ} {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty)
    (hsub : I ⊆ Dividends.continuationMaturities
      (brownianExerciseBoundary p μ (Filtration.natural W hm) W) stock) :
    DifferentiallyTranscendentalOn
      (fun t ↦ optimalStoppingPut p μ (Filtration.natural W hm) W stock t.toNNReal) I := by
  obtain ⟨hWm, hrep, hb⟩ := natural_premium_and_boundary p μ W hW hm hpaths
  exact optimalStoppingPut_differentiallyTranscendental_of_premium_representation
    p μ (Filtration.natural W hm) W hWm hW hb hrep hI hne hsub

/-- The Black–Scholes American put exercise boundary is differentially
transcendental on every nonempty open set of positive maturities.
The dividend yield may be any nonnegative constant. -/
theorem brownianExerciseBoundary_differentiallyTranscendental
    {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) (hpos : I ⊆ Ioi 0) :
    DifferentiallyTranscendentalOn (brownianExerciseBoundary p μ (Filtration.natural W hm) W) I := by
  obtain ⟨hWm, hrep, hb⟩ := natural_premium_and_boundary p μ W hW hm hpaths
  exact brownianExerciseBoundary_differentiallyTranscendental_of_premium_representation
    p μ (Filtration.natural W hm) W hWm hW hb hrep hI hne hpos

end

end AmericanPut.Stochastic
