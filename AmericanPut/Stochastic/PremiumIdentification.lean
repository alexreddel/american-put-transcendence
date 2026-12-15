import AmericanPut.Stochastic.ExerciseSet
import AmericanPut.Dividends.PremiumTheorems

/-! # Identifying the price inputs of the dividend theorems with stopping data -/

namespace AmericanPut.Stochastic

open Dividends MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The premium representation identifies value matching and maturity
monotonicity through the stopping supremum. -/
theorem premium_contact_and_monotone_of_stopping
    (p : Dividends.Parameters) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ)
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ)
    (hb : ∀ t > 0, 0 < brownianExerciseBoundary p μ F W t)
    (hrep : ∀ stock > 0, ∀ t > 0,
      Dividends.premiumPut p (brownianExerciseBoundary p μ F W) stock t =
        optimalStoppingPut p μ F W stock t.toNNReal) :
    (∀ t > 0, Dividends.premiumPut p (brownianExerciseBoundary p μ F W)
      (brownianExerciseBoundary p μ F W t) t = p.strike - brownianExerciseBoundary p μ F W t) ∧
    (∀ stock > 0, MonotoneOn
      (Dividends.premiumPut p (brownianExerciseBoundary p μ F W) stock) (Ici 0)) := by
  let b := brownianExerciseBoundary p μ F W
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [hrep (b t) (hb t ht) t ht]
    exact (optimalStoppingBoundary_mem_contact p μ F W hWm hW t.toNNReal).2
  · intro stock hs
    have hre (t : ℝ) (ht : 0 ≤ t) :
        Dividends.premiumPut p b stock t = optimalStoppingPut p μ F W stock t.toNNReal := by
      rcases ht.eq_or_lt with he | ht'
      · subst t
        simp only [Real.toNNReal_zero, Dividends.premiumPut_at_expiry,
          optimalStoppingPut_at_expiry p μ F W hW]
      · exact hrep stock hs t ht'
    intro s hs₀ t ht₀ hst
    change Dividends.premiumPut p b stock s ≤ Dividends.premiumPut p b stock t
    rw [hre s hs₀, hre t ht₀]
    exact optimalStoppingPut_mono p μ F W hs.le ((Real.toNNReal_le_toNNReal_iff ht₀).mpr hst)

/-- The stopping boundary is differentially transcendental given its
classical boundary conditions and the early-exercise premium representation. -/
theorem brownianExerciseBoundary_differentiallyTranscendental_of_premium_representation
    (p : Dividends.Parameters) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ)
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ)
    (hb : Dividends.IsExerciseBoundary p (brownianExerciseBoundary p μ F W))
    (hrep : ∀ stock > 0, ∀ t > 0,
      Dividends.premiumPut p (brownianExerciseBoundary p μ F W) stock t =
        optimalStoppingPut p μ F W stock t.toNNReal)
    {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) (hpos : I ⊆ Ioi 0) :
    DifferentiallyTranscendentalOn (brownianExerciseBoundary p μ F W) I := by
  obtain ⟨hcontact, hmono⟩ := premium_contact_and_monotone_of_stopping p μ F W hWm hW
    (fun t ht ↦ (hb.interior t ht).1) hrep
  exact boundary_differentiallyTranscendental_of_monotone_premium p hb hcontact hmono hI hne hpos

/-- The fixed-spot stopping value is differentially transcendental in
continuation given the classical boundary conditions and premium representation. -/
theorem optimalStoppingPut_differentiallyTranscendental_of_premium_representation
    (p : Dividends.Parameters) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ)
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ)
    (hb : Dividends.IsExerciseBoundary p (brownianExerciseBoundary p μ F W))
    (hrep : ∀ stock > 0, ∀ t > 0,
      Dividends.premiumPut p (brownianExerciseBoundary p μ F W) stock t =
        optimalStoppingPut p μ F W stock t.toNNReal)
    {stock : ℝ} {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty)
    (hsub : I ⊆ continuationMaturities (brownianExerciseBoundary p μ F W) stock) :
    DifferentiallyTranscendentalOn (fun t ↦ optimalStoppingPut p μ F W stock t.toNNReal) I := by
  obtain ⟨hcontact, hmono⟩ := premium_contact_and_monotone_of_stopping p μ F W hWm hW
    (fun t ht ↦ (hb.interior t ht).1) hrep
  have hPremium := premiumPut_differentiallyTranscendental_of_monotone_premium
    p hb hcontact hmono hI hne hsub
  intro n P hP hEq
  apply hPremium n P hP
  intro t ht
  have ht₀ := (hsub ht).1
  have hstock := (hb.interior t ht₀).1.trans (hsub ht).2
  have he : (Dividends.premiumPut p (brownianExerciseBoundary p μ F W) stock) =ᶠ[𝓝 t]
      fun r ↦ optimalStoppingPut p μ F W stock r.toNNReal := by
    filter_upwards [Ioi_mem_nhds ht₀] with r hr
    exact hrep stock hstock r hr
  refine (congrArg (fun a : Fin (n + 2) → ℂ ↦ P.eval a) ?_).trans (hEq ht)
  funext i
  refine Fin.cases rfl (fun j ↦ ?_) i
  exact congrArg Complex.ofReal (he.iteratedDeriv_eq j.val)

end AmericanPut.Stochastic
