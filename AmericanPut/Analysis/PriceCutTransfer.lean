import AmericanPut.Analysis.PriceGreenContinuation
import AmericanPut.Analysis.PriceNormalization
import AmericanPut.Analysis.WatsonExpansion

/-!
# Transfer of a put-price relation through finite-cut inversion

Watson's lemma converts the transformed price's derivative estimates to
formal asymptotics. A differential equation on a continuation interval
therefore supplies a regular formal equation for the first price sector.
-/

namespace AmericanPut

set_option maxHeartbeats 1500000

open Filter PowerSeries Set
open scoped PowerSeries Topology

/-- The first price cut is the initial boundary jump weighted by the
spatial sine multiplier and the amplitude of the heat source. -/
noncomputable def priceCutDensity (p : Parameters) (b : ℝ → ℝ) (X x : ℝ) : ℂ :=
  (priceStripScale p : ℂ) * priceJumpMultiplier (mu p - X) (x : ℂ) *
    initialJumpPullback p (extendedBoundaryGap p b) (Real.sqrt x)

/-- Finite-cut Laplace inversion of every fixed-stock price derivative on a
sufficiently late time tail. -/
def HasPriceCutInversion (p : Parameters) (b : ℝ → ℝ) (X : ℝ) : Prop :=
  ∀ L ∈ Ioo (0 : ℝ) 1, ∀ m : ℕ, ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ t : ℝ in atTop,
    ‖Complex.ofReal (iteratedDeriv m (fun u ↦ heatPremiumDifference p b u X) t) -
      finiteCutIntegral (priceCutDensity p b X) m L t‖ ≤ C * Real.exp (-δ * t)

namespace Formal

/-- A price inversion estimate on a sufficiently late time tail gives the
same formal derivative sector as an estimate starting at a fixed time. -/
theorem HasHalfPowerExpansion.derivative_series_of_eventual_finiteCut_error
    {D f : ℝ → ℂ} {a : ℂ⟦X⟧} {r L δ C : ℝ}
    (h : HasHalfPowerExpansion D a r) (hL : L ∈ Ioo 0 r) (hD : ContinuousOn D (Icc 0 L))
    (m : ℕ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (herr : ∀ᶠ t : ℝ in atTop, ‖f t - finiteCutIntegral D m L t‖ ≤ C * Real.exp (-δ * t)) :
    HasAsymptoticSeries (fun h ↦ f ((h ^ 2)⁻¹)) ((rawSectorDeriv 0)^[m] (formalLaplace a)) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp herr
  let g (t : ℝ) := if T ≤ t then f t else finiteCutIntegral D m L t
  have he : ∀ t ≥ 2, ‖g t - finiteCutLaplace (AmericanPut.shiftJet m 0 D) L t‖ ≤ C * Real.exp (-δ * t) := by
    intro t _
    rw [← finiteCutIntegral_eq_shiftJet_laplace]
    by_cases ht : T ≤ t
    · simpa only [g, ite_eq_left ht] using hT t ht
    · simp only [g, ite_eq_right ht, sub_self, norm_zero]
      exact mul_nonneg hC (Real.exp_nonneg _)
  have hseries := h.derivative_series_of_finiteCut_exp_error hL hD m hδ he
  intro N
  refine (hseries N).congr' ?_ EventuallyEq.rfl
  filter_upwards [Analysis.tendsto_inverse_square_time.eventually (eventually_ge_atTop T)] with u hu
  simp only [g, ite_eq_left hu]

end Formal

open Formal in
/-- Finite-cut inversion and a local cut expansion give the zeroth-sector
equation forced by any differential equation on a continuation interval. -/
theorem regular_zerothSector_relation_of_price_cut
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hA : AnalyticOnNhd ℝ b (Ioi 0)) {X : ℝ} (hX : X < mu p)
    {W : ℝ → ℂ} {B : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (hW : HasHalfPowerExpansion W B r)
    (hWc : ContinuousOn W (Icc 0 1))
    (hCut : ∀ L ∈ Ioo (0 : ℝ) 1, ∀ m : ℕ, ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ t : ℝ in atTop,
      ‖Complex.ofReal (iteratedDeriv m (fun u ↦ heatPremiumDifference p b u X) t) -
        finiteCutIntegral W m L t‖ ≤ C * Real.exp (-δ * t))
    {I : Set ℝ} (hI : IsOpen I) (hI₀ : I.Nonempty)
    (hIpos : I ⊆ continuationMaturities b (heatStock p X))
    {n : ℕ} {P : MvPolynomial (Fin (n + 2)) ℂ} (hP : P ≠ 0)
    (hEq : EqOn (evalDifferentialPolynomial P (premiumPut p b (heatStock p X))) 0 I) :
    ∃ m : ℕ, ∃ Q : MvPolynomial (Fin m) (Polynomial ℂ), Q ≠ 0 ∧
      (∀ e, Polynomial.X ^ 4 ∣ Q.coeff e) ∧
      Q.eval₂ Polynomial.coeToPowerSeries.ringHom
        (fun i ↦ (rawSectorDeriv 0)^[i.val] (formalLaplace B)) = 0 := by
  have hstock : perpetualBoundary p < heatStock p X := by
    rw [← Analysis.heatStock_mu p]
    exact Analysis.heatStock_strictAnti p hX
  have hRel : ∀ᶠ t : ℝ in atTop, evalDifferentialPolynomial P (premiumPut p b (heatStock p X)) t = 0 :=
    premiumPut_relation_eventually_atTop hb (stock := heatStock p X) hstock
      (Analysis.analyticOnNhd_premiumPut_continuation hb hA _) hI hI₀ hIpos P hEq
  let L := min r 1 / 2
  have hr' : 0 < min r 1 := lt_min hr zero_lt_one
  have hL₀ : 0 < L := half_pos hr'
  have hLlt : L < min r 1 := by dsimp [L]; linarith
  have hLr : L ∈ Ioo 0 r := ⟨hL₀, hLlt.trans_le (min_le_left _ _)⟩
  have hL₁ : L ∈ Ioo (0 : ℝ) 1 := ⟨hL₀, hLlt.trans_le (min_le_right _ _)⟩
  have hseries (m : ℕ) : HasAsymptoticSeries
      (fun h : ℝ ↦ Complex.ofReal (iteratedDeriv m (fun t ↦ heatPremiumDifference p b t X) (h ^ 2)⁻¹))
      ((rawSectorDeriv 0)^[m] (formalLaplace B)) := by
    obtain ⟨δ, hδ, C, hC, herr⟩ := hCut L hL₁ m
    exact hW.derivative_series_of_eventual_finiteCut_error
      (f := fun t : ℝ ↦ Complex.ofReal (iteratedDeriv m (fun u ↦ heatPremiumDifference p b u X) t))
      hLr (hWc.mono (Icc_subset_Icc_right hL₁.2.le)) m hδ hC herr
  exact Analysis.regular_zerothSector_relation_of_price hb hA hX hP hRel (formalLaplace B) hseries

open Formal in
/-- The formal price obstruction rules out every differential equation
on an open subset of the continuation maturities. -/
theorem premiumPut_transcendental_of_price_cut
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hA : AnalyticOnNhd ℝ b (Ioi 0)) {X : ℝ} (hX : X < mu p)
    {W : ℝ → ℂ} {B : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (hW : HasHalfPowerExpansion W B r) (hWc : ContinuousOn W (Icc 0 1))
    (hCut : ∀ L ∈ Ioo (0 : ℝ) 1, ∀ m : ℕ, ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ t : ℝ in atTop,
      ‖Complex.ofReal (iteratedDeriv m (fun u ↦ heatPremiumDifference p b u X) t) -
        finiteCutIntegral W m L t‖ ≤ C * Real.exp (-δ * t))
    (hNo : ∀ (m : ℕ) (Q : MvPolynomial (Fin m) (Polynomial ℂ)), Q ≠ 0 →
      (∀ e, Polynomial.X ^ 4 ∣ Q.coeff e) →
      Q.eval₂ Polynomial.coeToPowerSeries.ringHom
        (fun i ↦ (rawSectorDeriv 0)^[i.val] (formalLaplace B)) ≠ 0)
    {I : Set ℝ} (hI : IsOpen I) (hI₀ : I.Nonempty)
    (hIpos : I ⊆ continuationMaturities b (heatStock p X)) :
    DifferentiallyTranscendentalOn (premiumPut p b (heatStock p X)) I := by
  intro n P hP hEq
  obtain ⟨m, Q, hQ, hQdiv, hRel⟩ :=
    regular_zerothSector_relation_of_price_cut hb hA hX hr hW hWc hCut hI hI₀ hIpos hP hEq
  exact hNo m Q hQ hQdiv hRel

end AmericanPut
