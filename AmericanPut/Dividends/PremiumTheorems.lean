import AmericanPut.Dividends.MainTheorem
import AmericanPut.Dividends.PremiumHalfHolder
import AmericanPut.Dividends.StefanDirichletContinuity
import AmericanPut.Dividends.StefanWallExtensions

/-! # Differential transcendence from the dividend premium equation -/

namespace AmericanPut.Dividends

open Set
open scoped NNReal

/-- A maturity-monotone premium with value matching has a Lipschitz
exercise boundary on each positive maturity tail. -/
theorem normalizedBoundaryGap_lipschitz_of_monotone_premium (p : Parameters)
    {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hcontact : ∀ t > 0, premiumPut p b (b t) t = p.strike - b t)
    (hmono : ∀ stock > 0, MonotoneOn (premiumPut p b stock) (Ici 0)) :
    ∀ ε > 0, ∃ C : ℝ≥0, LipschitzOnWith C (normalizedBoundaryGap p b) (Ici ε) := by
  intro ε hε
  obtain ⟨H, hH, hhalf⟩ := normalizedBoundaryGap_halfHolder_of_monotone_premium
    p hb hcontact hmono hε
  have hexercise (stock : ℝ) (hs : 0 < stock) (t : ℝ) (ht : 0 < t) (h : stock ≤ b t) :
      premiumPut p b stock t = p.strike - stock :=
    premiumPut_eq_payoff_of_le_boundary p hb hcontact hs ht h
  obtain ⟨C, hC, hLip⟩ := normalizedBoundaryGap_lipschitz_of_halfHolder
    p hb hexercise hε hH hhalf
  exact ⟨⟨C, hC⟩, normalizedBoundaryGap_lipschitzOnWith_of_sub_le p hb hC hLip⟩

/-- Value matching and the boundary extension property provide the common
data used by both differential-transcendence theorems. -/
theorem BoundaryHeatData.of_value_matching (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hcontact : ∀ t > 0, premiumPut p b (b t) t = p.strike - b t)
    (hExt : HasUniformGapExtensions (normalizedBoundaryGap p b)) :
    BoundaryHeatData p b :=
  BoundaryHeatData.of_price_conditions hb hExt
    (fun _ hs _ ht h ↦ premiumPut_eq_payoff_of_le_boundary p hb hcontact hs ht h)
    (fun _ hs _ ht ↦ premiumPut_le_perpetual_of_contact p hb hcontact hs ht.le)

/-- The premium representation, value matching, and maturity monotonicity
supply all heat and boundary analyticity data for both main theorems. -/
theorem BoundaryHeatData.of_monotone_premium (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hcontact : ∀ t > 0, premiumPut p b (b t) t = p.strike - b t)
    (hmono : ∀ stock > 0, MonotoneOn (premiumPut p b stock) (Ici 0)) :
    BoundaryHeatData p b := by
  have hexercise (stock : ℝ) (hs : 0 < stock) (t : ℝ) (ht : 0 < t) (h : stock ≤ b t) :
      premiumPut p b stock t = p.strike - stock :=
    premiumPut_eq_payoff_of_le_boundary p hb hcontact hs ht h
  have hLip := normalizedBoundaryGap_lipschitz_of_monotone_premium p hb hcontact hmono
  obtain ⟨hDiff, hderiv⟩ := normalizedBoundaryGap_contDiff_of_lipschitz p hb hexercise hLip
  let w := dividendStefanDirichletFlow p hb hexercise hLip hderiv hDiff
  have hw := continuousOn_dividendStefanDirichletFlow p hb hexercise hLip hderiv hDiff
  have hbounded (ε : ℝ) (hε : 0 < ε) : ∃ B ≥ 0, ∀ t ≥ ε, ‖w t‖ ≤ B := by
    obtain ⟨B, hB, htail⟩ := uniform_dividendStefanDirichletFlow_norm
      p hb hexercise hLip hderiv hDiff (half_pos hε)
    exact ⟨B, hB, fun t ht ↦ htail t ((show 2 * (ε / 2) = ε by ring).symm ▸ ht)⟩
  have hvalue (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : 0 ≤ x) :
      (w t).val.1 x = (dividendStefanProfile p b t x : ℂ) :=
    dividendStefanDirichletFlow_value p hb hexercise hLip hderiv hDiff ht ⟨x, hx⟩
  exact BoundaryHeatData.of_value_matching p hb hcontact
    (uniform_extensions_of_dividendStefanProfile p hb hexercise hLip w hw hbounded hvalue)

/-- Differential transcendence of the boundary from the classical premium
equation and maturity monotonicity. -/
theorem boundary_differentiallyTranscendental_of_monotone_premium
    (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hcontact : ∀ t > 0, premiumPut p b (b t) t = p.strike - b t)
    (hmono : ∀ stock > 0, MonotoneOn (premiumPut p b stock) (Ici 0))
    {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) (hpos : I ⊆ Ioi 0) :
    DifferentiallyTranscendentalOn b I :=
  boundary_differentiallyTranscendental p
    (BoundaryHeatData.of_monotone_premium p hb hcontact hmono) hI hne hpos

/-- Differential transcendence of the fixed-spot continuation price from
the classical premium equation and maturity monotonicity. -/
theorem premiumPut_differentiallyTranscendental_of_monotone_premium
    (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hcontact : ∀ t > 0, premiumPut p b (b t) t = p.strike - b t)
    (hmono : ∀ stock > 0, MonotoneOn (premiumPut p b stock) (Ici 0))
    {stock : ℝ} {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty)
    (hsub : I ⊆ continuationMaturities b stock) :
    DifferentiallyTranscendentalOn (premiumPut p b stock) I :=
  premiumPut_differentiallyTranscendental p
    (BoundaryHeatData.of_monotone_premium p hb hcontact hmono) hI hne hsub

end AmericanPut.Dividends
