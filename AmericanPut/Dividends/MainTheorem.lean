import AmericanPut.Dividends.PriceReduction
import AmericanPut.Dividends.MildHeatBalance
import AmericanPut.Dividends.HeatGap
import AmericanPut.Dividends.HeatHinge
import AmericanPut.Dividends.LeadingSlope
import AmericanPut.Dividends.PriceAnalyticity

/-! # Differential transcendence with dividends

The boundary and fixed-price theorems are expressed in terms of the normalized
heat evolution. The transform, its local banks, and the differential
transcendence argument are derived from these analytic data.
-/

namespace AmericanPut.Dividends

open Analysis Filter MeasureTheory Set
open scoped ContDiff Topology

/-- The common analytic heat data for the boundary and the premium price. -/
structure BoundaryHeatData (p : Parameters) (b : ℝ → ℝ) : Prop where
  boundary : IsExerciseBoundary p b
  zeroLeft : ∀ t ≥ 0, ∀ y ≤ 0, premiumHeatGap p b y t = 0
  nonneg : ∀ t ≥ 0, ∀ y > 0, 0 ≤ premiumHeatGap p b y t
  extensions : HasUniformGapExtensions (normalizedBoundaryGap p b)

/-- Exercise-region value and the perpetual upper bound imply the two
price conditions in the normalized heat data. -/
theorem BoundaryHeatData.of_price_conditions {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hExt : HasUniformGapExtensions (normalizedBoundaryGap p b))
    (hexercise : ∀ stock > 0, ∀ t > 0, stock ≤ b t → premiumPut p b stock t = p.strike - stock)
    (hupper : ∀ stock > 0, ∀ t > 0, premiumPut p b stock t ≤ perpetualPut p stock) :
    BoundaryHeatData p b := by
  have hmild : SatisfiesDividendMildHeat p (normalizedBoundaryGap p b)
      ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) (premiumHeatGap p b) :=
    premiumPut_satisfiesDividendMildHeat p hb
  refine ⟨hb, ?_, ?_, hExt⟩
  · intro T hT y hy
    rcases hT.eq_or_lt with he | hT
    · rw [← he, hmild.1, indicator_of_notMem (not_lt.mpr hy)]
    · let stock := stockAtHeatCoordinate p y
      let t := (heatTimeScale p)⁻¹ * T
      have ht : 0 < t := mul_pos (inv_pos.mpr (heatTimeScale_pos p)) hT
      have hs : stock ≤ perpetualBoundary p := by
        unfold stock stockAtHeatCoordinate
        exact mul_le_of_le_one_right (perpetualBoundary_pos p).le
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (heatLengthScale_pos p).le hy))
      rw [premiumHeatGap, heatPriceGap, perpetualPut, ite_eq_left hs,
        hexercise stock (stockAtHeatCoordinate_pos p y) t ht (hs.trans (hb.lower ht.le)), sub_self, mul_zero]
  · intro T hT y hy
    rcases hT.eq_or_lt with he | hT
    · rw [← he, hmild.1, indicator_of_mem hy]
      exact initialHeatProfile_nonneg p y
    · let stock := stockAtHeatCoordinate p y
      let t := (heatTimeScale p)⁻¹ * T
      have ht : 0 < t := mul_pos (inv_pos.mpr (heatTimeScale_pos p)) hT
      have hfactor : 0 ≤ heatPriceFactor p stock := (div_pos (Real.exp_pos _)
        (div_pos (perpetualExerciseSource_pos p) (heatTimeScale_pos p))).le
      exact mul_nonneg (Real.exp_nonneg T) (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (hupper stock (stockAtHeatCoordinate_pos p y) t ht) hfactor))

private theorem BoundaryHeatData.leading {p : Parameters} {b : ℝ → ℝ}
    (h : BoundaryHeatData p b)
    (hmass : IntegrableOn (fun t ↦ Real.exp t * normalizedBoundaryGap p b t) (Ioi 0)) :
    deriv (dividendJumpPullback (normalizedBoundaryGap p b) (initialHeatTransform p)
      (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)) 0 ≠ 0 := by
  let u := normalizedBoundaryGap p b
  have hpos := normalizedBoundaryGap_nonneg p h.boundary
  have hmono := normalizedBoundaryGap_antitone p h.boundary
  have huU (s : ℝ) (hs : 0 ≤ s) : u s ∈ Icc (0 : ℝ) (u 0) := ⟨hpos s, hmono hs⟩
  have hω (s : ℝ) (_hs : 0 ≤ s) (y : ℝ) (hy : y ∈ Ioc 0 (u s)) :
      0 ≤ heatSourceWeight p y := heatSourceWeight_nonneg_on_strip p h.boundary hy
  have hmild : SatisfiesDividendMildHeat p u
      ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) (premiumHeatGap p b) :=
    premiumPut_satisfiesDividendMildHeat p h.boundary
  have hnonneg (T : ℝ) (hT : 0 ≤ T) (y : ℝ) : 0 ≤ premiumHeatGap p b y T := by
    rcases le_or_gt y 0 with hy | hy
    · rw [h.zeroLeft T hT y hy]
    · exact h.nonneg T hT y hy
  obtain ⟨M, hM, hdecay⟩ := exists_normalizedBoundaryGap_exponential_bound p h.boundary hmass
  apply deriv_dividendJumpPullback_zero_ne_zero_of_terminalMoment p
    (normalizedBoundaryGap_continuousOn p h.boundary) hM (fun t _ ↦ hpos t)
    (fun t ht ↦ by simpa only [abs_of_nonneg (hpos t)] using hdecay t ht)
    (initialHeatProfile_tail_firstMoment_pos p (hpos 0))
  · exact fun T hT ↦
      (firstMoment_ge_initialTail_of_dividend_mild p hmono.measurable huU hω hmild hnonneg hT).2
  · intro T hT
    simpa only [dividendSourceFirstMomentDensity] using
      dividendFirstMomentBalance_of_initial_mild p hmono.measurable huU hω hmild h.zeroLeft hT

private theorem BoundaryHeatData.transform {p : Parameters} {b : ℝ → ℝ}
    (h : BoundaryHeatData p b) :
    IntegrableOn (fun t ↦ Real.exp t * normalizedBoundaryGap p b t) (Ioi 0) ∧
      ∀ z : ℝ, 1 < z →
        gapSquareRootBranch (normalizedBoundaryGap p b) (initialHeatTransform p)
            (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p) z =
          gapTransform (normalizedBoundaryGap p b) 1 ((z : ℂ) ^ 2) := by
  let u := normalizedBoundaryGap p b
  have hu := normalizedBoundaryGap_continuousOn p h.boundary
  have hmono := normalizedBoundaryGap_antitone p h.boundary
  have huU (s : ℝ) (hs : 0 ≤ s) : u s ∈ Icc (0 : ℝ) (u 0) :=
    ⟨normalizedBoundaryGap_nonneg p h.boundary s, hmono hs⟩
  have hω (s : ℝ) (_hs : 0 ≤ s) (y : ℝ) (hy : y ∈ Ioc 0 (u s)) :
      0 ≤ heatSourceWeight p y :=
    heatSourceWeight_nonneg_on_strip p h.boundary hy
  have hmild : SatisfiesDividendMildHeat p u
      ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) (premiumHeatGap p b) :=
    premiumPut_satisfiesDividendMildHeat p h.boundary
  exact ⟨integrableOn_rescaledGap_of_initial_mild p hu hmono.measurable huU hω
      hmild h.zeroLeft h.nonneg,
    fun z hz ↦ dividendGapBranch_eq_gapTransform_of_initial_mild p hu hmono.measurable huU hω
      hmild h.zeroLeft (premiumHeatGap_envelope_of_nonneg p h.boundary h.nonneg) hz⟩

/-- Differential transcendence of the dividend-paying exercise boundary on
any nonempty open set of positive maturities, from its analytic heat data. -/
theorem boundary_differentiallyTranscendental (p : Parameters) {b : ℝ → ℝ}
    (h : BoundaryHeatData p b) {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty)
    (hpos : I ⊆ Ioi 0) : DifferentiallyTranscendentalOn b I := by
  obtain ⟨hmass, hEq⟩ := h.transform
  obtain ⟨hA, hreg, hderiv⟩ := boundary_regular_of_uniformGapExtensions p h.boundary h.extensions
  exact boundary_differentiallyTranscendental_of_heat_transform p h.boundary hA
    hmass hEq hreg hderiv (h.leading hmass) hI hne hpos

/-- Differential transcendence of the dividend-paying premium price at
fixed spot on any nonempty open set in continuation. -/
theorem premiumPut_differentiallyTranscendental (p : Parameters) {b : ℝ → ℝ}
    (h : BoundaryHeatData p b) {stock : ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) (hsub : I ⊆ continuationMaturities b stock) :
    DifferentiallyTranscendentalOn (premiumPut p b stock) I := by
  obtain ⟨hmass, hEq⟩ := h.transform
  obtain ⟨hbA, hreg, hBoundaryDeriv⟩ :=
    boundary_regular_of_uniformGapExtensions p h.boundary h.extensions
  have hA := analyticOnNhd_premiumPut_continuation p h.boundary hbA stock
  have hs : perpetualBoundary p < stock := by
    obtain ⟨t, ht⟩ := hne
    exact (h.boundary.lower (hsub ht).1.le).trans_lt (hsub ht).2
  have hstock : 0 < stock := (perpetualBoundary_pos p).trans hs
  have hDirichlet : EqOn (heatPriceGap p (premiumPut p b) stock)
      (dirichletPriceGap p (normalizedBoundaryGap p b) (heatSpot p stock)) (Ioi 0) := by
    have hmild : SatisfiesDividendMildHeat p (normalizedBoundaryGap p b)
        ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) (premiumHeatGap p b) :=
      premiumPut_satisfiesDividendMildHeat p h.boundary
    have hGap := hmild.eq_dirichletPriceGap (fun _ ht ↦ h.zeroLeft _ ht.le) (heatSpot_pos p hs).le
    intro t ht
    have he := hGap ht
    change heatPriceGap p (premiumPut p b) (stockAtHeatCoordinate p (heatSpot p stock)) t = _ at he
    rwa [stockAtHeatCoordinate_heatSpot p hstock] at he
  exact premiumPut_differentiallyTranscendental_of_mild_heat p h.boundary hs hA
    hmass hEq hreg hBoundaryDeriv (h.leading hmass) hDirichlet
    (continuousOn_premiumHeatGap p h.boundary hstock)
    (premiumHeatGap_tail_derivative_bound p h.boundary hs hA) hI hne hsub

end AmericanPut.Dividends
