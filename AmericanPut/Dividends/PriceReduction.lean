import AmericanPut.Analysis.PriceCutTransfer
import AmericanPut.Analysis.PriceFormalObstruction
import AmericanPut.Dividends.BoundaryCut
import AmericanPut.Dividends.Premium
import AmericanPut.Dividends.PriceGreen

/-! # Fixed-spot obstruction from the dividend price cut

The price argument uses only analyticity on continuation, the initial
boundary jump, and inversion of the sine-weighted cut for the rescaled
price derivatives. The dividend-adjusted heat equation enters through
these analytic inputs.
-/

namespace AmericanPut.Dividends

open Analysis Filter Formal MeasureTheory PowerSeries Set
open scoped ContDiff PowerSeries Topology

/-- The sine-weighted first jump rules out a polynomial relation on any
nonempty open subset of a connected continuation domain with a time tail. -/
theorem differentiallyTranscendentalOn_of_price_cut
    {f : ℝ → ℝ} {J I : Set ℝ}
    (hJ : IsPreconnected J) (htail : ∀ᶠ t : ℝ in atTop, t ∈ J)
    (hA : AnalyticOnNhd ℝ f J)
    {a : ℝ} (ha : 0 < a) (c scale : ℝ)
    (d : ℝ) (hd : d ≠ 0) {radius : ℝ} (hradius : 0 < radius) (Y : PriceTracePair radius)
    (hJump : ∀ x ∈ Ioo (0 : ℝ) (min radius 1), Y.lower (x + 1) - Y.upper (x + 1) =
      Complex.I * (Real.sqrt (x + 1) : ℂ) * rayConvolution Y.upper Y.upper x)
    {A base : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (hY : HasHalfPowerExpansion Y.upper A r)
    (hbase : formalLaplace A = X ^ 3 * base) (hlead : coeff 0 base ≠ 0)
    (hcut : ∀ L ∈ Ioo (0 : ℝ) 1, ∀ j : ℕ, ∃ δ > 0, ∃ C ≥ 0,
      ∀ᶠ t : ℝ in atTop,
        ‖Complex.ofReal
            (iteratedDeriv j (fun s ↦ Real.exp s * (c - scale * f (a * s))) t) -
          finiteCutIntegral (fun x ↦ priceJumpMultiplier d (x : ℂ) * Y.upper x) j L t‖ ≤
          C * Real.exp (-δ * t))
    (hI : IsOpen I) (hne : I.Nonempty) (hsub : I ⊆ J) :
    DifferentiallyTranscendentalOn f I := by
  intro n P hP hEq
  obtain ⟨t, ht⟩ := hne
  have hPanalytic : AnalyticOnNhd ℝ (evalDifferentialPolynomial P f) J :=
    fun u hu ↦ analyticAt_evalDifferentialPolynomial (hA u hu) P
  have hall := hPanalytic.eqOn_of_preconnected_of_eventuallyEq (fun _ _ ↦ analyticAt_const)
    hJ (hsub ht) (Filter.mem_of_superset (hI.mem_nhds ht) hEq)
  obtain ⟨m, Q, hQ, hrel⟩ := exp_affine_scaled_polynomial_relation
    (a := a) (c := c) (d := scale) ha (htail.mono hA) hP (htail.mono hall)
  let W (x : ℝ) := priceJumpMultiplier d (x : ℂ) * Y.upper x
  let B := evenKernel (priceMultiplierTaylor d 0) * A
  have hkernel : HasHalfPowerExpansion (fun x : ℝ ↦ priceJumpMultiplier d (x : ℂ))
      (X ^ 2 * evenKernel (priceMultiplierTaylor d 0)) r := by
    simpa only [Nat.cast_zero, zero_add, one_mul] using priceMultiplierTaylor_const_mul_expansion d 1 0 r
  have hW : HasHalfPowerExpansion W B r := hkernel.pointwise_mul hY
  have hWc : Continuous W :=
    ((continuousOn_univ.mp (analyticOnNhd_priceJumpMultiplier d).continuousOn).comp
      Complex.continuous_ofReal).mul Y.upper_continuous
  let L := min r 1 / 2
  have hL₀ : 0 < L := half_pos (lt_min hr zero_lt_one)
  have hLlt : L < min r 1 := half_lt_self (lt_min hr zero_lt_one)
  have hLr : L ∈ Ioo 0 r := ⟨hL₀, hLlt.trans_le (min_le_left _ _)⟩
  have hL₁ : L ∈ Ioo (0 : ℝ) 1 := ⟨hL₀, hLlt.trans_le (min_le_right _ _)⟩
  let g (u : ℝ) := Real.exp u * (c - scale * f (a * u))
  have hseries (j : ℕ) : HasAsymptoticSeries
      (fun h : ℝ ↦ Complex.ofReal (iteratedDeriv j g (h ^ 2)⁻¹))
      ((rawSectorDeriv 0)^[j] (formalLaplace B)) := by
    obtain ⟨δ, hδ, C, hC, herr⟩ := hcut L hL₁ j
    exact hW.derivative_series_of_eventual_finiteCut_error
      (f := fun u ↦ Complex.ofReal (iteratedDeriv j g u))
      hLr hWc.continuousOn j hδ hC herr
  obtain ⟨R, hR, _, hform⟩ := regular_zerothSector_relation_of_jet_asymptotics hQ hrel hseries
  apply price_no_polynomial_baseEquation_of_first_jump hradius d hd 1 one_ne_zero Y hJump hr hY hbase hlead
  exact ⟨R, hR, by simpa only [one_mul] using hform⟩

/-- Specialization to a price in dividend-adjusted heat coordinates. The hypotheses
are the analyticity of the continuation price, the boundary jump and the
finite-cut inversion of the normalized price gap. -/
theorem price_differentiallyTranscendental_of_cut
    (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (V : ℝ → ℝ → ℝ) {stock : ℝ} (hs : perpetualBoundary p < stock)
    (hA : AnalyticOnNhd ℝ (V stock) (continuationMaturities b stock))
    {radius : ℝ} (hradius : 0 < radius) (Y : PriceTracePair radius)
    (hJump : ∀ x ∈ Ioo (0 : ℝ) (min radius 1), Y.lower (x + 1) - Y.upper (x + 1) =
      Complex.I * (Real.sqrt (x + 1) : ℂ) * rayConvolution Y.upper Y.upper x)
    {A base : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (hY : HasHalfPowerExpansion Y.upper A r)
    (hbase : formalLaplace A = X ^ 3 * base) (hlead : coeff 0 base ≠ 0)
    (hcut : ∀ L ∈ Ioo (0 : ℝ) 1, ∀ j : ℕ, ∃ δ > 0, ∃ C ≥ 0,
      ∀ᶠ t : ℝ in atTop,
        ‖Complex.ofReal (iteratedDeriv j (heatPriceGap p V stock) t) -
          finiteCutIntegral (fun x ↦ priceJumpMultiplier (heatSpot p stock) (x : ℂ) *
            Y.upper x) j L t‖ ≤ C * Real.exp (-δ * t))
    {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty)
    (hsub : I ⊆ continuationMaturities b stock) :
    DifferentiallyTranscendentalOn (V stock) I :=
  differentiallyTranscendentalOn_of_price_cut
    (convex_continuationMaturities hb stock).isPreconnected
    (eventually_mem_continuationMaturities hb hs) hA
    (inv_pos.mpr (heatTimeScale_pos p)) (heatPriceFactor p stock * perpetualPut p stock)
    (heatPriceFactor p stock) (heatSpot p stock) (heatSpot_pos p hs).ne'
    hradius Y hJump hr hY hbase hlead hcut hI hne hsub

private theorem continuous_normalizedBoundaryGap (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : Continuous (normalizedBoundaryGap p b) := by
  have hc : Continuous (fun t : ℝ ↦ normalizedBoundaryGap p b (max 0 t)) :=
    (normalizedBoundaryGap_continuousOn p hb).comp_continuous
      (continuous_const.max continuous_id) (fun t ↦ le_max_left 0 t)
  have he : (fun t : ℝ ↦ normalizedBoundaryGap p b (max 0 t)) = normalizedBoundaryGap p b := by
    funext t
    rcases le_or_gt 0 t with ht | ht
    · rw [max_eq_right ht]
    · rw [max_eq_left ht.le]
      simp [normalizedBoundaryGap, not_lt_of_ge ht.le]
  rwa [he] at hc

private theorem eventually_analyticAt_heatPriceGap (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {V : ℝ → ℝ → ℝ} {stock : ℝ} (hs : perpetualBoundary p < stock)
    (hA : AnalyticOnNhd ℝ (V stock) (continuationMaturities b stock)) :
    ∀ᶠ t : ℝ in atTop, AnalyticAt ℝ (heatPriceGap p V stock) t := by
  let a := (heatTimeScale p)⁻¹
  have hscale : Tendsto (fun t : ℝ ↦ a * t) atTop atTop :=
    tendsto_id.const_mul_atTop (inv_pos.mpr (heatTimeScale_pos p))
  filter_upwards [hscale.eventually (eventually_mem_continuationMaturities hb hs)] with t ht
  have hτ : AnalyticAt ℝ (fun u : ℝ ↦ a * u) t := by fun_prop
  exact analyticAt_rexp.fun_mul
    (analyticAt_const.fun_sub (analyticAt_const.fun_mul ((hA _ ht).comp hτ)))

private theorem exponential_bound_on_positive_of_eventually {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Ici 0)) {N : ℝ} (hN : 0 ≤ N)
    (hTail : ∀ᶠ t : ℝ in atTop, ‖f t‖ ≤ N * Real.exp t) :
    ∃ C ≥ (0 : ℝ), ∀ t > 0, ‖f t‖ ≤ C * Real.exp t := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp hTail
  let T₀ := max 0 T
  have hc : ContinuousOn f (Icc (0 : ℝ) T₀) := hfc.mono Icc_subset_Ici_self
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let C := max N B
  have hC : 0 ≤ C := hN.trans (le_max_left N B)
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  rcases le_or_gt t T₀ with h | h
  · exact ((hB t ⟨ht.le, h⟩).trans (le_max_right N B)).trans
      (le_mul_of_one_le_right hC (Real.one_le_exp_iff.mpr ht.le))
  · exact (hT t ((le_max_right 0 T).trans h.le)).trans
      (mul_le_mul_of_nonneg_right (le_max_left N B) (Real.exp_nonneg _))

private theorem integrable_dampedPositive_of_exp_bound {f : ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hbound : ∀ t > 0, ‖f t‖ ≤ C * Real.exp t) :
    Integrable (dampedPositive (fun t ↦ (f t : ℂ)) 2) := by
  rw [dampedPositive, integrable_indicator_iff measurableSet_Ioi]
  have hi := (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul C
  apply hi.mono'
  · exact (((by fun_prop : Measurable (fun t : ℝ ↦ Complex.exp (-↑(2 : ℝ) * (t : ℂ)))).mul
      (Complex.continuous_ofReal.measurable.comp hf))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.norm_real]
    calc
      _ ≤ Real.exp (-(2 : ℝ) * t) * (C * Real.exp t) :=
        mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_nonneg _)
      _ = C * Real.exp (-1 * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

/-- The all-yield fixed-price obstruction in terms of the heat resolvent and
the boundary bank data. The sine-weighted cut and its derivative estimates
follow from the Green transform. -/
theorem price_differentiallyTranscendental_of_resolvent
    (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (V : ℝ → ℝ → ℝ) {stock : ℝ} (hs : perpetualBoundary p < stock)
    (hA : AnalyticOnNhd ℝ (V stock) (continuationMaturities b stock))
    {radius : ℝ} (hradius : 0 < radius) (Y : PriceTracePair radius)
    {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, normalizedBoundaryGap p b t ≤ M * Real.exp (-t))
    (hreal : ∀ s : ℝ, 1 < s →
      priceGreenContinuation p (normalizedBoundaryGap p b) (heatSpot p stock) (s : ℂ) =
        oneSidedLaplace (fun t ↦ (heatPriceGap p V stock t : ℂ)) (s : ℂ))
    (htrace : EqOn Y.upper (fun x ↦
      dividendJumpPullback (normalizedBoundaryGap p b) (initialHeatTransform p)
        (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)
        (Real.sqrt x)) (Ico 0 1))
    (hjump : ∀ x ∈ Ioo (0 : ℝ) (min radius 1), Y.lower (x + 1) - Y.upper (x + 1) =
      Complex.I * (Real.sqrt (x + 1) : ℂ) * rayConvolution Y.upper Y.upper x)
    (hslope : deriv (dividendJumpPullback (normalizedBoundaryGap p b) (initialHeatTransform p)
      (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)) 0 ≠ 0)
    (hf : Measurable (heatPriceGap p V stock))
    (hfc : ContinuousOn (heatPriceGap p V stock) (Ici 0))
    (hDeriv : ∀ j : ℕ, ∃ N ≥ (0 : ℝ), ∀ᶠ t : ℝ in atTop,
      ‖iteratedDeriv j (heatPriceGap p V stock) t‖ ≤ N * Real.exp t)
    {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) (hsub : I ⊆ continuationMaturities b stock) :
    DifferentiallyTranscendentalOn (V stock) I := by
  let u := normalizedBoundaryGap p b
  let d := heatSpot p stock
  let f := heatPriceGap p V stock
  have hu := continuous_normalizedBoundaryGap p hb
  have hd := (heatSpot_pos p hs).le
  have hpos := normalizedBoundaryGap_nonneg p hb
  have huU (t : ℝ) (ht : 0 < t) : u t ∈ Icc (0 : ℝ) (u 0) :=
    ⟨hpos t, normalizedBoundaryGap_antitone p hb ht.le⟩
  have habs (t : ℝ) (ht : 0 < t) : |u t| ≤ M * Real.exp (-t) := by
    rw [abs_of_nonneg (hpos t)]
    exact hdecay t ht
  obtain ⟨A, base, r, hr, hseries, hbase, hlead⟩ := dividendJump_normalizedBase
    (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)
    (analyticOnNhd_initialHeatTransform p) hu.continuousOn hM habs hslope
  have hY : HasHalfPowerExpansion Y.upper A (min r 1) :=
    (hseries.mono_radius (min_le_left _ _)).congr
      (htrace.symm.mono (Ico_subset_Ico le_rfl (min_le_right _ _)))
  refine price_differentiallyTranscendental_of_cut p hb V hs hA hradius Y hjump
    (lt_min hr zero_lt_one) hY hbase hlead ?_ hI hne hsub
  intro L hL j
  let D : ℝ → ℂ := fun x ↦ priceJumpMultiplier d (x : ℂ) * Y.upper x
  have hJump (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
      priceGreenBank p u d false (-(x : ℂ)) - priceGreenBank p u d true (-(x : ℂ)) =
        (2 * Real.pi * Complex.I) * D x := by
    dsimp only [D]
    rw [htrace hx]
    exact priceGreenBank_jump p hu hd hM huU hdecay hx
  obtain ⟨N, hN, hTail⟩ := hDeriv 0
  have hTail' : ∀ᶠ t : ℝ in atTop, ‖f t‖ ≤ N * Real.exp t := by
    simpa only [iteratedDeriv_zero] using hTail
  obtain ⟨C₀, hC₀, hbound⟩ := exponential_bound_on_positive_of_eventually hfc hN hTail'
  have hLaplace := priceGreenContinuation_eqOn_laplace p hu hd hM huU hdecay hf hC₀ hbound hreal
  have hLaplace' (y : ℝ) : priceGreenContinuation p u d (2 + y * Complex.I) =
      oneSidedLaplace (fun t ↦ (f t : ℂ)) (2 + y * Complex.I) := by
    apply hLaplace
    change (1 : ℝ) < (2 + y * Complex.I : ℂ).re
    simp [Complex.mul_re]
  obtain ⟨C, hC, herr⟩ := finiteCut_inversion_of_priceGreen p hu hd hM huU hdecay
    hLaplace' hJump hf hfc (integrable_dampedPositive_of_exp_bound hf hbound)
    (eventually_analyticAt_heatPriceGap p hb hs hA) hDeriv L hL j
  exact ⟨L / 2, half_pos hL.1, C, hC, herr⟩

/-- Fixed-spot differential transcendence from the Dirichlet heat evolution
of the price gap, the boundary transform identity, and analytic regularity. -/
theorem price_differentiallyTranscendental_of_mild_heat
    (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (V : ℝ → ℝ → ℝ) {stock : ℝ} (hs : perpetualBoundary p < stock)
    (hA : AnalyticOnNhd ℝ (V stock) (continuationMaturities b stock))
    (hmass : IntegrableOn (fun t ↦ Real.exp t * normalizedBoundaryGap p b t) (Ioi 0))
    (hEq : ∀ z : ℝ, 1 < z →
      gapSquareRootBranch (normalizedBoundaryGap p b) (initialHeatTransform p)
        (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p) z =
      gapTransform (normalizedBoundaryGap p b) 1 ((z : ℂ) ^ 2))
    (hreg : ∀ t > 0, ContDiffAt ℝ ∞ (scaledGap (normalizedBoundaryGap p b)) t)
    (hBoundaryDeriv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ t ≥ 1,
      ‖iteratedDeriv n (scaledGap (normalizedBoundaryGap p b)) t‖ ≤ N * Real.exp t)
    (hslope : deriv (dividendJumpPullback (normalizedBoundaryGap p b) (initialHeatTransform p)
      (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)) 0 ≠ 0)
    (hMild : EqOn (heatPriceGap p V stock)
      (dirichletPriceGap p (normalizedBoundaryGap p b) (heatSpot p stock)) (Ioi 0))
    (hf : Measurable (heatPriceGap p V stock))
    (hfc : ContinuousOn (heatPriceGap p V stock) (Ici 0))
    (hDeriv : ∀ j : ℕ, ∃ N ≥ (0 : ℝ), ∀ᶠ t : ℝ in atTop,
      ‖iteratedDeriv j (heatPriceGap p V stock) t‖ ≤ N * Real.exp t)
    {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) (hsub : I ⊆ continuationMaturities b stock) :
    DifferentiallyTranscendentalOn (V stock) I := by
  let radius : ℝ := 1 / 2
  have hradius : 0 < radius := by norm_num [radius]
  have hradius' : radius < 1 := by norm_num [radius]
  obtain ⟨M, hM, hdecay⟩ := exists_normalizedBoundaryGap_exponential_bound p hb hmass
  obtain ⟨Y, htrace, hjump⟩ :=
    exists_boundaryTracePair_of_heat_transform p hb hM hradius hradius' hdecay hEq hreg hBoundaryDeriv
  have huU (t : ℝ) (ht : 0 < t) : normalizedBoundaryGap p b t ∈
      Icc (0 : ℝ) (normalizedBoundaryGap p b 0) :=
    ⟨normalizedBoundaryGap_nonneg p hb t, normalizedBoundaryGap_antitone p hb ht.le⟩
  refine price_differentiallyTranscendental_of_resolvent p hb V hs hA hradius Y hM
    hdecay ?_ htrace hjump hslope hf hfc hDeriv hI hne hsub
  intro s hs'
  exact priceGreenContinuation_eq_laplace_of_mild_heat p (continuous_normalizedBoundaryGap p hb)
    ((heatSpot_pos p hs).le) hs' huU (fun _ _ hy ↦ heatSourceWeight_nonneg_on_strip p hb hy) hMild

/-- The fixed-spot theorem for the dividend-adjusted premium price under the
normalized heat identities and regularity hypotheses. -/
theorem premiumPut_differentiallyTranscendental_of_mild_heat
    (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    {stock : ℝ} (hs : perpetualBoundary p < stock)
    (hA : AnalyticOnNhd ℝ (premiumPut p b stock) (continuationMaturities b stock))
    (hmass : IntegrableOn (fun t ↦ Real.exp t * normalizedBoundaryGap p b t) (Ioi 0))
    (hEq : ∀ z : ℝ, 1 < z →
      gapSquareRootBranch (normalizedBoundaryGap p b) (initialHeatTransform p)
        (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p) z =
      gapTransform (normalizedBoundaryGap p b) 1 ((z : ℂ) ^ 2))
    (hreg : ∀ t > 0, ContDiffAt ℝ ∞ (scaledGap (normalizedBoundaryGap p b)) t)
    (hBoundaryDeriv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ t ≥ 1,
      ‖iteratedDeriv n (scaledGap (normalizedBoundaryGap p b)) t‖ ≤ N * Real.exp t)
    (hslope : deriv (dividendJumpPullback (normalizedBoundaryGap p b) (initialHeatTransform p)
      (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)) 0 ≠ 0)
    (hMild : EqOn (heatPriceGap p (premiumPut p b) stock)
      (dirichletPriceGap p (normalizedBoundaryGap p b) (heatSpot p stock)) (Ioi 0))
    (hfc : ContinuousOn (heatPriceGap p (premiumPut p b) stock) (Ici 0))
    (hDeriv : ∀ j : ℕ, ∃ N ≥ (0 : ℝ), ∀ᶠ t : ℝ in atTop,
      ‖iteratedDeriv j (heatPriceGap p (premiumPut p b) stock) t‖ ≤ N * Real.exp t)
    {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) (hsub : I ⊆ continuationMaturities b stock) :
    DifferentiallyTranscendentalOn (premiumPut p b stock) I := by
  let f := heatPriceGap p (premiumPut p b) stock
  let g (t : ℝ) := Real.exp t * (heatPriceFactor p stock * perpetualPut p stock -
    heatPriceFactor p stock * max (p.strike - stock) 0)
  have hg : Continuous g := Real.continuous_exp.mul continuous_const
  have hf : Measurable f := by
    convert hfc.measurable_piecewise hg.continuousOn measurableSet_Ici using 1
    ext t
    rcases le_or_gt 0 t with ht | ht
    · exact (piecewise_eq_of_mem (Ici 0) f g ht).symm
    · rw [piecewise_eq_of_notMem (Ici (0 : ℝ)) f g (not_le.mpr ht)]
      have ht' : ¬0 < (heatTimeScale p)⁻¹ * t :=
        not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (heatTimeScale_pos p)).le ht.le)
      simp [f, g, heatPriceGap, premiumPut, ht']
  exact price_differentiallyTranscendental_of_mild_heat p hb (premiumPut p b) hs hA hmass
    hEq hreg hBoundaryDeriv hslope hMild hf hfc hDeriv hI hne hsub

end AmericanPut.Dividends
