import AmericanPut.Analysis.PriceCutTransfer
import AmericanPut.Dividends.BoundaryCoordinates
import AmericanPut.Dividends.BoundaryReduction
import AmericanPut.Dividends.InitialHeat
import AmericanPut.Dividends.SlitContinuation

/-! # Exercise-boundary obstruction from the dividend cut -/

namespace AmericanPut.Dividends

open Analysis Filter Formal MeasureTheory PowerSeries Set
open scoped ContDiff Interval PowerSeries Topology

/-- The quadratic first jump rules out an ODE for the exercise boundary once
its positive-time analyticity and cut inversion have been established. -/
theorem boundary_differentiallyTranscendental_of_cut
    (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hA : AnalyticOnNhd ℝ b (Ioi 0))
    {radius : ℝ} (hradius : 0 < radius) (Y : PriceTracePair radius)
    (hJump : ∀ x ∈ Ioo (0 : ℝ) (min radius 1), Y.lower (x + 1) - Y.upper (x + 1) =
      Complex.I * (Real.sqrt (x + 1) : ℂ) * rayConvolution Y.upper Y.upper x)
    {A base : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (hY : HasHalfPowerExpansion Y.upper A r)
    (hbase : formalLaplace A = X ^ 3 * base) (hlead : coeff 0 base ≠ 0)
    (hcut : ∀ L ∈ Ioo (0 : ℝ) 1, ∀ j : ℕ, ∃ δ > 0, ∃ C ≥ 0,
      ∀ᶠ t : ℝ in atTop,
        ‖Complex.ofReal (iteratedDeriv j (heatBoundaryGap p b) t) -
          finiteCutIntegral Y.upper j L t‖ ≤ C * Real.exp (-δ * t))
    {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) (hsub : I ⊆ Ioi 0) :
    DifferentiallyTranscendentalOn b I := by
  intro n P hP hEq
  obtain ⟨t, ht⟩ := hne
  have hPanalytic : AnalyticOnNhd ℝ
      (evalDifferentialPolynomial P b) (Ioi 0) :=
    fun u hu ↦ analyticAt_evalDifferentialPolynomial (hA u hu) P
  have hall := hPanalytic.eqOn_of_preconnected_of_eventuallyEq (fun _ _ ↦ analyticAt_const)
    (convex_Ioi (0 : ℝ)).isPreconnected (hsub ht) (Filter.mem_of_superset (hI.mem_nhds ht) hEq)
  have hlen : 1 + (heatLengthScale p - 1) = heatLengthScale p := by ring
  obtain ⟨m, Q, hQ, hrel⟩ := exp_log_scaled_polynomial_relation
    b (inv_pos.mpr (heatTimeScale_pos p)) (perpetualBoundary_pos p)
    (ρ := heatLengthScale p - 1) (hlen.symm ▸ heatLengthScale_pos p) 0 hA
    (fun u hu ↦ (hb.interior u hu).1) hP hall
  have hrel' : ∀ᶠ u : ℝ in atTop, Q.eval₂ (Polynomial.evalRingHom (u : ℂ))
      (fun i ↦ Complex.ofReal (iteratedDeriv i.val (heatBoundaryGap p b) u)) = 0 := by
    have hgap : heatBoundaryGap p b = fun u ↦ Real.exp u * (0 +
        Real.log (b ((heatTimeScale p)⁻¹ * u) / perpetualBoundary p) /
          (1 + (heatLengthScale p - 1))) := by
      funext u
      rw [zero_add, hlen, heatBoundaryGap, heatSpot]
    rw [hgap]
    exact hrel
  let L := min r 1 / 2
  have hL₀ : 0 < L := half_pos (lt_min hr zero_lt_one)
  have hLlt : L < min r 1 := half_lt_self (lt_min hr zero_lt_one)
  have hLr : L ∈ Ioo 0 r := ⟨hL₀, hLlt.trans_le (min_le_left _ _)⟩
  have hL₁ : L ∈ Ioo (0 : ℝ) 1 := ⟨hL₀, hLlt.trans_le (min_le_right _ _)⟩
  have hseries (j : ℕ) : HasAsymptoticSeries
      (fun h : ℝ ↦ Complex.ofReal (iteratedDeriv j (heatBoundaryGap p b) (h ^ 2)⁻¹))
      ((rawSectorDeriv 0)^[j] (formalLaplace A)) := by
    obtain ⟨δ, hδ, C, hC, herr⟩ := hcut L hL₁ j
    exact hY.derivative_series_of_eventual_finiteCut_error
      (f := fun u ↦ Complex.ofReal (iteratedDeriv j (heatBoundaryGap p b) u))
      hLr Y.upper_continuous.continuousOn j hδ hC herr
  obtain ⟨R, hR, _, hform⟩ := regular_zerothSector_relation_of_jet_asymptotics hQ hrel' hseries
  exact boundary_no_polynomial_baseEquation_of_first_jump hradius Y hJump hr hY hbase hlead ⟨R, hR, hform⟩

/-- The boundary obstruction with the first-cut inversion and its leading
Laplace sector derived from the dividend transform. The bank pair still has
to be continued past the first singularity and identified with its jump. -/
theorem boundary_differentiallyTranscendental_of_transform
    (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hA : AnalyticOnNhd ℝ b (Ioi 0))
    {radius : ℝ} (hradius : 0 < radius) (Y : PriceTracePair radius)
    {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, normalizedBoundaryGap p b t ≤ M * Real.exp (-t))
    (hEq : ∀ z : ℝ, 1 < z →
      gapSquareRootBranch (normalizedBoundaryGap p b) (initialHeatTransform p)
        (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p) z =
      gapTransform (normalizedBoundaryGap p b) 1 ((z : ℂ) ^ 2))
    (hreg : ∀ t > 0, ContDiffAt ℝ ∞ (scaledGap (normalizedBoundaryGap p b)) t)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ t ≥ 1,
      ‖iteratedDeriv n (scaledGap (normalizedBoundaryGap p b)) t‖ ≤ N * Real.exp t)
    (hslope : deriv (dividendJumpPullback (normalizedBoundaryGap p b) (initialHeatTransform p)
      (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)) 0 ≠ 0)
    (htrace : EqOn Y.upper (fun x ↦
      dividendJumpPullback (normalizedBoundaryGap p b) (initialHeatTransform p)
        (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)
        (Real.sqrt x)) (Ico 0 1))
    (hjump : ∀ x ∈ Ioo (0 : ℝ) (min radius 1), Y.lower (x + 1) - Y.upper (x + 1) =
      Complex.I * (Real.sqrt (x + 1) : ℂ) * rayConvolution Y.upper Y.upper x)
    {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) (hsub : I ⊆ Ioi 0) :
    DifferentiallyTranscendentalOn b I := by
  let u := normalizedBoundaryGap p b
  let density : ℝ → ℂ := fun x ↦ dividendJumpPullback u (initialHeatTransform p)
    (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p) (Real.sqrt x)
  have hu := normalizedBoundaryGap_continuousOn p hb
  have hpos := normalizedBoundaryGap_nonneg p hb
  have habs (t : ℝ) (ht : 0 < t) : |u t| ≤ M * Real.exp (-t) := by
    rw [abs_of_nonneg (hpos t)]
    exact hdecay t ht
  obtain ⟨A, base, r, hr, hseries, hbase, hlead⟩ := dividendJump_normalizedBase
    (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)
    (analyticOnNhd_initialHeatTransform p) hu hM habs hslope
  have htrace' : Ico (0 : ℝ) (min r 1) ⊆ Ico 0 1 :=
    Ico_subset_Ico le_rfl (min_le_right _ _)
  have hY : HasHalfPowerExpansion Y.upper A (min r 1) :=
    (hseries.mono_radius (min_le_left _ _)).congr (htrace.symm.mono htrace')
  refine boundary_differentiallyTranscendental_of_cut p hb hA hradius Y hjump
    (lt_min hr zero_lt_one) hY hbase hlead ?_ hI hne hsub
  intro L hL j
  obtain ⟨C, hC, hcut⟩ := dividendGap_finiteCut
    (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)
    (analyticOnNhd_initialHeatTransform p) (normalizedBoundaryGap_antitone p hb).measurable
    hu hM (initialHeatBound_pos p).le (fun _ hz ↦ norm_initialHeatTransform_le p hz)
    (fun t ht ↦ ⟨hpos t, hdecay t ht⟩) hEq hL hreg hderiv (half_pos hL.1) j
  refine ⟨L - L / 2, by linarith [hL.1], C, hC, ?_⟩
  have hf : EqOn (fun t ↦ (heatBoundaryGap p b t : ℂ)) (scaledGap u) (Ioi 0) := by
    intro t ht
    simp only [heatBoundaryGap_eq_exp_mul_normalizedBoundaryGap p b ht, scaledGap,
      Complex.ofReal_mul, Complex.ofReal_exp, u]
  have hder : (fun t ↦ Complex.ofReal (iteratedDeriv j (heatBoundaryGap p b) t)) =ᶠ[atTop]
      iteratedDeriv j (scaledGap u) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    let a := (heatTimeScale p)⁻¹
    have ht' : 0 < a * t := mul_pos (inv_pos.mpr (heatTimeScale_pos p)) ht
    have hs : AnalyticAt ℝ (fun s : ℝ ↦ a * s) t := by fun_prop
    have hbA : AnalyticAt ℝ b (a * t) := hA (a * t) ht'
    have hv : AnalyticAt ℝ (fun s ↦ b (a * s) / perpetualBoundary p) t :=
      (hbA.comp hs).div_const
    have hlog := hv.log (div_pos (hb.interior _ ht').1 (perpetualBoundary_pos p))
    have he : AnalyticAt ℝ Real.exp t := by fun_prop
    have hh : AnalyticAt ℝ (heatBoundaryGap p b) t := he.mul (hlog.div_const (c := heatLengthScale p))
    rw [← iteratedDeriv_ofReal_at hh j]
    exact (hf.iteratedDeriv_of_isOpen isOpen_Ioi j) ht
  have hInt (t : ℝ) : finiteCutIntegral Y.upper j L t = finiteCutIntegral density j L t := by
    unfold finiteCutIntegral
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hL.1.le] at hx
    simp only [htrace ⟨hx.1, hx.2.trans_lt hL.2⟩, density, u]
  filter_upwards [eventually_ge_atTop (2 : ℝ), hder] with t ht htDer
  rw [htDer, hInt]
  exact hcut t ht

/-- The normalized dividend transform determines the first pair of bank traces. -/
theorem exists_boundaryTracePair_of_heat_transform
    (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    {M radius : ℝ} (hM : 0 ≤ M) (hradius : 0 < radius) (hradius' : radius < 1)
    (hdecay : ∀ t > 0, normalizedBoundaryGap p b t ≤ M * Real.exp (-t))
    (hEq : ∀ z : ℝ, 1 < z →
      gapSquareRootBranch (normalizedBoundaryGap p b) (initialHeatTransform p)
        (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p) z =
      gapTransform (normalizedBoundaryGap p b) 1 ((z : ℂ) ^ 2))
    (hreg : ∀ t > 0, ContDiffAt ℝ ∞ (scaledGap (normalizedBoundaryGap p b)) t)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ t ≥ 1,
      ‖iteratedDeriv n (scaledGap (normalizedBoundaryGap p b)) t‖ ≤ N * Real.exp t) :
    ∃ Y : PriceTracePair radius,
      EqOn Y.upper (fun x ↦ dividendJumpPullback (normalizedBoundaryGap p b) (initialHeatTransform p)
        (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)
        (Real.sqrt x)) (Ico 0 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) (min radius 1), Y.lower (x + 1) - Y.upper (x + 1) =
        Complex.I * (Real.sqrt (x + 1) : ℂ) * rayConvolution Y.upper Y.upper x := by
  have hAD : (cashSourceAmplitude p : ℂ) - (stockSourceAmplitude p : ℂ) = 1 := by
    exact_mod_cast cashSourceAmplitude_sub_stockSourceAmplitude p
  obtain ⟨U, V, hUc, hVc, hUq, hVq, hU₀, hV₀, hagree, hfirst, hjump⟩ :=
    exists_dividend_firstJump_traces (cashSourceAmplitude p) (stockSourceAmplitude p)
      (heatDrift p) (heatLengthScale p) hAD (analyticOnNhd_initialHeatTransform p)
      (normalizedBoundaryGap_antitone p hb).measurable (normalizedBoundaryGap_continuousOn p hb)
      hM (initialHeatBound_pos p).le (fun _ hz ↦ norm_initialHeatTransform_le p hz)
      (fun t ht ↦ ⟨normalizedBoundaryGap_nonneg p hb t, hdecay t ht⟩)
      hEq hradius hradius' hreg hderiv
  let Y : PriceTracePair radius := ⟨U, V, hUc, hVc, hUq, hVq, hU₀, hV₀, hagree⟩
  exact ⟨Y, hfirst.symm, by simpa only [Y, min_eq_left hradius'.le] using hjump⟩

/-- The dividend boundary theorem from the normalized heat transform.
The first cut, the jump past one, and the formal obstruction are derived
inside Lean from the real-ray identity and the analytic tail data. -/
theorem boundary_differentiallyTranscendental_of_heat_transform
    (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hA : AnalyticOnNhd ℝ b (Ioi 0))
    (hmass : IntegrableOn (fun t ↦ Real.exp t * normalizedBoundaryGap p b t) (Ioi 0))
    (hEq : ∀ z : ℝ, 1 < z →
      gapSquareRootBranch (normalizedBoundaryGap p b) (initialHeatTransform p)
        (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p) z =
      gapTransform (normalizedBoundaryGap p b) 1 ((z : ℂ) ^ 2))
    (hreg : ∀ t > 0, ContDiffAt ℝ ∞ (scaledGap (normalizedBoundaryGap p b)) t)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ t ≥ 1,
      ‖iteratedDeriv n (scaledGap (normalizedBoundaryGap p b)) t‖ ≤ N * Real.exp t)
    (hslope : deriv (dividendJumpPullback (normalizedBoundaryGap p b) (initialHeatTransform p)
      (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)) 0 ≠ 0)
    {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) (hsub : I ⊆ Ioi 0) :
    DifferentiallyTranscendentalOn b I := by
  let radius : ℝ := 1 / 2
  have hradius : 0 < radius := by norm_num [radius]
  have hradius' : radius < 1 := by norm_num [radius]
  obtain ⟨M, hM, hdecay⟩ := exists_normalizedBoundaryGap_exponential_bound p hb hmass
  obtain ⟨Y, hfirst, hjump⟩ :=
    exists_boundaryTracePair_of_heat_transform p hb hM hradius hradius' hdecay hEq hreg hderiv
  exact boundary_differentiallyTranscendental_of_transform p hb hA hradius Y hM
    hdecay hEq hreg hderiv hslope hfirst hjump hI hne hsub

end AmericanPut.Dividends
