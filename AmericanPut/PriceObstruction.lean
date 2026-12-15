import AmericanPut.Analysis.GapBankData
import AmericanPut.Analysis.InitialExpansion
import AmericanPut.Analysis.LogStockGapTransfer
import AmericanPut.Analysis.OddGapIdentity
import AmericanPut.Analysis.PremiumGapInputs
import AmericanPut.Analysis.PriceCutTransfer
import AmericanPut.Analysis.PriceFormalObstruction
import AmericanPut.Analysis.PriceInversion

/-!
# Analytic reduction for the fixed-stock put price

Boundary bank data and finite-cut inversion estimates for the transformed
price supply the hypotheses of the formal price obstruction.
-/

namespace AmericanPut

open Analysis Complex Filter MeasureTheory PowerSeries Set
open scoped ContDiff PowerSeries

set_option maxHeartbeats 1000000

open Formal in
/-- The normalized boundary data and price inversion estimates imply differential
transcendence of the fixed-stock put price. -/
theorem premiumPut_transcendental_of_gap_inputs_and_price_cut
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hA : AnalyticOnNhd ℝ b (Ioi 0))
    (hint : IntegrableOn (rescaledGap p b) (Ioi 0))
    (hEq : SatisfiesGapEquation p (extendedBoundaryGap p b))
    (hreg : ∀ t > 0, ContDiffAt ℝ ∞ (scaledGap (extendedBoundaryGap p b)) t)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ t ≥ 1,
      ‖iteratedDeriv n (scaledGap (extendedBoundaryGap p b)) t‖ ≤ N * Real.exp t)
    {X : ℝ} (hX : X < mu p) (hCut : HasPriceCutInversion p b X)
    {I : Set ℝ} (hI : IsOpen I) (hI₀ : I.Nonempty)
    (hIpos : I ⊆ continuationMaturities b (heatStock p X)) :
    DifferentiallyTranscendentalOn (premiumPut p b (heatStock p X)) I := by
  let u := extendedBoundaryGap p b
  obtain ⟨M, hM, hdecAbs⟩ := exists_exponential_bound_of_integrable_extendedBoundaryGap hb hint
  have hdecay (t : ℝ) (ht : 0 < t) : 0 ≤ u t ∧ u t ≤ M * Real.exp (-t) :=
    ⟨(extendedBoundaryGap_mem_Icc hb t).1, (le_abs_self _).trans (hdecAbs t ht)⟩
  have hu : Continuous u := continuous_extendedBoundaryGap hb
  obtain ⟨Yplus, Yminus, D, hyc, hy₀, hyq, hyq', hInit, hagree, hy'₀, hD₀, hplus, hminus, _⟩ :=
    exists_bank_data_of_gap_equation p hu.measurable hu.continuousOn hM hdecay hEq hreg hderiv
  let Y := priceTracePair_of_bank_identities (rho p) Yplus Yminus D hyc hy₀ hyq hyq'
    hagree hy'₀ hD₀ hplus hminus
  have hJump (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      Y.lower (x + 1) - Y.upper (x + 1) =
        Complex.I * (Real.sqrt (x + 1) : ℂ) * rayConvolution Y.upper Y.upper x :=
    first_boundary_jump_from_bank_identities (rho p) hagree hy'₀ hD₀ hplus hminus hx
  have hlead := extendedBoundaryGap_initialJump_deriv_ne_zero hb hint hEq
  obtain ⟨A, base₀, r₀, hr₀, hA₀, hbase₀, hnorm⟩ :=
    initialJump_normalizedBase p hu.continuousOn hM hdecAbs hlead
  let c := gammaWeight 3 * deriv (initialJumpPullback p u) 0
  let base := C c * base₀
  have hc : c ≠ 0 := mul_ne_zero (gammaWeight_ne_zero (by decide)) hlead
  have hbase : formalLaplace A = PowerSeries.X ^ 3 * base := by
    rw [hnorm]
    dsimp only [base, c]
    ring
  have hbase_ne : coeff 0 base ≠ 0 := by
    simpa only [base, coeff_C_mul, hbase₀, mul_one] using hc
  let r := min r₀ 1
  have hr : 0 < r := lt_min hr₀ zero_lt_one
  have hY : HasHalfPowerExpansion Y.upper A r :=
    (hA₀.mono_radius (min_le_left _ _)).congr (hInit.mono (Ico_subset_Ico_right (min_le_right _ _)))
  let d := mu p - X
  let κ : ℂ := priceStripScale p
  have hκ : κ ≠ 0 := Complex.ofReal_ne_zero.mpr (priceStripScale_pos p).ne'
  let W (x : ℝ) := κ * priceJumpMultiplier d (x : ℂ) * Y.upper x
  let B := evenKernel (fun k ↦ κ * priceMultiplierTaylor d 0 k) * A
  have hkernel : HasHalfPowerExpansion (fun x : ℝ ↦ κ * priceJumpMultiplier d (x : ℂ))
      (PowerSeries.X ^ 2 * evenKernel (fun k ↦ κ * priceMultiplierTaylor d 0 k)) r := by
    simpa only [Nat.cast_zero, zero_add] using priceMultiplierTaylor_const_mul_expansion d κ 0 r
  have hW : HasHalfPowerExpansion W B r := hkernel.pointwise_mul hY
  have hWc : Continuous W :=
    (continuous_const.mul ((continuousOn_univ.mp
      (analyticOnNhd_priceJumpMultiplier d).continuousOn).comp Complex.continuous_ofReal)).mul
      Y.upper_continuous
  have hCut' (L : ℝ) (hL : L ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
      ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ t : ℝ in atTop,
        ‖Complex.ofReal (iteratedDeriv m (fun u ↦ heatPremiumDifference p b u X) t) -
          finiteCutIntegral W m L t‖ ≤ C * Real.exp (-δ * t) := by
    obtain ⟨δ, hδ, C, hC, herr⟩ := hCut L hL m
    refine ⟨δ, hδ, C, hC, herr.mono fun t ht ↦ ?_⟩
    have he : finiteCutIntegral W m L t = finiteCutIntegral (priceCutDensity p b X) m L t := by
      unfold finiteCutIntegral
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hL.1.le] at hx
      have hxy : initialJumpPullback p u (Real.sqrt x) = Y.upper x :=
        hInit (show x ∈ Ico (0 : ℝ) 1 from ⟨hx.1, hx.2.trans_lt hL.2⟩)
      have hpoint : W x = priceCutDensity p b X x := by
        change κ * priceJumpMultiplier d (x : ℂ) * Y.upper x =
          κ * priceJumpMultiplier d (x : ℂ) * initialJumpPullback p u (Real.sqrt x)
        rw [hxy]
      rw [hpoint]
    rwa [he]
  refine premiumPut_transcendental_of_price_cut hb hA hX hr hW hWc.continuousOn hCut'
    (fun m Q hQ _ hrel ↦ ?_) hI hI₀ hIpos
  exact price_no_polynomial_baseEquation_of_first_jump (m := m) zero_lt_one d (sub_ne_zero.mpr hX.ne')
    κ hκ Y (by simpa only [min_self] using hJump) hr hY hbase hbase_ne ⟨Q, hQ, hrel⟩

private theorem premiumPut_transcendental_of_logStockBoundary_extensions_with_inversion
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hExt : HasUniformLogStockBoundaryExtensions p b)
    {stock : ℝ} (hstock : perpetualBoundary p < stock)
    (hCut : AnalyticOnNhd ℝ b (Ioi 0) → IntegrableOn (rescaledGap p b) (Ioi 0) →
      SatisfiesGapEquation p (extendedBoundaryGap p b) → ∀ X < mu p, HasPriceCutInversion p b X)
    {I : Set ℝ} (hI : IsOpen I) (hI₀ : I.Nonempty) (hIpos : I ⊆ continuationMaturities b stock) :
    DifferentiallyTranscendentalOn (premiumPut p b stock) I := by
  obtain ⟨X, hX, rfl⟩ := exists_heatStock_eq_of_perpetual_lt hstock
  obtain ⟨hint, hEq⟩ := normalizedGapInputs_of_isExerciseBoundary hb
  obtain ⟨hA, hreg, hderiv⟩ := boundary_regular_of_logStockBoundary_extensions hb hExt
  exact premiumPut_transcendental_of_gap_inputs_and_price_cut hb hA hint hEq hreg hderiv
    hX (hCut hA hint hEq X hX) hI hI₀ hIpos

/-- Controlled boundary extensions and price inversion estimates imply
differential transcendence of the fixed-stock price. -/
theorem premiumPut_transcendental_of_logStockBoundary_extensions_and_price_cut
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hExt : HasUniformLogStockBoundaryExtensions p b)
    {stock : ℝ} (hstock : perpetualBoundary p < stock)
    (hCut : ∀ X < mu p, HasPriceCutInversion p b X)
    {I : Set ℝ} (hI : IsOpen I) (hI₀ : I.Nonempty) (hIpos : I ⊆ continuationMaturities b stock) :
    DifferentiallyTranscendentalOn (premiumPut p b stock) I :=
  premiumPut_transcendental_of_logStockBoundary_extensions_with_inversion hb hExt hstock
    (fun _ _ _ ↦ hCut) hI hI₀ hIpos

/-- Controlled boundary extensions supply the regularity for both the
boundary and the price transform. -/
theorem premiumPut_transcendental_of_logStockBoundary_extensions
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hExt : HasUniformLogStockBoundaryExtensions p b)
    {stock : ℝ} (hstock : perpetualBoundary p < stock)
    {I : Set ℝ} (hI : IsOpen I) (hI₀ : I.Nonempty) (hIpos : I ⊆ continuationMaturities b stock) :
    DifferentiallyTranscendentalOn (premiumPut p b stock) I := by
  refine premiumPut_transcendental_of_logStockBoundary_extensions_with_inversion hb hExt hstock
    (fun hA hmass hEq X hX ↦ ?_) hI hI₀ hIpos
  obtain ⟨M, hM, hdecay⟩ := exists_exponential_bound_of_integrable_extendedBoundaryGap hb hmass
  exact hasPriceCutInversion_of_gap_equation hb hA hX hM
    (fun t ht ↦ (le_abs_self _).trans (hdecay t ht)) hEq

end AmericanPut
