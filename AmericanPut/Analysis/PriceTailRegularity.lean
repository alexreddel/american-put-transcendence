import AmericanPut.Analysis.HeatPotentialTimeJets
import AmericanPut.Analysis.OddGapIdentity
import AmericanPut.Analysis.PriceNormalization
import AmericanPut.Analysis.PremiumGapInputs
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Time derivatives of the perpetual-minus-finite price on a tail

Far enough after expiry the strip source lies a fixed positive distance
from the observation stock. Causal Gaussian time derivatives then pass
under the mild heat integrals and satisfy exponential growth bounds.
-/

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology

private theorem iteratedDeriv_initialHeatFlow_bound (p : Parameters) (X : ℝ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ 2,
      ‖iteratedDeriv n (fun s : ℝ ↦ (heatFlow s (initialHeatDensity p) X : ℂ)) t‖ ≤ C ∧
      DifferentiableAt ℝ (iteratedDeriv n (fun s : ℝ ↦ (heatFlow s (initialHeatDensity p) X : ℂ))) t := by
  have hinit : Integrable (initialHeatDensity p) := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      (weightedInitialHeat_integrable (p := p) (z := 0) (by norm_num))
  exact iteratedDeriv_heatFlow_bound hinit X n

private theorem stripSource_zero_outside_space {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s y : ℝ} (hy : y ∉ Icc 0 (mu p)) :
    heatStripSource p b s y = 0 := by
  unfold heatStripSource
  have hnot : y ∉ Ioc (mu p - extendedBoundaryGap p b s) (mu p) := by
    intro h
    exact hy ⟨(sub_nonneg.mpr (extendedBoundaryGap_mem_Icc hb s).2).trans h.1.le, h.2⟩
  exact indicator_of_notMem hnot _

private theorem stripSource_norm_bound {p : Parameters} {b : ℝ → ℝ} {s y : ℝ}
    (hy : y ∈ Icc 0 (mu p)) : ‖heatStripSource p b s y‖ ≤ Real.exp (|rho p| * mu p) * Real.exp s := by
  unfold heatStripSource
  by_cases h : y ∈ Ioc (mu p - extendedBoundaryGap p b s) (mu p)
  · rw [indicator_of_mem h, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add,
      Real.exp_le_exp]
    have hρ : rho p * y ≤ |rho p| * mu p :=
      (mul_le_mul_of_nonneg_right (le_abs_self (rho p)) hy.1).trans
        (mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _))
    linarith
  · rw [indicator_of_notMem h, norm_zero]
    positivity

private theorem eventually_gap_lt_of_exponential_bound {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ s in atTop, extendedBoundaryGap p b s < d := by
  obtain ⟨hMass, _⟩ := normalizedGapInputs_of_isExerciseBoundary hb
  obtain ⟨M, _, hdec⟩ := exists_exponential_bound_of_integrable_extendedBoundaryGap hb hMass
  have ht : Tendsto (fun s : ℝ ↦ M * Real.exp (-s)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul M
  filter_upwards [ht.eventually_lt tendsto_const_nhds hd, eventually_gt_atTop (0 : ℝ)] with s hs hs₀
  exact (le_abs_self _).trans_lt ((hdec s hs₀).trans_lt hs)

private theorem iteratedDeriv_stripHeatFlow_bound {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {X : ℝ} (hX : X < mu p) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t in atTop,
      ‖iteratedDeriv n (fun u : ℝ ↦
        ((∫ s in Ioo (0 : ℝ) u, heatFlow (u - s) (heatStripSource p b s) X) : ℂ)) t‖ ≤
        C * Real.exp t ∧
      DifferentiableAt ℝ (iteratedDeriv n (fun u : ℝ ↦
        ((∫ s in Ioo (0 : ℝ) u, heatFlow (u - s) (heatStripSource p b s) X) : ℂ))) t := by
  let d := (mu p - X) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hX)
  refine iteratedDeriv_sourceHeatFlow_bound (M := Real.exp (|rho p| * mu p)) (mu_pos p).le (Real.exp_nonneg _)
    (measurable_heatStripSource hb) (fun _ _ _ hy ↦ stripSource_zero_outside_space hb hy) ?_ hd ?_ n
  · intro s y
    by_cases hy : y ∈ Icc 0 (mu p)
    · exact stripSource_norm_bound hy
    · rw [stripSource_zero_outside_space hb hy, norm_zero]
      positivity
  · filter_upwards [eventually_gap_lt_of_exponential_bound hb hd] with s hs y hy
    have hmem : y ∈ Ioc (mu p - extendedBoundaryGap p b s) (mu p) := by
      by_contra hnot
      exact hy (indicator_of_notMem hnot _)
    have hsep : d ≤ y - X := by dsimp [d] at *; linarith [hmem.1]
    exact hsep.trans (by rw [← neg_sub]; exact neg_le_abs _)

/-- Each time derivative of the normalized perpetual-minus-finite price at a
fixed stock above the perpetual threshold is bounded by a multiple of `exp t`
on a positive-maturity tail. -/
theorem heatPremiumDifference_tail_derivative_bound {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {X : ℝ} (hX : X < mu p) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t in atTop,
      ‖iteratedDeriv n (fun s : ℝ ↦ (heatPremiumDifference p b s X : ℂ)) t‖ ≤ C * Real.exp t := by
  let f := fun s : ℝ ↦ (heatFlow s (initialHeatDensity p) X : ℂ)
  let g := fun u : ℝ ↦ ((∫ s in Ioo (0 : ℝ) u, heatFlow (u - s) (heatStripSource p b s) X) : ℂ)
  let c : ℂ := ((1 - rho p ^ 2 : ℝ) : ℂ)
  let V := fun s : ℝ ↦ (heatPremiumDifference p b s X : ℂ)
  choose A hA hAb using iteratedDeriv_initialHeatFlow_bound p X
  choose B hB hBb using iteratedDeriv_stripHeatFlow_bound hb hX
  have hf (m : ℕ) : ∀ᶠ t in atTop, DifferentiableAt ℝ (iteratedDeriv m f) t :=
    (eventually_ge_atTop (2 : ℝ)).mono fun t ht ↦ (hAb m t ht).2
  have hg (m : ℕ) : ∀ᶠ t in atTop, DifferentiableAt ℝ (iteratedDeriv m g) t :=
    (hBb m).mono fun _ h ↦ h.2
  have hLinear := eventually_iteratedDeriv_sub_mul c hf hg n
  refine ⟨A n + ‖c‖ * B n, add_nonneg (hA n) (mul_nonneg (norm_nonneg c) (hB n)), ?_⟩
  filter_upwards [hLinear, eventually_ge_atTop (2 : ℝ), hBb n] with t hL ht hGt
  have hN : ∀ᶠ s : ℝ in 𝓝 t, 0 < s := Ioi_mem_nhds (by linarith)
  have hNear : V =ᶠ[𝓝 t] fun s ↦ f s - c * g s := by
    filter_upwards [hN] with s hs
    simpa only [V, f, c, g, ofReal_sub, ofReal_mul, ← integral_complex_ofReal] using
      congrArg Complex.ofReal ((heatPremiumDifference_satisfiesMildHeatBalance hb).2 s hs X)
  change ‖iteratedDeriv n V t‖ ≤ _
  rw [hNear.iteratedDeriv_eq n, hL]
  have hE : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr (by linarith)
  calc
    _ ≤ ‖iteratedDeriv n f t‖ + ‖c‖ * ‖iteratedDeriv n g t‖ := by
      rw [← norm_mul]
      exact norm_sub_le _ _
    _ ≤ A n * Real.exp t + ‖c‖ * (B n * Real.exp t) := by
      exact add_le_add ((hAb n t ht).1.trans (le_mul_of_one_le_right (hA n) hE))
        (mul_le_mul_of_nonneg_left hGt.1 (norm_nonneg c))
    _ = _ := by ring

/-- The normalized difference is continuous at all nonnegative maturities. -/
theorem continuousOn_heatPremiumDifference_time {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (X : ℝ) :
    ContinuousOn (fun t : ℝ ↦ (heatPremiumDifference p b t X : ℂ)) (Ici 0) := by
  have hp : ContinuousOn (fun t ↦ heatPremiumPutWithExpiry p b t X) (Ici 0) :=
    (continuousOn_heatPremiumPutWithExpiry hb).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ h ↦ ⟨h, mem_univ _⟩)
  have hInf : Continuous (fun t ↦ heatPerpetualPut p t X) := by unfold heatPerpetualPut; fun_prop
  exact continuous_ofReal.comp_continuousOn (hInf.continuousOn.sub hp)

set_option maxHeartbeats 600000 in
/-- Once the stock is in continuation the fixed-stock heat price difference
inherits analyticity from the premium price. -/
theorem heatPremiumDifference_tail_analytic {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hA : AnalyticOnNhd ℝ b (Ioi 0)) {X : ℝ} (hX : X < mu p) :
    ∀ᶠ t : ℝ in atTop, AnalyticAt ℝ (fun u ↦ heatPremiumDifference p b u X) t := by
  have hS : perpetualBoundary p < heatStock p X := by
    rw [← heatStock_mu p]
    exact heatStock_strictAnti p hX
  have hPrice := analyticOnNhd_premiumPut_continuation hb hA (heatStock p X)
  have htime : Tendsto (fun t : ℝ ↦ t / timeScale p) atTop atTop := by
    refine tendsto_atTop.mpr fun S ↦ ?_
    exact (eventually_ge_atTop (S * timeScale p)).mono fun _ h ↦ (le_div_iff₀ (timeScale_pos p)).mpr h
  filter_upwards [htime.eventually (eventually_mem_continuationMaturities hb hS),
    eventually_gt_atTop (0 : ℝ)] with t ht ht₀
  have hScale : AnalyticAt ℝ (fun t : ℝ ↦ t / timeScale p) t := by fun_prop
  have hp : AnalyticAt ℝ (fun u ↦ premiumPut p b (heatStock p X) (u / timeScale p)) t :=
    (hPrice _ ht).comp (f := fun u : ℝ ↦ u / timeScale p) (g := premiumPut p b (heatStock p X)) hScale
  have hf : AnalyticAt ℝ (fun u ↦ heatPremiumPut p b u X) t := by
    unfold heatPremiumPut
    exact (analyticAt_rexp.comp (analyticAt_id.add analyticAt_const)).mul (hp.div_const (c := p.strike))
  have hg : AnalyticAt ℝ (fun u ↦ heatPerpetualPut p u X) t :=
    analyticAt_rexp.mul analyticAt_const
  refine (hg.sub hf).congr ?_
  filter_upwards [Ioi_mem_nhds ht₀] with u hu
  exact (heatPremiumDifference_of_pos hu X).symm

theorem heatPremiumDifference_tail_smooth {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hA : AnalyticOnNhd ℝ b (Ioi 0)) {X : ℝ} (hX : X < mu p) :
    ∀ᶠ t : ℝ in atTop, ContDiffAt ℝ ∞ (fun u ↦ (heatPremiumDifference p b u X : ℂ)) t :=
  (heatPremiumDifference_tail_analytic hb hA hX).mono fun _ ht ↦
    ((Complex.ofRealCLM.analyticAt _).comp ht).contDiffAt

end AmericanPut.Analysis
