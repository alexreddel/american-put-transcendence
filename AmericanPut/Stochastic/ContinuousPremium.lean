import AmericanPut.Stochastic.BermudanPremiumIntegral
import AmericanPut.Stochastic.BermudanSourceConvergence
import AmericanPut.Stochastic.BrownianAtomless
import AmericanPut.Stochastic.GaussianDividendPricing
import AmericanPut.Stochastic.PerpetualComparison

/-! # Early-exercise premium representation for Brownian optimal stopping -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology Interval

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Black–Scholes stopping value is the European price plus its
early-exercise premium at the optimal stopping boundary. -/
theorem premiumPut_eq_optimalStoppingPut_natural
    (p : Dividends.Parameters) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W μ)
    (hm : ∀ t, StronglyMeasurable (W t)) (hWm : Measurable W.uncurry)
    {stock : ℝ} (hs : 0 < stock) {T : ℝ≥0} (hT : 0 < T) :
    Dividends.premiumPut p (brownianExerciseBoundary p μ (Filtration.natural W hm) W) stock T =
      optimalStoppingPut p μ (Filtration.natural W hm) W stock T := by
  let F := Filtration.natural W hm
  let b := brownianExerciseBoundary p μ F W
  let N (n : ℕ) := n + 1
  let δ (n : ℕ) := uniformGridStep T (N n)
  have hT' : 0 < (T : ℝ) := hT
  have hδ (n : ℕ) : 0 < δ n := uniformGridStep_pos hT (Nat.succ_ne_zero _)
  have hδev := Eventually.of_forall hδ (f := (atTop : Filter ℕ))
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    (tendsto_uniformGridStep T).comp (tendsto_add_atTop_nat 1)
  have hN (n : ℕ) : gridDate (δ n) (N n) = T := gridDate_uniformGridStep T (Nat.succ_ne_zero _)
  have hNlim : Tendsto (fun n ↦ gridDate (δ n) (N n)) atTop (𝓝 T) :=
    tendsto_const_nhds.congr (fun n ↦ (hN n).symm)
  have hV := tendsto_bermudanPrice_of_grid_horizons p μ W hW hm hWm hs.le hT hδ hδlim hNlim
  have hM := martingale_brownianExponential_natural hW.toIsPreBrownianReal hm
    (-Dividends.perpetualExponent p * p.volatility)
  have hB (t : ℝ≥0) : 0 < optimalStoppingBoundary p μ F W t :=
    (Dividends.perpetualBoundary_pos p).trans_le
      (perpetualBoundary_le_optimalStoppingBoundary p μ F W hWm hW hM t)
  let g (s : ℝ) := Dividends.exercisePremiumDensity p stock (b ((T : ℝ) - s)) s
  have hrow (s : ℝ) (hst : s ∈ Ioo (0 : ℝ) (T : ℝ)) :
      Tendsto (fun n ↦ ∫ ω, bermudanPremiumStep p W stock (δ n) (N n) s ω ∂μ)
        atTop (𝓝 (g s)) := by
    let u (n : ℕ) := gridDate (δ n) (floorGridIndex (δ n) s)
    let k (n : ℕ) := N n - (floorGridIndex (δ n) s + 1)
    let R := T - s.toNNReal
    have hs' : 0 < s.toNNReal := Real.toNNReal_pos.mpr hst.1
    have hscoe := Real.coe_toNNReal s hst.1.le
    have hsT : s.toNNReal < T := NNReal.coe_lt_coe.mp (hscoe.symm ▸ hst.2)
    have hR : 0 < R := tsub_pos_of_lt hsT
    have hres : ((T : ℝ) - s).toNNReal = R := by
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hst.2.le), NNReal.coe_sub hsT.le, hscoe]
    have hulim : Tendsto u atTop (𝓝 s.toNNReal) := by
      apply NNReal.tendsto_coe.mp
      simpa only [hscoe] using tendsto_floorGridDate hδev hδlim hst.1.le
    have hklim : Tendsto (fun n ↦ gridDate (δ n) (k n)) atTop (𝓝 R) :=
      tendsto_gridDate_sub_floorGridIndex_succ hδev hδlim hNlim hst.1.le hst.2
    have hk : ∀ᶠ n in atTop, gridDate (δ n) (k n) ≤ R := Eventually.of_forall fun n ↦ by
      have hsN : s < (gridDate (δ n) (N n) : ℝ) := by rw [hN n]; exact hst.2
      simpa only [hN n] using gridDate_sub_floorGridIndex_succ_le (hδ n) hst.1.le hsN
    have hne := stockProcess_ae_ne p hW.toIsPreBrownianReal hs hs'
      (optimalStoppingBoundary p μ F W R)
    have hsource := tendsto_integral_discountedBermudanSource p μ W hW hm hWm hs
      hδ hδlim hulim hR hklim hk hne
    rw [integral_discountedExerciseSource_eq_exercisePremiumDensity p μ W hW.toIsPreBrownianReal
      hs (hB R) hs', hscoe] at hsource
    have hbR : b ((T : ℝ) - s) = optimalStoppingBoundary p μ F W R := congrArg
      (optimalStoppingBoundary p μ F W) hres
    simpa only [g, hbR, bermudanPremiumStep, bermudanPremiumAtIndex, discountedBermudanSource,
      u, k, mul_div_assoc] using hsource
  have hP := tendsto_bermudanPrice_of_premiumStep_rows p μ W hW.toIsPreBrownianReal hm
    hs.le hδ hN hrow
  rw [integral_discountedPutPayoff_eq_europeanPut p μ W hW.toIsPreBrownianReal hs hT] at hP
  unfold Dividends.premiumPut
  rw [ite_eq_left hT', intervalIntegral.integral_of_le hT'.le, integral_Ioc_eq_integral_Ioo]
  exact tendsto_nhds_unique hP hV

end AmericanPut.Stochastic
