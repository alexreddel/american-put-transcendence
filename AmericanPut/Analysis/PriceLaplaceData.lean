import AmericanPut.Analysis.PriceResolvent
import AmericanPut.Analysis.PremiumExpiry
import AmericanPut.Analysis.FourierSmoothing
import AmericanPut.Analysis.LaplaceAnalytic

/-! # The original Laplace half-plane for the heat price difference -/

namespace AmericanPut

open Complex Filter MeasureTheory Set
open scoped Topology

theorem measurable_heatPremiumDifference_time {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (X : ℝ) :
    Measurable (fun t ↦ heatPremiumDifference p b t X) := by
  have hc : ContinuousOn (fun t ↦ heatPremiumPut p b t X) (Ioi 0) := by
    refine ((continuousOn_heatPremiumPutWithExpiry hb).comp
      (continuous_id.prodMk (continuous_const (y := X))).continuousOn (fun t ht ↦ ?_)).congr ?_
    · exact ⟨(show 0 < t from ht).le, mem_univ _⟩
    · intro t ht
      exact (heatPremiumPutWithExpiry_of_pos p b ht X).symm
  have hp := hc.measurable_piecewise (g := fun _ ↦ heatPayoff p 0 X) continuousOn_const measurableSet_Ioi
  exact (Real.continuous_exp.mul (continuous_const (y := perpetualHeatProfile p X))).measurable.sub hp

theorem heatPremiumDifference_exponential_bound {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (X : ℝ) : ∃ C ≥ (0 : ℝ), ∀ t > 0,
      ‖(heatPremiumDifference p b t X : ℂ)‖ ≤ C * Real.exp t := by
  refine ⟨|perpetualHeatProfile p X| + Real.exp (rho p * X), by positivity, ?_⟩
  intro t ht
  rw [heatPremiumDifference_of_pos ht, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |heatPerpetualPut p t X| + |heatPremiumPut p b t X| := abs_sub _ _
    _ ≤ Real.exp t * |perpetualHeatProfile p X| + Real.exp (t + rho p * X) := by
      rw [heatPerpetualPut, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
        abs_of_nonneg (heatPremiumPut_nonneg hb ht X)]
      exact add_le_add (le_refl _) (heatPremiumPut_le_exp b ht.le X)
    _ = _ := by rw [Real.exp_add]; ring

theorem integrable_dampedPositive_heatPremiumDifference {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {c : ℝ} (hc : 1 < c) (X : ℝ) :
    Integrable (dampedPositive (fun t ↦ (heatPremiumDifference p b t X : ℂ)) c) := by
  have h := (laplace_heatPremiumDifference hb hc X).1
  rw [dampedPositive, integrable_indicator_iff measurableSet_Ioi]
  simpa only [IntegrableOn, Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul,
    Complex.ofReal_exp, Complex.ofReal_neg] using Complex.ofRealCLM.integrable_comp h

/-- Agreement of a proposed price transform on the real Laplace ray gives
agreement on the entire original open half-plane. -/
theorem eqOn_priceLaplace_of_eqOn_real {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (X : ℝ) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F {s | 1 < s.re})
    (hreal : ∀ s : ℝ, 1 < s → F (s : ℂ) =
      oneSidedLaplace (fun t ↦ (heatPremiumDifference p b t X : ℂ)) (s : ℂ)) :
    EqOn F (oneSidedLaplace (fun t ↦ (heatPremiumDifference p b t X : ℂ))) {s | 1 < s.re} := by
  obtain ⟨C, hC, hbound⟩ := heatPremiumDifference_exponential_bound hb X
  have hG := analyticOnNhd_oneSidedLaplace (f := fun t ↦ (heatPremiumDifference p b t X : ℂ)) (ω := 1)
    (Complex.continuous_ofReal.measurable.comp (measurable_heatPremiumDifference_time hb X)) hC
    (fun t ht ↦ by simpa only [one_mul] using hbound t ht)
  have hU : IsPreconnected {s : ℂ | 1 < s.re} :=
    ((convex_Ioi (1 : ℝ)).linear_preimage reCLM.toLinearMap).isPreconnected
  exact eqOn_of_analyticOnNhd_of_eq_real_tail hF hG hU (a := 2) (by simp)
    (fun s hs ↦ hreal s ((by norm_num : (1 : ℝ) < 2).trans hs))

end AmericanPut
