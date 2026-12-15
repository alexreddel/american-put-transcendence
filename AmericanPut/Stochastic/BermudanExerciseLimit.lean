import AmericanPut.Stochastic.BermudanConvergence
import AmericanPut.Stochastic.BermudanPremium
import AmericanPut.Stochastic.GaussianEscape
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Limits of the discrete exercise correction inside the exercise region -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

private theorem tendsto_discountLoss_div (c : ℝ) {δ : ℕ → ℝ≥0}
    (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ (1 - Real.exp (-c * (δ n : ℝ))) / (δ n : ℝ)) atTop (𝓝 c) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (-c) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).const_mul (-c)
    simpa only [id_eq, mul_one, mul_zero, Real.exp_zero, one_mul] using h.exp
  have ht : Tendsto (fun n ↦ (δ n : ℝ)) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mpr hlim, Eventually.of_forall fun n ↦ ?_⟩
    exact (show (0 : ℝ) < δ n from hδ n).ne'
  have hh := ((hasDerivAt_iff_tendsto_slope.mp hd).comp ht).neg
  simpa only [Function.comp_apply, slope_def_field, sub_zero, mul_zero, Real.exp_zero,
    ← neg_div, neg_sub, neg_neg] using hh

/-- If the previous grid value equals intrinsic value below a level above the limiting
stock, the error from using the signed intrinsic payoff in one Gaussian step is o(step). -/
theorem tendsto_bermudanIntrinsicStepError_div (p : Dividends.Parameters) {δ : ℕ → ℝ≥0}
    {N : ℕ → ℕ} {x : ℝ} {s : ℕ → ℝ} {b : ℝ}
    (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 x))
    (hs₀ : ∀ n, 0 ≤ s n) (hx : 0 ≤ x) (hxb : x < b)
    (hp : ∀ᶠ n in atTop, ∀ y ∈ Icc 0 b, bermudanPrice p (δ n) (N n) y = p.strike - y) :
    Tendsto (fun n ↦ (gaussianStockStep p (δ n) (bermudanPrice p (δ n) (N n)) (s n) -
      (p.strike - s n * Real.exp ((p.rate - p.dividend) * (δ n : ℝ)))) / (δ n : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨m, hxm, hmb⟩ := exists_between hxb
  have hm₀ : 0 < m := hx.trans_lt hxm
  let c := |Dividends.drift p| + p.volatility
  let a := Real.log (b / m) / (c + 1)
  have hc : 0 ≤ c := add_nonneg (abs_nonneg _) p.volatility_pos.le
  have hlog : 0 < Real.log (b / m) := Real.log_pos ((one_lt_div hm₀).mpr hmb)
  have ha : 0 < a := div_pos hlog (by positivity)
  have hca : c * a ≤ Real.log (b / m) := by
    have he : (c + 1) * a = Real.log (b / m) := by
      unfold a
      rw [mul_comm, div_mul_cancel₀ _ (show c + 1 ≠ 0 by positivity)]
    nlinarith only [he, ha.le]
  let C := m * Real.exp |Dividends.drift p|
  have hδreal : Tendsto (fun n ↦ (δ n : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.mpr hδlim
  let E (n : ℕ) (z : ℝ) := bermudanPrice p (δ n) (N n) (stockTransition p (δ n) (s n) z) -
    (p.strike - stockTransition p (δ n) (s n) z)
  have hEi (n : ℕ) : Integrable (E n) (gaussianReal 0 (δ n)) :=
    (gaussianStockStep_bermudanPrice_integrable p (δ n) (N n) (s n)).sub
      ((integrable_const p.strike).sub (integral_stockTransition p (δ n) (s n)).1)
  have hE (n : ℕ) : (∫ z, E n z ∂gaussianReal 0 (δ n)) =
      gaussianStockStep p (δ n) (bermudanPrice p (δ n) (N n)) (s n) -
        (p.strike - s n * Real.exp ((p.rate - p.dividend) * (δ n : ℝ))) := by
    unfold E gaussianStockStep
    obtain ⟨hIi, hI⟩ := integral_stockTransition p (δ n) (s n)
    have hright : (∫ z, p.strike - stockTransition p (δ n) (s n) z ∂gaussianReal 0 (δ n)) =
        p.strike - s n * Real.exp ((p.rate - p.dividend) * (δ n : ℝ)) := by
      rw [integral_sub (integrable_const p.strike) hIi, hI]
      simp
    rw [← hright]
    exact integral_sub (gaussianStockStep_bermudanPrice_integrable p (δ n) (N n) (s n))
      ((integrable_const p.strike).sub hIi)
  have hnonneg (n : ℕ) (z : ℝ) : 0 ≤ E n z := by
    let y := stockTransition p (δ n) (s n) z
    have hy : 0 ≤ y := mul_nonneg (hs₀ n) (Real.exp_nonneg _)
    have hy' : p.strike - y ≤ bermudanPayoff p y := by
      rw [bermudanPayoff, max_eq_left hy]
      exact le_max_left _ _
    exact sub_nonneg.mpr (hy'.trans (bermudanPayoff_le_bermudanPrice p _ _ _))
  have htail : ∀ᶠ n in atTop, (∫ z, E n z ∂gaussianReal 0 (δ n)) ≤
      C * gaussianEscape p.volatility a (δ n) := by
    filter_upwards [hp, (tendsto_order.mp hδreal).2 a ha, (tendsto_order.mp hδreal).2 1 zero_lt_one,
      (tendsto_order.mp hs).2 m hxm] with n hn hbδ hδ₁ hsn
    have hpoint (z : ℝ) : E n z ≤ C * (Ioi a).indicator (fun z ↦ Real.exp (p.volatility * z)) z := by
      let y := stockTransition p (δ n) (s n) z
      have hy : 0 ≤ y := mul_nonneg (hs₀ n) (Real.exp_nonneg _)
      by_cases hz : a < z
      · rw [indicator_of_mem (show z ∈ Ioi a from hz)]
        have hcap : E n z ≤ y := by
          change bermudanPrice p (δ n) (N n) y - (p.strike - y) ≤ y
          linarith only [(bermudanPrice_bounds p (δ n) (N n) y).2]
        have hcoef : Dividends.drift p * (δ n : ℝ) ≤ |Dividends.drift p| :=
          (mul_le_mul_of_nonneg_right (le_abs_self _) (δ n).2).trans
            (mul_le_of_le_one_right (abs_nonneg _) hδ₁.le)
        refine hcap.trans ?_
        change s n * Real.exp (Dividends.drift p * (δ n : ℝ) + p.volatility * z) ≤
          (m * Real.exp |Dividends.drift p|) * Real.exp (p.volatility * z)
        rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul hsn.le (Real.exp_le_exp.mpr (add_le_add hcoef le_rfl))
          (Real.exp_nonneg _) hm₀.le
      · have hcoef : Dividends.drift p * (δ n : ℝ) + p.volatility * z ≤ c * a := by
          calc
            _ ≤ |Dividends.drift p| * a + p.volatility * a := add_le_add
              ((mul_le_mul_of_nonneg_right (le_abs_self _) (δ n).2).trans
                (mul_le_mul_of_nonneg_left hbδ.le (abs_nonneg _)))
              (mul_le_mul_of_nonneg_left (not_lt.mp hz) p.volatility_pos.le)
            _ = c * a := (add_mul _ _ _).symm
        have hyb : y ≤ b := by
          have hbm : 0 < b / m := div_pos (hm₀.trans hmb) hm₀
          calc
            y ≤ m * Real.exp (Real.log (b / m)) := mul_le_mul hsn.le
              (Real.exp_le_exp.mpr (hcoef.trans hca)) (Real.exp_nonneg _) hm₀.le
            _ = b := by rw [Real.exp_log hbm, ← mul_div_assoc, mul_div_cancel_left₀ _ hm₀.ne']
        have hY := hn y ⟨hy, hyb⟩
        have hnz : z ∉ Ioi a := hz
        rw [indicator_of_notMem hnz, mul_zero]
        change bermudanPrice p (δ n) (N n) y - (p.strike - y) ≤ 0
        rw [hY, sub_self]
    rw [gaussianEscape, ← integral_indicator measurableSet_Ioi, ← integral_const_mul]
    exact integral_mono (hEi n) (((integrable_exp_mul_gaussianReal p.volatility).indicator
      measurableSet_Ioi).const_mul C) hpoint
  have hr := (tendsto_gaussianEscape_div p.volatility ha hδ hδlim).const_mul C
  rw [mul_zero] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr ?_ ?_
  · exact Eventually.of_forall fun n ↦ div_nonneg (by rw [← hE]; exact integral_nonneg (hnonneg n)) (δ n).2
  · filter_upwards [htail] with n hn
    rw [← hE, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn (δ n).2

/-- At an interior exercise point, the normalized discrete correction converges to the
positive part of the instantaneous exercise source. -/
theorem tendsto_bermudanCorrection_div_of_exercise (p : Dividends.Parameters)
    {δ : ℕ → ℝ≥0} {N : ℕ → ℕ} {x : ℝ} {s : ℕ → ℝ} {b : ℝ}
    (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 x))
    (hs₀ : ∀ n, 0 ≤ s n) (hx : 0 ≤ x) (hxb : x < b) (hbK : b ≤ p.strike)
    (hp : ∀ᶠ n in atTop, ∀ y ∈ Icc 0 b, bermudanPrice p (δ n) (N n) y = p.strike - y) :
    Tendsto (fun n ↦ bermudanCorrection p (δ n) (N n) (s n) / (δ n : ℝ))
      atTop (𝓝 (max (p.rate * p.strike - p.dividend * x) 0)) := by
  let E (n : ℕ) := gaussianStockStep p (δ n) (bermudanPrice p (δ n) (N n)) (s n) -
    (p.strike - s n * Real.exp ((p.rate - p.dividend) * (δ n : ℝ)))
  let D (c : ℝ) (n : ℕ) := Real.exp (-c * (δ n : ℝ))
  have hE : Tendsto (fun n ↦ E n / (δ n : ℝ)) atTop (𝓝 0) :=
    tendsto_bermudanIntrinsicStepError_div p hδ hδlim hs hs₀ hx hxb hp
  have hD : Tendsto (D p.rate) atTop (𝓝 1) := by
    have hd := (NNReal.tendsto_coe.mpr hδlim).const_mul (-p.rate)
    simpa only [NNReal.coe_zero, mul_zero, Real.exp_zero, D] using hd.rexp
  have hr := (tendsto_discountLoss_div p.rate hδ hδlim).const_mul p.strike
  have hq := hs.mul (tendsto_discountLoss_div p.dividend hδ hδlim)
  have hlim := ((hr.sub hq).sub (hD.mul hE)).max (tendsto_const_nhds (x := (0 : ℝ)))
  rw [one_mul, sub_zero, mul_comm p.strike p.rate, mul_comm x p.dividend] at hlim
  refine hlim.congr' ?_
  filter_upwards [(tendsto_order.mp hs).2 p.strike (hxb.trans_le hbK)] with n hn
  have hdq : D p.rate n * Real.exp ((p.rate - p.dividend) * (δ n : ℝ)) = D p.dividend n := by
    unfold D
    rw [← Real.exp_add]
    congr 1
    ring
  have hδ' : (0 : ℝ) < δ n := hδ n
  rw [bermudanCorrection, ← max_div_div_right hδ'.le, zero_div, bermudanPayoff,
    max_eq_left (hs₀ n), max_eq_left (sub_nonneg.mpr hn.le)]
  congr 1
  change p.strike * ((1 - D p.rate n) / (δ n : ℝ)) -
      s n * ((1 - D p.dividend n) / (δ n : ℝ)) - D p.rate n * (E n / (δ n : ℝ)) = _
  have hE' : gaussianStockStep p (δ n) (bermudanPrice p (δ n) (N n)) (s n) =
      E n + (p.strike - s n * Real.exp ((p.rate - p.dividend) * (δ n : ℝ))) := by
    unfold E
    ring
  have hnum : p.strike * (1 - D p.rate n) - s n * (1 - D p.dividend n) - D p.rate n * E n =
      p.strike - s n - D p.rate n * gaussianStockStep p (δ n) (bermudanPrice p (δ n) (N n)) (s n) := by
    rw [hE']
    linear_combination -(s n) * hdq
  calc
    _ = (p.strike * (1 - D p.rate n) - s n * (1 - D p.dividend n) - D p.rate n * E n) /
        (δ n : ℝ) := by simp only [div_eq_mul_inv]; ring
    _ = _ := congrArg (fun y : ℝ ↦ y / (δ n : ℝ)) hnum

/-- Interior exercise is inherited by all the earlier grid horizons. For a moving spot
converging to an interior exercise point the discrete source converges to its Black–Scholes rate. -/
theorem tendsto_bermudanCorrection_div_of_optimalStoppingExercise
    {Ω : Type*} [MeasurableSpace Ω] (p : Dividends.Parameters) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W μ) (hm : ∀ t, StronglyMeasurable (W t))
    (hWm : Measurable W.uncurry) {δ : ℕ → ℝ≥0} {N : ℕ → ℕ} {T : ℝ≥0}
    {x : ℝ} {s : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 x)) (hs₀ : ∀ n, 0 ≤ s n) (hx : 0 ≤ x) (hT : 0 < T)
    (hxb : x < optimalStoppingBoundary p μ (Filtration.natural W hm) W T)
    (hGrid : ∀ᶠ n in atTop, gridDate (δ n) (N n) ≤ T) :
    Tendsto (fun n ↦ bermudanCorrection p (δ n) (N n) (s n) / (δ n : ℝ))
      atTop (𝓝 (p.rate * p.strike - p.dividend * x)) := by
  let F := Filtration.natural W hm
  let b := optimalStoppingBoundary p μ F W T
  have hbK : b ≤ p.strike := (optimalStoppingBoundary_mem_contact p μ F W hWm hW T).1.2
  have hband : ∀ᶠ n in atTop, ∀ y ∈ Icc 0 b, bermudanPrice p (δ n) (N n) y = p.strike - y := by
    filter_upwards [hGrid] with n hn y hy
    have hb := hy.2.trans (optimalStoppingBoundary_antitone p μ F W hW hn)
    have he := optimalStoppingPut_eq_exercisePayoff p μ F W hWm hW hy.1 hb
    refine le_antisymm ((bermudanPrice_le_optimalStoppingPut p μ W hW.toIsPreBrownianReal hm
      hy.1 (hδ n) (N n)).trans_eq he) ?_
    have hk : bermudanPayoff p y = p.strike - y := by
      rw [bermudanPayoff, max_eq_left hy.1, max_eq_left (sub_nonneg.mpr (hy.2.trans hbK))]
    exact hk.symm.trans_le (bermudanPayoff_le_bermudanPrice p (δ n) (N n) y)
  have hcarry : 0 ≤ p.rate * p.strike - p.dividend * x := sub_nonneg.mpr
    (dividend_mul_le_rate_mul_strike_of_contact p μ F W hW.toIsPreBrownianReal hx hT
      (optimalStoppingPut_eq_exercisePayoff p μ F W hWm hW hx hxb.le))
  simpa only [max_eq_left hcarry] using
    tendsto_bermudanCorrection_div_of_exercise p hδ hδlim hs hs₀ hx hxb hbK hband

end AmericanPut.Stochastic
