import AmericanPut.Stochastic.BermudanContinuation
import AmericanPut.Stochastic.BermudanExerciseLimit

/-! # Convergence of the discounted Bermudan exercise source -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The discounted discrete exercise source at a grid date. -/
noncomputable def discountedBermudanSource (p : Dividends.Parameters)
    (W : ℝ≥0 → Ω → ℝ) (stock : ℝ) (δ : ℝ≥0) (k : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-p.rate * (u : ℝ)) *
    (bermudanCorrection p δ k (stockProcess p W stock u ω) / (δ : ℝ))

theorem measurable_discountedBermudanSource (p : Dividends.Parameters)
    (W : ℝ≥0 → Ω → ℝ) (stock : ℝ) (δ : ℝ≥0) (k : ℕ) (u : ℝ≥0)
    (hW : Measurable (W u)) : Measurable (discountedBermudanSource p W stock δ k u) := by
  have hg := measurable_gaussianStockStep p δ (measurable_bermudanPrice p δ k)
  unfold discountedBermudanSource bermudanCorrection bermudanPayoff stockProcess
  fun_prop

theorem discountedBermudanSource_bounds (p : Dividends.Parameters)
    (W : ℝ≥0 → Ω → ℝ) {stock : ℝ} (hs : 0 ≤ stock) {δ : ℝ≥0} (hδ : 0 < δ)
    (k : ℕ) (u : ℝ≥0) (ω : Ω) :
    0 ≤ discountedBermudanSource p W stock δ k u ω ∧
      discountedBermudanSource p W stock δ k u ω ≤ p.strike * p.rate := by
  have hx : 0 ≤ stockProcess p W stock u ω := mul_nonneg hs (Real.exp_pos _).le
  have hb := bermudanCorrection_bounds p δ k hx
  have hδ' : 0 < (δ : ℝ) := hδ
  have hq₀ := div_nonneg hb.1 hδ'.le
  have hq₁ := (div_le_iff₀ hδ').mpr hb.2
  have hd := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.rate_pos.le) u.2)
  unfold discountedBermudanSource
  exact ⟨mul_nonneg (Real.exp_pos _).le hq₀,
    (mul_le_mul_of_nonneg_right hd hq₀).trans (by simpa only [one_mul] using hq₁)⟩

/-- The discounted discrete exercise sources converge in expectation when the
stock distribution gives zero mass to the exercise threshold. -/
theorem tendsto_integral_discountedBermudanSource (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W μ)
    (hm : ∀ t, StronglyMeasurable (W t)) (hWm : Measurable W.uncurry)
    {stock : ℝ} (hs : 0 < stock) {δ u : ℕ → ℝ≥0} {k : ℕ → ℕ} {s T : ℝ≥0}
    (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hulim : Tendsto u atTop (𝓝 s)) (hT : 0 < T)
    (hklim : Tendsto (fun n ↦ gridDate (δ n) (k n)) atTop (𝓝 T))
    (hk : ∀ᶠ n in atTop, gridDate (δ n) (k n) ≤ T)
    (hne : ∀ᵐ ω ∂μ, stockProcess p W stock s ω ≠
      optimalStoppingBoundary p μ (Filtration.natural W hm) W T) :
    Tendsto (fun n ↦ ∫ ω, discountedBermudanSource p W stock (δ n) (k n) (u n) ω ∂μ)
      atTop (𝓝 (∫ ω, if stockProcess p W stock s ω ≤
          optimalStoppingBoundary p μ (Filtration.natural W hm) W T then
        Real.exp (-p.rate * (s : ℝ)) * (p.rate * p.strike - p.dividend * stockProcess p W stock s ω)
        else 0 ∂μ)) := by
  let F := Filtration.natural W hm
  let B := optimalStoppingBoundary p μ F W T
  have hd : Continuous (fun t : ℝ≥0 ↦ Real.exp (-p.rate * (t : ℝ))) := by fun_prop
  have hdlim := hd.continuousAt.tendsto.comp hulim
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ p.strike * p.rate)
    (fun n ↦ (measurable_discountedBermudanSource p W stock (δ n) (k n) (u n)
      (hm _).measurable).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ Eventually.of_forall fun ω ↦ ?_) ?_
  · obtain ⟨h₀, h₁⟩ := discountedBermudanSource_bounds p W hs.le (hδ n) (k n) (u n) ω
    simpa only [Real.norm_eq_abs, abs_of_nonneg h₀] using h₁
  · filter_upwards [hW.cont, hne] with ω hω hωne
    let x := stockProcess p W stock s ω
    let xn (n : ℕ) := stockProcess p W stock (u n) ω
    have hx : 0 < x := mul_pos hs (Real.exp_pos _)
    have hxn₀ (n : ℕ) : 0 ≤ xn n := mul_nonneg hs.le (Real.exp_pos _).le
    have hc : Continuous (fun t ↦ stockProcess p W stock t ω) := by
      unfold stockProcess
      fun_prop
    have hxn : Tendsto xn atTop (𝓝 x) := hc.continuousAt.tendsto.comp hulim
    change Tendsto (fun n ↦ discountedBermudanSource p W stock (δ n) (k n) (u n) ω)
      atTop (𝓝 (if x ≤ B then Real.exp (-p.rate * (s : ℝ)) *
        (p.rate * p.strike - p.dividend * x) else 0))
    change x ≠ B at hωne
    rcases lt_or_gt_of_ne hωne with he | hc
    · rw [if_pos he.le]
      exact hdlim.mul (tendsto_bermudanCorrection_div_of_optimalStoppingExercise p μ W hW hm hWm
        hδ hδlim hxn hxn₀ hx.le hT he hk)
    · rw [if_neg hc.not_ge]
      have hcont : bermudanPayoff p x < optimalStoppingPut p μ F W x T := by
        unfold bermudanPayoff
        rw [max_eq_left hx.le]
        exact payoff_lt_optimalStoppingPut_of_boundary_lt p μ F W hW hT hx hc
      have hlimit := tendsto_bermudanCorrection_div_of_continuation p μ W hW hm hWm
        hx hxn hT hδ hδlim hklim hcont
      have h := hdlim.mul hlimit
      change Tendsto (fun n ↦ discountedBermudanSource p W stock (δ n) (k n) (u n) ω)
        atTop (𝓝 (Real.exp (-p.rate * (s : ℝ)) * 0)) at h
      rwa [mul_zero] at h

end AmericanPut.Stochastic
