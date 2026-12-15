import AmericanPut.Stochastic.BrownianExponential
import AmericanPut.Stochastic.ClosedDowncrossing
import AmericanPut.Stochastic.ExerciseSet
import AmericanPut.Stochastic.StoppingSampling

/-! # The perpetual upper comparison and exercise threshold -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]
  (p : Dividends.Parameters) (μ : Measure Ω) [IsProbabilityMeasure μ]
  (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ)

/-- The Brownian stock preserves the expected discounted exponential tail at every bounded
stopping time when the Brownian exponential is a martingale in the chosen filtration. -/
theorem normalizedStoppedPayoffFamily_preservesTail
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ)
    (hM : Martingale (brownianExponential W (-Dividends.perpetualExponent p * p.volatility)) F μ)
    (stock d : ℝ) (T : ℝ≥0) :
    (normalizedStoppedPayoffFamily p F W hWm stock T).PreservesTail μ p.rate
      (Dividends.perpetualExponent p) d (Real.log (stock / p.strike)) := by
  let m := Dividends.perpetualExponent p
  let x := Real.log (stock / p.strike)
  let M := brownianExponential W (-m * p.volatility)
  have hcont : ∀ᵐ ω ∂μ, Continuous (M · ω) := by
    filter_upwards [hW.cont] with ω hω
    unfold M brownianExponential
    fun_prop
  have hM₀ : ∫ ω, M 0 ω ∂μ = 1 := by
    calc
      _ = ∫ _ : Ω, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
        simp [M, brownianExponential, hω]
      _ = 1 := by simp
  intro i
  obtain ⟨hi, hmean⟩ := integral_martingale_at_rule hM hcont i
  have hfactor (ω : Ω) :
      (normalizedStoppedPayoffFamily p F W hWm stock T).discountedTail p.rate m d i ω =
        perpetualTail m d x * M (i.time ω) ω := by
    let t := (i.time ω : ℝ)
    let w := W (i.time ω) ω
    have hc := Dividends.perpetualExponent_equation p
    change Dividends.diffusionTimeScale p * m ^ 2 - Dividends.drift p * m - p.rate = 0 at hc
    unfold Dividends.diffusionTimeScale at hc
    have he : -p.rate * t + -m * (x + (Dividends.drift p * t + p.volatility * w) - d) =
        -m * (x - d) + ((-m * p.volatility) * w - (-m * p.volatility) ^ 2 / 2 * t) := by
      linear_combination t * hc
    change Real.exp (-p.rate * t) * ((1 - Real.exp d) *
        Real.exp (-m * (x + (Dividends.drift p * t + p.volatility * w) - d))) = _
    rw [mul_left_comm, ← Real.exp_add, he, Real.exp_add]
    exact (mul_assoc _ _ _).symm
  change Integrable ((normalizedStoppedPayoffFamily p F W hWm stock T).discountedTail
    p.rate m d i) μ ∧
    (∫ ω, (normalizedStoppedPayoffFamily p F W hWm stock T).discountedTail p.rate m d i ω ∂μ) =
      perpetualTail m d x
  rw [funext hfactor]
  exact ⟨hi.const_mul _, by rw [integral_const_mul, hmean, hM₀, mul_one]⟩

private theorem perpetualJoin (p : Dividends.Parameters) :
    Real.exp (Real.log (Dividends.perpetualBoundary p / p.strike)) =
      Dividends.perpetualExponent p / (1 + Dividends.perpetualExponent p) := by
  rw [Real.exp_log (div_pos (Dividends.perpetualBoundary_pos p) p.strike_pos)]
  exact mul_div_cancel_left₀ _ p.strike_pos.ne'

private theorem perpetualJoin_neg (p : Dividends.Parameters) :
    Real.log (Dividends.perpetualBoundary p / p.strike) < 0 :=
  Real.log_neg (div_pos (Dividends.perpetualBoundary_pos p) p.strike_pos)
    ((div_lt_one p.strike_pos).mpr (Dividends.perpetualBoundary_lt_strike p))

/-- The perpetual exercise level lies in the exercise region of every finite-maturity put. -/
theorem perpetualBoundary_le_optimalStoppingBoundary
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ)
    (hM : Martingale (brownianExponential W (-Dividends.perpetualExponent p * p.volatility)) F μ)
    (T : ℝ≥0) :
    Dividends.perpetualBoundary p ≤ optimalStoppingBoundary p μ F W T := by
  let B := Dividends.perpetualBoundary p
  let d := Real.log (B / p.strike)
  let m := Dividends.perpetualExponent p
  have hB := Dividends.perpetualBoundary_pos p
  have hBk := Dividends.perpetualBoundary_lt_strike p
  have htail : p.strike * perpetualTail m d d = p.strike - B := by
    rw [perpetualTail_at_join (perpetualJoin_neg p).le, perpetualPayoff,
      max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (perpetualJoin_neg p).le))]
    rw [Real.exp_log (div_pos hB p.strike_pos), mul_sub, mul_one, mul_comm p.strike,
      div_mul_cancel₀ _ p.strike_pos.ne']
  have hupper : optimalStoppingPut p μ F W B T ≤ p.strike - B := by
    rw [optimalStoppingPut_eq_scaled_familyValue p μ F W hWm hB T, ← htail]
    have hpres := normalizedStoppedPayoffFamily_preservesTail p μ F W hWm hW hM B d T
    exact mul_le_mul_of_nonneg_left
      (StoppedPayoffFamily.value_le_perpetualTail _ μ p.rate_pos.le
        (Dividends.perpetualExponent_pos p) (perpetualJoin_neg p) (perpetualJoin p) hpres)
      p.strike_pos.le
  have hcontact : optimalStoppingPut p μ F W B T = p.strike - B :=
    le_antisymm hupper
      ((le_max_left _ _).trans (payoff_le_optimalStoppingPut p μ F W hW hB.le T))
  exact le_csSup ⟨p.strike, fun _ hs ↦ hs.1.2⟩ ⟨⟨hB.le, hBk.le⟩, hcontact⟩

/-- In continuation the error from replacing the finite-horizon stopping value by the
perpetual value is bounded by the discounted strike. -/
theorem perpetualPut_sub_optimalStoppingPut_bounds
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ) (hWa : StronglyAdapted F W)
    (hpaths : ∀ ω, Continuous (W · ω))
    (hM : Martingale (brownianExponential W (-Dividends.perpetualExponent p * p.volatility)) F μ)
    {stock : ℝ} (hs : Dividends.perpetualBoundary p < stock) (T : ℝ≥0) :
    0 ≤ Dividends.perpetualPut p stock - optimalStoppingPut p μ F W stock T ∧
    Dividends.perpetualPut p stock - optimalStoppingPut p μ F W stock T ≤
      p.strike * Real.exp (-p.rate * (T : ℝ)) := by
  let d := Real.log (Dividends.perpetualBoundary p / p.strike)
  let x := Real.log (stock / p.strike)
  let X (t : ℝ≥0) (ω : Ω) := x + (Dividends.drift p * (t : ℝ) + p.volatility * W t ω)
  have hXadapted : Adapted F X := fun t ↦ measurable_const.add
    (measurable_const.add (measurable_const.mul (hWa t).measurable))
  have hXcont (ω : Ω) : Continuous (X · ω) := by
    have hω := hpaths ω
    unfold X
    fun_prop
  have hx : d < x := Real.log_lt_log
    (div_pos (Dividends.perpetualBoundary_pos p) p.strike_pos)
    (div_lt_div_of_pos_right hs p.strike_pos)
  obtain ⟨i, hi⟩ := exists_bounded_first_downcrossing hXadapted hXcont d T
  apply perpetualPut_sub_optimalStoppingPut_bounds_of_stopped_samples p μ F W hWm hs
    (normalizedStoppedPayoffFamily_preservesTail p μ F W hWm hW hM stock d T) i
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
  have h₀ : d < X 0 ω := by simpa [X, hω] using hx
  rcases hi ω h₀ with heq | ⟨ht, hle⟩
  · exact Or.inl heq
  · right
    refine ⟨ht, ?_⟩
    change d ≤ X (i.time ω) ω
    rwa [ht]

/-- The perpetual upper comparison, including the immediate-exercise region. -/
theorem optimalStoppingPut_le_perpetualPut
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ) (hWa : StronglyAdapted F W)
    (hpaths : ∀ ω, Continuous (W · ω))
    (hM : Martingale (brownianExponential W (-Dividends.perpetualExponent p * p.volatility)) F μ)
    {stock : ℝ} (hs : 0 ≤ stock) (T : ℝ≥0) :
    optimalStoppingPut p μ F W stock T ≤ Dividends.perpetualPut p stock := by
  by_cases h : stock ≤ Dividends.perpetualBoundary p
  · rw [optimalStoppingPut_eq_exercisePayoff p μ F W hWm hW hs
      (h.trans (perpetualBoundary_le_optimalStoppingBoundary p μ F W hWm hW hM T)),
      Dividends.perpetualPut, ite_eq_left h]
  · exact sub_nonneg.mp (perpetualPut_sub_optimalStoppingPut_bounds p μ F W hWm hW hWa hpaths hM
      (lt_of_not_ge h) T).1

private theorem intrinsic_lt_perpetualPut {stock : ℝ} (hs : Dividends.perpetualBoundary p < stock) :
    p.strike - stock < Dividends.perpetualPut p stock := by
  let B := Dividends.perpetualBoundary p
  let d := Real.log (B / p.strike)
  let x := Real.log (stock / p.strike)
  let m := Dividends.perpetualExponent p
  have hB := Dividends.perpetualBoundary_pos p
  have hstock := hB.trans hs
  have hK := p.strike_pos
  have hratio : 0 < B / p.strike := div_pos hB hK
  have hx : d < x := Real.log_lt_log hratio (div_lt_div_of_pos_right hs hK)
  have htail := mul_lt_mul_of_pos_left
    (perpetualPayoff_lt_tail_off_join (m := m) (Dividends.perpetualExponent_pos p)
      (perpetualJoin_neg p) (perpetualJoin p) hx.ne') hK
  have hpay : p.strike - stock ≤ p.strike * perpetualPayoff x := by
    unfold perpetualPayoff
    rw [← show p.strike * (1 - Real.exp x) = p.strike - stock by
      rw [show Real.exp x = stock / p.strike from Real.exp_log (div_pos hstock hK),
        mul_sub, mul_one, mul_comm p.strike (stock / p.strike), div_mul_cancel₀ _ hK.ne']]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hK.le
  have hprice : p.strike * perpetualTail m d x = Dividends.perpetualPut p stock := by
    have hlog : x - d = Real.log (stock / B) := by
      dsimp only [x, d]
      rw [← Real.log_div (div_pos hstock hK).ne' hratio.ne', div_div_div_cancel_right₀ hK.ne']
    rw [Dividends.perpetualPut, ite_eq_right (not_le.mpr hs), perpetualTail, ← mul_assoc, hlog,
      show Real.exp d = B / p.strike from Real.exp_log hratio, mul_sub, mul_one,
      mul_comm p.strike (B / p.strike), div_mul_cancel₀ _ hK.ne']
    change (p.strike - B) * Real.exp (-m * Real.log (stock / B)) =
      (p.strike - B) * (stock / B) ^ (-m)
    rw [Real.rpow_def_of_pos (div_pos hstock hB), mul_comm (Real.log (stock / B))]
  exact hpay.trans_lt (htail.trans_eq hprice)

/-- The finite-maturity stopping boundaries converge to the perpetual level. -/
theorem tendsto_optimalStoppingBoundary_atTop
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ) (hWa : StronglyAdapted F W)
    (hpaths : ∀ ω, Continuous (W · ω))
    (hM : Martingale (brownianExponential W (-Dividends.perpetualExponent p * p.volatility)) F μ) :
    Tendsto (optimalStoppingBoundary p μ F W) atTop (𝓝 (Dividends.perpetualBoundary p)) := by
  refine tendsto_order.mpr ⟨fun x hx ↦ Eventually.of_forall fun T ↦ hx.trans_le
    (perpetualBoundary_le_optimalStoppingBoundary p μ F W hWm hW hM T), fun x hx ↦ ?_⟩
  have hdiscount : Tendsto (fun T : ℝ≥0 ↦ p.strike * Real.exp (-p.rate * (T : ℝ)))
      atTop (𝓝 0) := by
    have hh := (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr p.rate_pos)).comp
      (NNReal.tendsto_coe_atTop.mpr (tendsto_id (α := ℝ≥0)))
    simpa only [mul_zero, Function.comp_apply, id_eq] using
      (Real.tendsto_exp_atBot.comp hh).const_mul p.strike
  have hgap := sub_pos.mpr (intrinsic_lt_perpetualPut p hx)
  filter_upwards [(tendsto_order.mp hdiscount).2 _ hgap] with T hT
  by_contra! hbad
  have heq := optimalStoppingPut_eq_exercisePayoff p μ F W hWm hW
    ((Dividends.perpetualBoundary_pos p).trans hx).le hbad
  have hbound := (perpetualPut_sub_optimalStoppingPut_bounds p μ F W hWm hW hWa hpaths hM hx T).2
  exact (not_lt_of_ge hbound) (by rwa [heq])

/-- Natural-filtration perpetual limits for a Brownian motion with continuous paths. -/
theorem perpetualComparison_natural (hW : IsBrownianReal W μ)
    (hm : ∀ t, StronglyMeasurable (W t)) (hpaths : ∀ ω, Continuous (W · ω)) :
    let F₀ := Filtration.natural W hm
    (∀ stock T, 0 ≤ stock → optimalStoppingPut p μ F₀ W stock T ≤ Dividends.perpetualPut p stock) ∧
    Tendsto (optimalStoppingBoundary p μ F₀ W) atTop (𝓝 (Dividends.perpetualBoundary p)) := by
  let F₀ := Filtration.natural W hm
  have hWm : Measurable W.uncurry := measurable_uncurry_of_continuous_of_measurable hpaths
    (fun t ↦ (hm t).measurable)
  have hWa : StronglyAdapted F₀ W := Filtration.stronglyAdapted_natural hm
  have hM := martingale_brownianExponential_natural hW.toIsPreBrownianReal hm
    (-Dividends.perpetualExponent p * p.volatility)
  exact ⟨fun stock T hs ↦ optimalStoppingPut_le_perpetualPut p μ F₀ W hWm hW hWa hpaths hM hs T,
    tendsto_optimalStoppingBoundary_atTop p μ F₀ W hWm hW hWa hpaths hM⟩

end AmericanPut.Stochastic
