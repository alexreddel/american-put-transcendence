import AmericanPut.Stochastic.Bridge
import AmericanPut.Stochastic.Perpetual
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Deterministic waiting and the Black–Scholes exercise source

A deterministic wait is an admissible stopping rule. Its American put payoff dominates
its signed intrinsic payoff, whose expectation is computed from the Gaussian stock moment.
Contact with immediate exercise therefore constrains the carrying cost.
-/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private theorem stockProcess_factor (p : Dividends.Parameters) (W : ℝ≥0 → Ω → ℝ)
    (stock : ℝ) (u : ℝ≥0) (ω : Ω) :
    stockProcess p W stock u ω =
      (stock * Real.exp (Dividends.drift p * u)) * Real.exp (p.volatility * W u ω) := by
  rw [stockProcess, Real.exp_add, mul_assoc]

/-- The stock process at a deterministic time has a finite first moment. -/
theorem stockProcess_integrable (p : Dividends.Parameters) (μ : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) (stock : ℝ) (u : ℝ≥0) :
    Integrable (stockProcess p W stock u) μ := by
  have hExp : Integrable (fun ω => Real.exp (p.volatility * W u ω)) μ :=
    (hW.hasLaw_eval u).integrable_comp (integrable_exp_mul_gaussianReal p.volatility)
  have hEq : stockProcess p W stock u =
      (fun ω => (stock * Real.exp (Dividends.drift p * u)) * Real.exp (p.volatility * W u ω)) :=
    funext (stockProcess_factor p W stock u)
  rw [hEq]
  exact hExp.const_mul _

/-- The lognormal first moment follows from the Gaussian exponential moment at fixed time. -/
theorem integral_stockProcess (p : Dividends.Parameters) (μ : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) (stock : ℝ) (u : ℝ≥0) :
    (∫ ω, stockProcess p W stock u ω ∂μ) = stock * Real.exp ((p.rate - p.dividend) * u) := by
  simp_rw [stockProcess_factor p W stock u]
  rw [integral_const_mul]
  change (stock * Real.exp (Dividends.drift p * u)) * mgf (W u) μ p.volatility = _
  rw [mgf_gaussianReal (hW.hasLaw_eval u), zero_mul, zero_add, mul_assoc, ← Real.exp_add]
  congr 2
  unfold Dividends.drift Dividends.diffusionTimeScale
  ring

private theorem deterministicPayoff_integrable (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ)
    {stock : ℝ} (hs : 0 ≤ stock) (u : ℝ≥0) :
    Integrable (discountedPutPayoff p W stock (fun _ => u)) μ := by
  have hStock : AEMeasurable (stockProcess p W stock u) μ :=
    (stockProcess_integrable p μ W hW stock u).aemeasurable
  have hMeas : AEMeasurable (discountedPutPayoff p W stock (fun _ => u)) μ :=
    aemeasurable_const.mul ((aemeasurable_const.sub hStock).max aemeasurable_const)
  apply (integrable_const p.strike).mono' hMeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    have hdisc : Real.exp (-p.rate * u) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.rate_pos.le) u.2)
    have hpay : max (p.strike - stockProcess p W stock u ω) 0 ≤ p.strike :=
      max_le (sub_le_self _ (mul_nonneg hs (Real.exp_nonneg _))) p.strike_pos.le
    change ‖Real.exp (-p.rate * u) * max (p.strike - stockProcess p W stock u ω) 0‖ ≤ p.strike
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (le_max_right _ _))]
    exact (mul_le_mul_of_nonneg_left hpay (Real.exp_nonneg _)).trans
      (mul_le_of_le_one_left p.strike_pos.le hdisc)

/-- Waiting to a deterministic date gives the expected signed intrinsic payoff as a lower
bound for the American stopping value. -/
theorem deterministic_wait_lower_bound (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) {stock : ℝ} (hs : 0 ≤ stock)
    {u time : ℝ≥0} (hu : u ≤ time) :
    p.strike * Real.exp (-p.rate * u) - stock * Real.exp (-p.dividend * u) ≤
      optimalStoppingPut p μ F W stock time := by
  have hStock := stockProcess_integrable p μ W hW stock u
  have hPayoff := deterministicPayoff_integrable p μ W hW hs u
  have hDiscountedStock :
      Real.exp (-p.rate * u) * (stock * Real.exp ((p.rate - p.dividend) * u)) =
        stock * Real.exp (-p.dividend * u) := by
    rw [mul_left_comm (Real.exp _) stock, ← Real.exp_add]
    congr 2
    ring
  calc
    _ = ∫ ω, Real.exp (-p.rate * u) * (p.strike - stockProcess p W stock u ω) ∂μ := by
      rw [integral_const_mul, integral_sub (integrable_const p.strike) hStock, integral_const,
        probReal_univ, one_smul, integral_stockProcess p μ W hW, mul_sub, hDiscountedStock, mul_comm]
    _ ≤ ∫ ω, discountedPutPayoff p W stock (fun _ => u) ω ∂μ := by
      apply integral_mono (((integrable_const p.strike).sub hStock).const_mul _) hPayoff
      exact fun ω => mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_nonneg _)
    _ ≤ optimalStoppingPut p μ F W stock time :=
      le_csSup (stoppingValues_bddAbove p μ F W hs time)
        ⟨fun _ => u, isStoppingTime_const F u, fun _ => hu, rfl⟩

/-- At positive maturity a contact stock cannot have strictly negative exercise source. -/
theorem dividend_mul_le_rate_mul_strike_of_contact (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) {stock : ℝ} (hs : 0 ≤ stock)
    {time : ℝ≥0} (htime : 0 < time)
    (hcontact : optimalStoppingPut p μ F W stock time = p.strike - stock) :
    p.dividend * stock ≤ p.rate * p.strike := by
  have hPos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have hSmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u < (time : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (NNReal.coe_pos.mpr htime))
  have hwait : ∀ᶠ u : ℝ in 𝓝[>] 0,
      Real.exp (-p.rate * u) - (stock / p.strike) * Real.exp (-p.dividend * u) ≤
        1 - stock / p.strike := by
    filter_upwards [hPos, hSmall] with u hpos hu
    have hu' : u.toNNReal ≤ time := NNReal.coe_le_coe.mp (by
      rw [Real.coe_toNNReal _ hpos.le]
      exact hu.le)
    have h := deterministic_wait_lower_bound p μ F W hW hs hu'
    rw [Real.coe_toNNReal _ hpos.le, hcontact] at h
    calc
      _ = (p.strike * Real.exp (-p.rate * u) - stock * Real.exp (-p.dividend * u)) / p.strike := by
        field_simp [p.strike_pos.ne']
      _ ≤ (p.strike - stock) / p.strike := div_le_div_of_nonneg_right h p.strike_pos.le
      _ = 1 - stock / p.strike := by field_simp [p.strike_pos.ne']
  apply (div_le_iff₀ p.strike_pos).mp
  rw [mul_div_assoc]
  exact exerciseSource_nonneg_of_small_wait hwait

/-- At positive maturity the contact threshold is at most the right-expiry cutoff. -/
theorem optimalStoppingBoundary_le_expiryBoundaryLimit (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W μ) {time : ℝ≥0} (htime : 0 < time) :
    optimalStoppingBoundary p μ F W time ≤ Dividends.expiryBoundaryLimit p := by
  unfold optimalStoppingBoundary
  apply csSup_le
  · exact ⟨0, ⟨le_rfl, p.strike_pos.le⟩, by simp [optimalStoppingPut_at_zero_spot p μ F W hW]⟩
  · rintro stock ⟨⟨hstock, hstrike⟩, hcontact⟩
    unfold Dividends.expiryBoundaryLimit
    split
    · exact hstrike
    · rename_i hq
      have hqpos : 0 < p.dividend := p.rate_pos.trans (lt_of_not_ge hq)
      apply (le_div_iff₀ hqpos).mpr
      rw [mul_comm stock]
      exact dividend_mul_le_rate_mul_strike_of_contact p μ F W hW.toIsPreBrownianReal
        hstock htime hcontact

/-- Waiting to a positive time gives a strictly positive expected payoff at any positive spot.
The nondegenerate Gaussian increment gives positive mass to stock prices below the strike. -/
theorem deterministic_wait_payoff_pos (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ)
    {stock : ℝ} (hs : 0 < stock) {time : ℝ≥0} (htime : 0 < time) :
    0 < ∫ ω, discountedPutPayoff p W stock (fun _ => time) ω ∂μ := by
  let payoff := discountedPutPayoff p W stock (fun _ => time)
  let low := (Real.log (p.strike / stock) - Dividends.drift p * time) / p.volatility
  let below : Set Ω := {ω | W time ω < low}
  have hLaw : μ below = gaussianReal 0 time (Iio low) :=
    (hW.hasLaw_eval time).measure_eq measurableSet_Iio
  letI : (gaussianReal 0 time).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 htime.ne').isOpenPosMeasure
  have hMass : 0 < μ below := by
    rw [hLaw]
    exact isOpen_Iio.measure_pos _ ⟨low - 1, by change low - 1 < low; linarith⟩
  have hSupport : below ⊆ Function.support payoff := by
    intro ω hω
    have hSmall : W time ω * p.volatility < Real.log (p.strike / stock) - Dividends.drift p * time :=
      (lt_div_iff₀ p.volatility_pos).mp hω
    rw [mul_comm (W time ω)] at hSmall
    have hStock : stockProcess p W stock time ω < p.strike := by
      unfold stockProcess
      calc
        _ < stock * Real.exp (Real.log (p.strike / stock)) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hs
        _ = p.strike := by
          rw [Real.exp_log (div_pos p.strike_pos hs), mul_div_cancel₀ _ hs.ne']
    apply (mul_pos (Real.exp_pos _) ((sub_pos.mpr hStock).trans_le (le_max_left _ _))).ne'
  have hNonneg : 0 ≤ payoff := fun ω => mul_nonneg (Real.exp_nonneg _) (le_max_right _ _)
  exact (integral_pos_iff_support_of_nonneg hNonneg (deterministicPayoff_integrable p μ W hW hs.le time)).mpr
    (hMass.trans_le (measure_mono hSupport))

/-- At positive maturity, the American put is strictly positive at any positive spot. -/
theorem optimalStoppingPut_pos (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) {stock : ℝ} (hs : 0 < stock)
    {time : ℝ≥0} (htime : 0 < time) :
    0 < optimalStoppingPut p μ F W stock time := by
  apply (deterministic_wait_payoff_pos p μ W hW hs htime).trans_le
  exact le_csSup (stoppingValues_bddAbove p μ F W hs.le time)
    ⟨fun _ => time, isStoppingTime_const F time, fun _ => le_rfl, rfl⟩

/-- At positive maturity, even the same deterministic wait from the strike gives a
uniformly positive lower bound at every exercise spot. Thus the boundary is below the strike. -/
theorem optimalStoppingBoundary_lt_strike (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W μ) {time : ℝ≥0} (htime : 0 < time) :
    optimalStoppingBoundary p μ F W time < p.strike := by
  let θ : Ω → ℝ≥0 := fun _ => time
  let chance := ∫ ω, discountedPutPayoff p W p.strike θ ω ∂μ
  have hChance : 0 < chance := deterministic_wait_payoff_pos p μ W hW.toIsPreBrownianReal p.strike_pos htime
  apply lt_of_le_of_lt (b := p.strike - chance) _ (sub_lt_self _ hChance)
  unfold optimalStoppingBoundary
  apply csSup_le
  · exact ⟨0, ⟨le_rfl, p.strike_pos.le⟩, by simp [optimalStoppingPut_at_zero_spot p μ F W hW]⟩
  · rintro stock ⟨⟨hstock, hstrike⟩, hcontact⟩
    have hWait : (∫ ω, discountedPutPayoff p W stock θ ω ∂μ) ≤
        optimalStoppingPut p μ F W stock time :=
      le_csSup (stoppingValues_bddAbove p μ F W hstock time)
        ⟨θ, isStoppingTime_const F time, fun _ => le_rfl, rfl⟩
    have hChanceWait : chance ≤ ∫ ω, discountedPutPayoff p W stock θ ω ∂μ := by
      apply integral_mono
        (deterministicPayoff_integrable p μ W hW.toIsPreBrownianReal p.strike_pos.le time)
        (deterministicPayoff_integrable p μ W hW.toIsPreBrownianReal hstock time)
      intro ω
      unfold discountedPutPayoff stockProcess
      exact mul_le_mul_of_nonneg_left
        (max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right hstrike (Real.exp_nonneg _)) _) le_rfl)
        (Real.exp_nonneg _)
    have hle := hChanceWait.trans hWait
    rw [hcontact] at hle
    linarith

end AmericanPut.Stochastic
