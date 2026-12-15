import AmericanPut.Dividends.Model
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Process.Stopping

/-! # The Brownian stopping problem for the American put

The choice of probability space, Brownian motion, and filtration is explicit.
The definition uses stopping times bounded by the time to maturity.
-/

namespace AmericanPut.Stochastic

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Black–Scholes stock process for constant parameters and initial stock price. -/
noncomputable def stockProcess (p : Dividends.Parameters) (W : ℝ≥0 → Ω → ℝ)
    (stock : ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  stock * Real.exp (Dividends.drift p * u + p.volatility * W u ω)

/-- Payoff at a stopping time, discounted to valuation time. -/
noncomputable def discountedPutPayoff (p : Dividends.Parameters) (W : ℝ≥0 → Ω → ℝ)
    (stock : ℝ) (τ : Ω → ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-p.rate * τ ω) * max (p.strike - stockProcess p W stock (τ ω) ω) 0

/-- Values attained by stopping rules that take values between zero and maturity. -/
noncomputable def stoppingValues (p : Dividends.Parameters) (μ : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ)
    (stock : ℝ) (time : ℝ≥0) : Set ℝ :=
  {v | ∃ τ : Ω → ℝ≥0, IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧
    (∀ ω, τ ω ≤ time) ∧ v = ∫ ω, discountedPutPayoff p W stock τ ω ∂μ}

/-- The stopping value, as a function of spot and nonnegative maturity. -/
noncomputable def optimalStoppingPut (p : Dividends.Parameters) (μ : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ)
    (stock : ℝ) (time : ℝ≥0) : ℝ :=
  sSup (stoppingValues p μ F W stock time)

/-- The upper endpoint of the contact set in spot. This convention gives
the strike at expiry. -/
noncomputable def optimalStoppingBoundary (p : Dividends.Parameters) (μ : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ) (time : ℝ≥0) : ℝ :=
  sSup {s ∈ Icc 0 p.strike | optimalStoppingPut p μ F W s time = p.strike - s}

/-- The Brownian exercise boundary, with maturity written as a real number. -/
noncomputable def brownianExerciseBoundary (p : Dividends.Parameters) (μ : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ) (t : ℝ) : ℝ :=
  optimalStoppingBoundary p μ F W t.toNNReal

variable (p : Dividends.Parameters) (μ : Measure Ω) (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : ℝ≥0 → Ω → ℝ)

theorem stoppingValues_nonempty (stock : ℝ) (time : ℝ≥0) :
    (stoppingValues p μ F W stock time).Nonempty :=
  ⟨_, fun _ ↦ 0, isStoppingTime_const F 0, fun _ ↦ zero_le, rfl⟩

omit [MeasurableSpace Ω] in
private theorem discountedPutPayoff_bounds {stock : ℝ} (hs : 0 ≤ stock)
    (τ : Ω → ℝ≥0) (ω : Ω) :
    0 ≤ discountedPutPayoff p W stock τ ω ∧ discountedPutPayoff p W stock τ ω ≤ p.strike := by
  have hpayoff : max (p.strike - stockProcess p W stock (τ ω) ω) 0 ≤ p.strike := by
    apply max_le _ p.strike_pos.le
    apply sub_le_self
    unfold stockProcess
    positivity
  have hdisc : Real.exp (-p.rate * τ ω) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.rate_pos.le) (τ ω).2)
  unfold discountedPutPayoff
  constructor
  · exact mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  · exact (mul_le_mul_of_nonneg_left hpayoff (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left p.strike_pos.le hdisc)

private theorem expectedDiscountedPutPayoff_le_strike [IsProbabilityMeasure μ] {stock : ℝ}
    (hs : 0 ≤ stock) (τ : Ω → ℝ≥0) :
    (∫ ω, discountedPutPayoff p W stock τ ω ∂μ) ≤ p.strike := by
  calc
    _ ≤ ∫ _ : Ω, p.strike ∂μ :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun ω ↦ (discountedPutPayoff_bounds p W hs τ ω).1)
        (integrable_const _)
        (Filter.Eventually.of_forall fun ω ↦ (discountedPutPayoff_bounds p W hs τ ω).2)
    _ = p.strike := by simp

theorem stoppingValues_bddAbove [IsProbabilityMeasure μ] {stock : ℝ}
    (hs : 0 ≤ stock) (time : ℝ≥0) : BddAbove (stoppingValues p μ F W stock time) := by
  refine ⟨p.strike, ?_⟩
  rintro v ⟨τ, _, _, rfl⟩
  exact expectedDiscountedPutPayoff_le_strike p μ W hs τ

theorem optimalStoppingPut_mono [IsProbabilityMeasure μ] {stock : ℝ} (hs : 0 ≤ stock) :
    Monotone (optimalStoppingPut p μ F W stock) := by
  intro s t hst
  apply csSup_le (stoppingValues_nonempty p μ F W stock s)
  rintro v ⟨τ, hτ, hbound, rfl⟩
  exact le_csSup (stoppingValues_bddAbove p μ F W hs t)
    ⟨τ, hτ, fun ω ↦ (hbound ω).trans hst, rfl⟩

theorem optimalStoppingPut_le_strike [IsProbabilityMeasure μ] {stock : ℝ} (hs : 0 ≤ stock)
    (time : ℝ≥0) : optimalStoppingPut p μ F W stock time ≤ p.strike := by
  apply csSup_le (stoppingValues_nonempty p μ F W stock time)
  rintro v ⟨τ, _, _, rfl⟩
  exact expectedDiscountedPutPayoff_le_strike p μ W hs τ

theorem optimalStoppingPut_at_expiry [IsProbabilityMeasure μ]
    (hW : IsBrownianReal W μ) (stock : ℝ) :
    optimalStoppingPut p μ F W stock 0 = max (p.strike - stock) 0 := by
  have hzeroIntegration :
      (∫ ω, discountedPutPayoff p W stock (fun _ ↦ 0) ω ∂μ) = max (p.strike - stock) 0 := by
    calc
      _ = ∫ _ : Ω, max (p.strike - stock) 0 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
        simp [discountedPutPayoff, stockProcess, hω]
      _ = _ := by simp
  unfold optimalStoppingPut
  rw [show stoppingValues p μ F W stock 0 = {max (p.strike - stock) 0} by
    ext v
    constructor
    · rintro ⟨τ, _, hbound, rfl⟩
      have hτ : τ = fun _ ↦ 0 := funext fun ω ↦ le_antisymm (hbound ω) zero_le
      simpa only [hτ, mem_singleton_iff] using hzeroIntegration
    · intro hv
      exact ⟨fun _ ↦ 0, isStoppingTime_const F 0, fun _ ↦ le_rfl,
        (mem_singleton_iff.mp hv).trans hzeroIntegration.symm⟩]
  exact csSup_singleton _

theorem payoff_le_optimalStoppingPut [IsProbabilityMeasure μ] (hW : IsBrownianReal W μ)
    {stock : ℝ} (hs : 0 ≤ stock) (time : ℝ≥0) :
    max (p.strike - stock) 0 ≤ optimalStoppingPut p μ F W stock time := by
  rw [← optimalStoppingPut_at_expiry p μ F W hW stock]
  exact optimalStoppingPut_mono p μ F W hs zero_le

theorem optimalStoppingPut_at_zero_spot [IsProbabilityMeasure μ] (hW : IsBrownianReal W μ)
    (time : ℝ≥0) : optimalStoppingPut p μ F W 0 time = p.strike := by
  refine le_antisymm (optimalStoppingPut_le_strike p μ F W le_rfl time) ?_
  simpa only [sub_zero, max_eq_left p.strike_pos.le] using
    payoff_le_optimalStoppingPut p μ F W hW (stock := 0) le_rfl time

theorem optimalStoppingBoundary_at_expiry [IsProbabilityMeasure μ]
    (hW : IsBrownianReal W μ) : optimalStoppingBoundary p μ F W 0 = p.strike := by
  unfold optimalStoppingBoundary
  rw [show {s ∈ Icc 0 p.strike | optimalStoppingPut p μ F W s 0 = p.strike - s} =
      Icc 0 p.strike by
    ext s
    constructor
    · exact fun hs ↦ hs.1
    · intro hs
      exact ⟨hs, (optimalStoppingPut_at_expiry p μ F W hW s).trans
        (max_eq_left (sub_nonneg.mpr hs.2))⟩]
  exact csSup_Icc p.strike_pos.le

theorem optimalStoppingBoundary_antitone [IsProbabilityMeasure μ]
    (hW : IsBrownianReal W μ) : Antitone (optimalStoppingBoundary p μ F W) := by
  intro start finish htime
  let contact (t : ℝ≥0) := {s ∈ Icc 0 p.strike | optimalStoppingPut p μ F W s t = p.strike - s}
  have hzero (t : ℝ≥0) : 0 ∈ contact t :=
    ⟨⟨le_rfl, p.strike_pos.le⟩, by
      rw [optimalStoppingPut_at_zero_spot p μ F W hW t, sub_zero]⟩
  have hbdd : BddAbove (contact start) := ⟨p.strike, fun _ hs => hs.1.2⟩
  change sSup (contact finish) ≤ sSup (contact start)
  apply csSup_le ⟨0, hzero finish⟩
  intro s hs
  apply le_csSup hbdd
  refine ⟨hs.1, le_antisymm ?_ ?_⟩
  · exact (optimalStoppingPut_mono p μ F W hs.1.1 htime).trans hs.2.le
  · exact (le_max_left _ _).trans (payoff_le_optimalStoppingPut p μ F W hW hs.1.1 start)

end AmericanPut.Stochastic
