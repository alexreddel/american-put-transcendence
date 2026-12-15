import AmericanPut.Dividends.HeatSource
import AmericanPut.Stochastic.Bridge
import AmericanPut.Stochastic.Perpetual
import Mathlib.Algebra.Order.GroupWithZero.OrderIso

/-! # The perpetual comparison for the Brownian stopping value -/

namespace AmericanPut.Stochastic

open MeasureTheory Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The finite-valued stopping times used in the stopping-value supremum. -/
structure BoundedStoppingRule (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (T : ℝ≥0) where
  time : Ω → ℝ≥0
  isStoppingTime : IsStoppingTime F (fun ω ↦ (time ω : WithTop ℝ≥0))
  le_horizon : ∀ ω, time ω ≤ T

instance (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (T : ℝ≥0) :
    Nonempty (BoundedStoppingRule F T) :=
  ⟨⟨fun _ ↦ 0, isStoppingTime_const F 0, fun _ ↦ zero_le⟩⟩

private theorem BoundedStoppingRule.measurable_time {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {T : ℝ≥0} (i : BoundedStoppingRule F T) : Measurable i.time := by
  simpa only [WithTop.untopD_coe] using i.isStoppingTime.measurable'.untopD (0 : ℝ≥0)

/-- Evaluate each admissible rule in unit-strike log stock coordinates. -/
noncomputable def normalizedStoppedPayoffFamily (p : Dividends.Parameters)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ)
    (hW : Measurable W.uncurry) (stock : ℝ) (T : ℝ≥0) :
    StoppedPayoffFamily (BoundedStoppingRule F T) Ω where
  time i := i.time
  logSpot i ω := Real.log (stock / p.strike) +
    (Dividends.drift p * (i.time ω : ℝ) + p.volatility * W (i.time ω) ω)
  measurable_time i := i.measurable_time
  measurable_logSpot i := by
    have ht : Measurable (fun ω ↦ (i.time ω : ℝ)) :=
      NNReal.continuous_coe.measurable.comp i.measurable_time
    have hWt : Measurable (fun ω ↦ W (i.time ω) ω) :=
      hW.comp (i.measurable_time.prodMk measurable_id)
    exact measurable_const.add ((measurable_const.mul ht).add (measurable_const.mul hWt))

variable (p : Dividends.Parameters) (μ : Measure Ω)
  (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ)
  (hW : Measurable W.uncurry)

private theorem discountedPutPayoff_normalization {stock : ℝ} (hs : 0 < stock)
    {T : ℝ≥0} (i : BoundedStoppingRule F T) (ω : Ω) :
    discountedPutPayoff p W stock i.time ω =
      p.strike * (normalizedStoppedPayoffFamily p F W hW stock T).discountedPayoff p.rate i ω := by
  let v := Dividends.drift p * (i.time ω : ℝ) + p.volatility * W (i.time ω) ω
  let x := Real.log (stock / p.strike)
  have hstock : p.strike * Real.exp (x + v) = stock * Real.exp v := by
    rw [Real.exp_add, Real.exp_log (div_pos hs p.strike_pos), ← mul_assoc, ← mul_div_assoc,
      mul_div_cancel_left₀ _ p.strike_pos.ne']
  have hpay : p.strike * perpetualPayoff (x + v) = max (p.strike - stock * Real.exp v) 0 := by
    rw [perpetualPayoff, mul_max_of_nonneg _ _ p.strike_pos.le, mul_sub, mul_one, mul_zero, hstock]
  change Real.exp (-p.rate * (i.time ω : ℝ)) * max (p.strike - stock * Real.exp v) 0 =
    p.strike * (Real.exp (-p.rate * (i.time ω : ℝ)) * perpetualPayoff (x + v))
  rw [← hpay, mul_left_comm]

private theorem expectedPutPayoff_normalization {stock : ℝ} (hs : 0 < stock)
    {T : ℝ≥0} (i : BoundedStoppingRule F T) :
    (∫ ω, discountedPutPayoff p W stock i.time ω ∂μ) =
      p.strike * (normalizedStoppedPayoffFamily p F W hW stock T).expectedPayoff μ p.rate i := by
  rw [StoppedPayoffFamily.expectedPayoff, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall
    (discountedPutPayoff_normalization p F W hW hs i))

private theorem stoppingValues_eq_normalized_image {stock : ℝ} (hs : 0 < stock) (T : ℝ≥0) :
    stoppingValues p μ F W stock T = (fun v => p.strike * v) ''
      range ((normalizedStoppedPayoffFamily p F W hW stock T).expectedPayoff μ p.rate) := by
  let A := normalizedStoppedPayoffFamily p F W hW stock T
  ext v
  constructor
  · rintro ⟨τ, hτ, ht, rfl⟩
    let i : BoundedStoppingRule F T := ⟨τ, hτ, ht⟩
    exact ⟨A.expectedPayoff μ p.rate i, mem_range_self i,
      (expectedPutPayoff_normalization p μ F W hW hs i).symm⟩
  · rintro ⟨u, ⟨i, rfl⟩, rfl⟩
    exact ⟨i.time, i.isStoppingTime, i.le_horizon,
      (expectedPutPayoff_normalization p μ F W hW hs i).symm⟩

/-- The normalized stopped-payoff supremum is the Brownian option value
divided by strike. -/
theorem optimalStoppingPut_eq_scaled_familyValue [IsProbabilityMeasure μ]
    {stock : ℝ} (hs : 0 < stock) (T : ℝ≥0) :
    optimalStoppingPut p μ F W stock T =
      p.strike * (normalizedStoppedPayoffFamily p F W hW stock T).value μ p.rate := by
  let A := normalizedStoppedPayoffFamily p F W hW stock T
  have hset := stoppingValues_eq_normalized_image p μ F W hW hs T
  have hbdd : BddAbove (range (A.expectedPayoff μ p.rate)) := by
    refine ⟨1, ?_⟩
    intro u hu
    have hmem : p.strike * u ∈ stoppingValues p μ F W stock T := by
      rw [hset]
      exact mem_image_of_mem _ hu
    have hle := (le_csSup (stoppingValues_bddAbove p μ F W hs.le T) hmem).trans
      (optimalStoppingPut_le_strike p μ F W hs.le T)
    apply (mul_le_mul_iff_right₀ p.strike_pos).mp
    simpa only [mul_one] using hle
  rw [optimalStoppingPut, hset]
  exact ((OrderIso.mulLeft₀ p.strike p.strike_pos).map_csSup' (range_nonempty _) hbdd).symm

/-- The physical-unit residual bound from sampled exponential expectations
and a stopping rule that hits the join or expires above it. -/
theorem optimalStoppingPut_perpetualTail_gap [IsProbabilityMeasure μ]
    {stock : ℝ} (hs : 0 < stock) {T : ℝ≥0} {m d : ℝ}
    (hm : 0 < m) (hd : d < 0) (hjoin : Real.exp d = m / (1 + m))
    (hpreserves : (normalizedStoppedPayoffFamily p F W hW stock T).PreservesTail
      μ p.rate m d (Real.log (stock / p.strike)))
    (i : BoundedStoppingRule F T)
    (hexit : ∀ᵐ ω ∂μ,
      (normalizedStoppedPayoffFamily p F W hW stock T).logSpot i ω = d ∨
        (i.time ω = T ∧ d ≤ (normalizedStoppedPayoffFamily p F W hW stock T).logSpot i ω)) :
    0 ≤ p.strike * perpetualTail m d (Real.log (stock / p.strike)) -
      optimalStoppingPut p μ F W stock T ∧
    p.strike * perpetualTail m d (Real.log (stock / p.strike)) -
      optimalStoppingPut p μ F W stock T ≤ p.strike * Real.exp (-p.rate * (T : ℝ)) := by
  have h := (normalizedStoppedPayoffFamily p F W hW stock T).perpetualGap_bounds
    μ p.rate_pos.le hm hd hjoin hpreserves i hexit
  rw [optimalStoppingPut_eq_scaled_familyValue p μ F W hW hs T, ← mul_sub]
  exact ⟨mul_nonneg p.strike_pos.le h.1, mul_le_mul_of_nonneg_left h.2 p.strike_pos.le⟩

/-- Above the perpetual exercise level, the conditional comparison is with
the physical perpetual put used in the dividend heat coordinates. -/
theorem perpetualPut_sub_optimalStoppingPut_bounds_of_stopped_samples [IsProbabilityMeasure μ]
    {stock : ℝ} (hs : Dividends.perpetualBoundary p < stock) {T : ℝ≥0}
    (hpreserves : (normalizedStoppedPayoffFamily p F W hW stock T).PreservesTail
      μ p.rate (Dividends.perpetualExponent p)
        (Real.log (Dividends.perpetualBoundary p / p.strike)) (Real.log (stock / p.strike)))
    (i : BoundedStoppingRule F T)
    (hexit : ∀ᵐ ω ∂μ,
      (normalizedStoppedPayoffFamily p F W hW stock T).logSpot i ω =
        Real.log (Dividends.perpetualBoundary p / p.strike) ∨
      (i.time ω = T ∧ Real.log (Dividends.perpetualBoundary p / p.strike) ≤
        (normalizedStoppedPayoffFamily p F W hW stock T).logSpot i ω)) :
    0 ≤ Dividends.perpetualPut p stock - optimalStoppingPut p μ F W stock T ∧
      Dividends.perpetualPut p stock - optimalStoppingPut p μ F W stock T ≤
        p.strike * Real.exp (-p.rate * (T : ℝ)) := by
  let B := Dividends.perpetualBoundary p
  let d := Real.log (B / p.strike)
  let x := Real.log (stock / p.strike)
  have hB := Dividends.perpetualBoundary_pos p
  have hs₀ := hB.trans hs
  have hK := p.strike_pos
  have hratio : 0 < B / p.strike := div_pos hB hK
  have hd : d < 0 := Real.log_neg hratio
    ((div_lt_one hK).2 (Dividends.perpetualBoundary_lt_strike p))
  have hjoin : Real.exp d = Dividends.perpetualExponent p / (1 + Dividends.perpetualExponent p) := by
    rw [show Real.exp d = B / p.strike from Real.exp_log hratio]
    change p.strike * (Dividends.perpetualExponent p / (1 + Dividends.perpetualExponent p)) /
      p.strike = _
    exact mul_div_cancel_left₀ _ hK.ne'
  have hvalue : Dividends.perpetualPut p stock =
      p.strike * perpetualTail (Dividends.perpetualExponent p) d x := by
    have hstrike : p.strike * (1 - Real.exp d) = p.strike - B := by
      dsimp only [d]
      rw [Real.exp_log hratio, mul_sub, mul_one, ← mul_div_assoc,
        mul_div_cancel_left₀ _ hK.ne']
    have hlog : x - d = Real.log (stock / B) := by
      dsimp only [x, d]
      rw [← Real.log_div (div_pos hs₀ hK).ne' hratio.ne', div_div_div_cancel_right₀ hK.ne']
    rw [Dividends.perpetualPut, ite_eq_right (not_le.mpr hs), perpetualTail, ← mul_assoc, hstrike, hlog]
    change (p.strike - B) * (stock / B) ^ (-Dividends.perpetualExponent p) =
      (p.strike - B) * Real.exp (-Dividends.perpetualExponent p * Real.log (stock / B))
    rw [Real.rpow_def_of_pos (div_pos hs₀ hB), mul_comm (Real.log (stock / B))]
  rw [hvalue]
  exact optimalStoppingPut_perpetualTail_gap p μ F W hW hs₀
    (Dividends.perpetualExponent_pos p) hd hjoin hpreserves i hexit

end AmericanPut.Stochastic
