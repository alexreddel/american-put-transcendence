import AmericanPut.Stochastic.PerpetualBridge
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Martingale.OptionalSampling

/-! # Sampling nonnegative-time martingales at finite stopping rules -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def gridCeil (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (⌈(n + 1 : ℝ) * (t : ℝ)⌉₊ : ℝ≥0) / (n + 1)

private theorem gridCeil_coe (n : ℕ) (t : ℝ≥0) :
    (gridCeil n t : ℝ) = (⌈(n + 1 : ℝ) * (t : ℝ)⌉₊ : ℝ) / (n + 1) := by
  simp [gridCeil]

private theorem le_gridCeil (n : ℕ) (t : ℝ≥0) : t ≤ gridCeil n t := by
  change (t : ℝ) ≤ (gridCeil n t : ℝ)
  rw [gridCeil_coe, le_div_iff₀ (by positivity : (0 : ℝ) < n + 1), mul_comm]
  exact Nat.le_ceil _

private theorem gridCeil_lt (n : ℕ) (t : ℝ≥0) :
    (gridCeil n t : ℝ) < (t : ℝ) + (n + 1 : ℝ)⁻¹ := by
  have hp : (0 : ℝ) < n + 1 := by positivity
  rw [gridCeil_coe, div_lt_iff₀ hp, add_mul (t : ℝ), inv_mul_cancel₀ hp.ne', mul_comm (t : ℝ)]
  exact Nat.ceil_lt_add_one (mul_nonneg hp.le t.2)

private theorem tendsto_gridCeil (t : ℝ≥0) : Tendsto (fun n ↦ gridCeil n t) atTop (𝓝 t) := by
  have hzero : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop))
  apply NNReal.tendsto_coe.mp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using tendsto_const_nhds.add hzero)
    (fun n ↦ le_gridCeil n t) (fun n ↦ (gridCeil_lt n t).le)

private theorem isStoppingTime_gridCeil {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0))) (n : ℕ) :
    IsStoppingTime F (fun ω ↦ (gridCeil n (τ ω) : WithTop ℝ≥0)) := by
  intro t
  let s : ℝ≥0 := (⌊(n + 1 : ℝ) * (t : ℝ)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1)
  have hp : (0 : ℝ) < n + 1 := by positivity
  have hs : s ≤ t := by
    change (s : ℝ) ≤ (t : ℝ)
    simp only [s, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
    rw [div_le_iff₀ hp, mul_comm (t : ℝ)]
    exact Nat.floor_le (mul_nonneg hp.le t.2)
  convert F.mono hs _ (hτ s) using 1
  ext ω
  simp only [mem_ofPred_eq, WithTop.coe_le_coe]
  change (gridCeil n (τ ω) : ℝ) ≤ (t : ℝ) ↔ (τ ω : ℝ) ≤ (s : ℝ)
  simp only [s, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
  rw [gridCeil_coe, div_le_iff₀ hp, mul_comm (t : ℝ), le_div_iff₀ hp, mul_comm (τ ω : ℝ)]
  exact (Nat.le_floor_iff (mul_nonneg hp.le t.2)).symm.trans Nat.ceil_le

omit [MeasurableSpace Ω] in
private theorem countable_range_gridCeil (n : ℕ) (τ : Ω → ℝ≥0) :
    (range (fun ω ↦ (gridCeil n (τ ω) : WithTop ℝ≥0))).Countable := by
  refine (countable_range (fun k : ℕ ↦ (((k : ℝ≥0) / ((n : ℝ≥0) + 1) : ℝ≥0) :
    WithTop ℝ≥0))).mono ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨⌈(n + 1 : ℝ) * (τ ω : ℝ)⌉₊, rfl⟩

/-- Round a bounded stopping rule up to a discrete clock to apply Mathlib optional sampling. -/
theorem exists_countable_stopping_approx {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {T : ℝ≥0} (i : BoundedStoppingRule F T) :
    ∃ approximants : ℕ → BoundedStoppingRule F (T + 1),
      (∀ n, (range (fun ω ↦ ((approximants n).time ω : WithTop ℝ≥0))).Countable) ∧
      ∀ ω, Tendsto (fun n ↦ (approximants n).time ω) atTop (𝓝 (i.time ω)) := by
  refine ⟨fun n ↦ ⟨fun ω ↦ gridCeil n (i.time ω), isStoppingTime_gridCeil i.isStoppingTime n,
      fun ω ↦ ?_⟩, fun n ↦ countable_range_gridCeil n i.time, fun ω ↦ tendsto_gridCeil _⟩
  change (gridCeil n (i.time ω) : ℝ) ≤ ((T + 1 : ℝ≥0) : ℝ)
  rw [NNReal.coe_add, NNReal.coe_one]
  have hn : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (le_add_of_nonneg_left (Nat.cast_nonneg n))
  exact (gridCeil_lt n (i.time ω)).le.trans (add_le_add (i.le_horizon ω) hn)

private theorem martingale_at_countable_rule_ae_eq {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F μ) {T : ℝ≥0} (i : BoundedStoppingRule F T)
    (hcount : (range (fun ω ↦ ((i.time ω) : WithTop ℝ≥0))).Countable) :
    (fun ω ↦ M (i.time ω) ω) =ᵐ[μ] μ[M T | i.isStoppingTime.measurableSpace] := by
  have hi := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range i.isStoppingTime
    (fun ω ↦ WithTop.coe_le_coe.mpr (i.le_horizon ω)) hcount
  filter_upwards [hi] with ω hω
  rw [stoppedValue, WithTop.untopA_eq_untop WithTop.coe_ne_top] at hω
  exact hω

/-- Bounded optional sampling for a martingale with almost surely continuous paths. -/
theorem integral_martingale_at_rule {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F μ) (hcont : ∀ᵐ ω ∂μ, Continuous (M · ω))
    {T : ℝ≥0} (i : BoundedStoppingRule F T) :
    Integrable (fun ω ↦ M (i.time ω) ω) μ ∧
    (∫ ω, M (i.time ω) ω ∂μ) = ∫ ω, M 0 ω ∂μ := by
  obtain ⟨j, hcount, ht⟩ := exists_countable_stopping_approx i
  let m (n : ℕ) := (j n).isStoppingTime.measurableSpace
  let C (n : ℕ) := μ[M (T + 1) | m n]
  let L (ω : Ω) := M (i.time ω) ω
  have hm (n : ℕ) : m n ≤ ‹MeasurableSpace Ω› := (j n).isStoppingTime.measurableSpace_le
  have heq (n : ℕ) : (fun ω ↦ M ((j n).time ω) ω) =ᵐ[μ] C n :=
    martingale_at_countable_rule_ae_eq hM (j n) (hcount n)
  have hconv : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ C n ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hcont, ae_all_iff.mpr heq] with ω hω hj
    exact (hω.continuousAt.tendsto.comp (ht ω)).congr hj
  have hUI : UniformIntegrable C 1 μ := (hM.integrable (T + 1)).uniformIntegrable_condExp hm
  have hL := hUI.integrable_of_ae_tendsto hconv
  have hLp := tendsto_Lp_finite_of_tendsto_ae (μ := μ) le_rfl ENNReal.one_ne_top
    (fun n ↦ integrable_condExp.aestronglyMeasurable (f := C n))
    (memLp_one_iff_integrable.mpr hL) hUI.unifIntegrable hconv
  have hlim := tendsto_integral_of_L1' L
    (Filter.Eventually.of_forall fun n ↦ (integrable_condExp : Integrable (C n) μ)) hLp
  have hconst (n : ℕ) : (∫ ω, C n ω ∂μ) = ∫ ω, M 0 ω ∂μ := by
    rw [show (∫ ω, C n ω ∂μ) = ∫ ω, M (T + 1) ω ∂μ from integral_condExp (hm n),
      ← integral_condExp (F.le 0)]
    exact integral_congr_ae (hM.condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ T + 1))
  exact ⟨hL, tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hconst n).symm)⟩

end AmericanPut.Stochastic
