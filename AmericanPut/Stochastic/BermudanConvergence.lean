import AmericanPut.Stochastic.Bermudan
import AmericanPut.Stochastic.MaturityContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Convergence from grid exercise to continuous exercise -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

/-- A stopping rule on a positive grid remains a stopping rule in continuous time. -/
theorem isStoppingTime_of_grid {δ : ℝ≥0} (hδ : 0 < δ) {σ : Ω → ℕ}
    (hσ : IsStoppingTime (gridFiltration F δ) (fun ω ↦ (σ ω : WithTop ℕ))) :
    IsStoppingTime F (fun ω ↦ (gridDate δ (σ ω) : WithTop ℝ≥0)) := by
  intro t
  let n := ⌊t / δ⌋₊
  have hn : gridDate δ n ≤ t := (le_div_iff₀ hδ).mp (Nat.floor_le zero_le)
  convert F.mono hn _ (hσ n) using 1
  ext ω
  change ((gridDate δ (σ ω) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)) ↔
    ((σ ω : WithTop ℕ) ≤ (n : WithTop ℕ))
  exact WithTop.coe_le_coe.trans ((le_div_iff₀ hδ).symm.trans
    ((Nat.le_floor_iff zero_le).symm.trans WithTop.coe_le_coe.symm))

/-- Rounding a continuous stopping rule up to the next positive grid date gives
an admissible grid stopping index. -/
theorem isStoppingTime_gridIndex {δ : ℝ≥0} (hδ : 0 < δ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    IsStoppingTime (gridFiltration F δ) (fun ω ↦ (⌈τ ω / δ⌉₊ : WithTop ℕ)) := by
  intro n
  change MeasurableSet[F (gridDate δ n)] {ω | (⌈τ ω / δ⌉₊ : WithTop ℕ) ≤ n}
  convert hτ (gridDate δ n) using 1
  ext ω
  change ((⌈τ ω / δ⌉₊ : WithTop ℕ) ≤ (n : WithTop ℕ)) ↔
    ((τ ω : WithTop ℝ≥0) ≤ (gridDate δ n : WithTop ℝ≥0))
  exact WithTop.coe_le_coe.trans
    (Nat.ceil_le.trans ((div_le_iff₀ hδ).trans WithTop.coe_le_coe.symm))

private theorem gridDate_ceil_bounds {δ : ℝ≥0} (hδ : 0 < δ) (t : ℝ≥0) :
    t ≤ gridDate δ ⌈t / δ⌉₊ ∧ gridDate δ ⌈t / δ⌉₊ ≤ t + δ := by
  have hlo := (div_le_iff₀ hδ).mp (Nat.le_ceil (t / δ))
  have hhi := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
    (zero_le : (0 : ℝ≥0) ≤ t / δ)).le hδ.le
  rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at hhi
  exact ⟨hlo, hhi⟩

/-- Restricting the allowed exercise dates can only decrease the stopping value. -/
theorem bermudanPrice_le_optimalStoppingPut (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ)
    (hm : ∀ t, StronglyMeasurable (W t)) {stock : ℝ} (hs : 0 ≤ stock)
    {δ : ℝ≥0} (hδ : 0 < δ) (N : ℕ) :
    bermudanPrice p δ N stock ≤ optimalStoppingPut p μ (Filtration.natural W hm) W stock (gridDate δ N) := by
  obtain ⟨σ, hσ, hσN, heq⟩ :=
    (bermudanPrice_isGreatest_gridStoppingValues p μ W hW hm hs δ N).1
  exact le_csSup (stoppingValues_bddAbove p μ (Filtration.natural W hm) W hs (gridDate δ N))
    ⟨fun ω ↦ gridDate δ (σ ω), isStoppingTime_of_grid hδ hσ,
      fun ω ↦ gridDate_mono δ (hσN ω), heq⟩

/-- Exercise grids with vanishing mesh and converging maturities give the continuous-time
Brownian stopping value at the limiting positive maturity. -/
theorem tendsto_bermudanPrice_of_grid_horizons (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W μ)
    (hm : ∀ t, StronglyMeasurable (W t)) (hWm : Measurable W.uncurry)
    {stock : ℝ} (hs : 0 ≤ stock) {T : ℝ≥0} (hT : 0 < T) {δ : ℕ → ℝ≥0} {N : ℕ → ℕ}
    (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hNlim : Tendsto (fun n ↦ gridDate (δ n) (N n)) atTop (𝓝 T)) :
    Tendsto (fun n : ℕ ↦ bermudanPrice p (δ n) (N n) stock)
      atTop (𝓝 (optimalStoppingPut p μ (Filtration.natural W hm) W stock T)) := by
  let F := Filtration.natural W hm
  let P (n : ℕ) := bermudanPrice p (δ n) (N n) stock
  let Tn (n : ℕ) := gridDate (δ n) (N n)
  have hmax (n : ℕ) : IsGreatest (gridStoppingValues p μ F W stock (δ n) (N n)) (P n) :=
    bermudanPrice_isGreatest_gridStoppingValues p μ W hW.toIsPreBrownianReal hm hs (δ n) (N n)
  apply tendsto_order.mpr
  refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · obtain ⟨T₀, hT₀, hval⟩ := exists_lt_maturity_of_lt_optimalStoppingPut p μ F W hWm hW hT hs hl
    rcases exists_lt_of_lt_csSup (stoppingValues_nonempty p μ F W stock T₀) hval with
      ⟨_, ⟨τ, hτ, hτT, rfl⟩, hp⟩
    let σ (n : ℕ) (ω : Ω) := ⌈τ ω / δ n⌉₊
    let θ (n : ℕ) (ω : Ω) := gridDate (δ n) (σ n ω)
    have hσ (n : ℕ) : IsStoppingTime (gridFiltration F (δ n)) (fun ω ↦ (σ n ω : WithTop ℕ)) :=
      isStoppingTime_gridIndex (hδ n) hτ
    have hσN (n : ℕ) (ht : T₀ ≤ Tn n) (ω : Ω) : σ n ω ≤ N n := by
      apply Nat.ceil_le.mpr
      exact (div_le_iff₀ (hδ n)).mpr ((hτT ω).trans ht)
    have hθm (n : ℕ) : Measurable (θ n) := by
      simpa only [WithTop.untopD_coe] using
        (isStoppingTime_of_grid (hδ n) (hσ n)).measurable'.untopD (0 : ℝ≥0)
    have hpay : Tendsto (fun n ↦ ∫ ω, discountedPutPayoff p W stock (θ n) ω ∂μ) atTop
        (𝓝 (∫ ω, discountedPutPayoff p W stock τ ω ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ p.strike)
        (fun n ↦ (integrable_discountedPutPayoff_of_measurable_time p μ W hWm hs
          (hθm n)).aestronglyMeasurable) (integrable_const _)
        (fun n ↦ Eventually.of_forall (norm_discountedPutPayoff_le_strike p W hs (θ n))) ?_
      filter_upwards [hW.cont] with ω hω
      have hθlim : Tendsto (fun n ↦ θ n ω) atTop (𝓝 (τ ω)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [add_zero] using (tendsto_const_nhds (x := τ ω)).add hδlim)
          (fun n ↦ (gridDate_ceil_bounds (hδ n) (τ ω)).1)
          (fun n ↦ (gridDate_ceil_bounds (hδ n) (τ ω)).2)
      have hc : Continuous (fun t : ℝ≥0 ↦ discountedPutPayoff p W stock (fun _ ↦ t) ω) := by
        unfold discountedPutPayoff stockProcess
        fun_prop
      exact hc.continuousAt.tendsto.comp hθlim
    filter_upwards [(tendsto_order.mp hpay).1 l hp, (tendsto_order.mp hNlim).1 T₀ hT₀] with n hn ht
    exact hn.trans_le ((hmax n).2 ⟨σ n, hσ n, hσN n ht.le, rfl⟩)
  · have hcont := (continuous_optimalStoppingPut p μ F W hWm hW hs).continuousAt.tendsto.comp hNlim
    filter_upwards [(tendsto_order.mp hcont).2 l hl] with n hn
    exact (bermudanPrice_le_optimalStoppingPut p μ W hW.toIsPreBrownianReal hm hs (hδ n) (N n)).trans_lt hn

/-- With the maturity held fixed and divided into finer equal steps, Gaussian Bermudan prices
converge to the continuous-time Brownian stopping value. -/
theorem tendsto_bermudanPrice_optimalStoppingPut (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W μ)
    (hm : ∀ t, StronglyMeasurable (W t)) (hWm : Measurable W.uncurry)
    {stock : ℝ} (hs : 0 ≤ stock) {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun n : ℕ ↦ bermudanPrice p (T / ((n : ℝ≥0) + 1)) (n + 1) stock)
      atTop (𝓝 (optimalStoppingPut p μ (Filtration.natural W hm) W stock T)) := by
  let δ (n : ℕ) := T / ((n : ℝ≥0) + 1)
  have hδ (n : ℕ) : 0 < δ n := div_pos hT (by positivity)
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    apply NNReal.tendsto_coe.mp
    have hzero : Tendsto (fun n : ℕ ↦ (T : ℝ) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using hi.const_mul (T : ℝ)
    refine hzero.congr fun n ↦ ?_
    rw [show δ n = T / ((n : ℝ≥0) + 1) from rfl, NNReal.coe_div, NNReal.coe_add,
      NNReal.coe_natCast, NNReal.coe_one, div_eq_mul_inv]
  have hclock (n : ℕ) : gridDate (δ n) (n + 1) = T := by
    unfold gridDate δ
    push_cast
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (show (n : ℝ≥0) + 1 ≠ 0 by positivity)]
  exact tendsto_bermudanPrice_of_grid_horizons p μ W hW hm hWm hs hT hδ hδlim
    (tendsto_const_nhds.congr fun n ↦ (hclock n).symm)

end AmericanPut.Stochastic
