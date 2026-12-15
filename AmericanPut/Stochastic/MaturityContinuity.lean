import AmericanPut.Stochastic.ExerciseSet
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Left limits of the stopping value and the exercise threshold -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]
  (p : Dividends.Parameters) (μ : Measure Ω) [IsProbabilityMeasure μ]
  (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ)

/-- A payoff level strictly below the value at a positive maturity is already
strictly exceeded at a shorter maturity. -/
theorem exists_lt_maturity_of_lt_optimalStoppingPut
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ)
    {T : ℝ≥0} (hT : 0 < T) {stock : ℝ} (hs : 0 ≤ stock)
    {level : ℝ} (hlevel : level < optimalStoppingPut p μ F W stock T) :
    ∃ t < T, level < optimalStoppingPut p μ F W stock t := by
  rcases exists_lt_of_lt_csSup (stoppingValues_nonempty p μ F W stock T) hlevel with
    ⟨_, ⟨τ, hτ, hτT, rfl⟩, hp⟩
  let t (n : ℕ) : ℝ≥0 := T - T / ((n : ℝ≥0) + 1)
  have ht (n : ℕ) : t n < T := tsub_lt_self hT (div_pos hT (by positivity))
  have htlim : Tendsto t atTop (𝓝 T) := by
    have hInv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    apply NNReal.tendsto_coe.mp
    have hn (n : ℕ) : T / ((n : ℝ≥0) + 1) ≤ T :=
      div_le_self (zero_le : (0 : ℝ≥0) ≤ T) (le_add_of_nonneg_left zero_le)
    have hsub : Tendsto (fun n : ℕ ↦ (T : ℝ) - (T : ℝ) * ((n : ℝ) + 1)⁻¹)
        atTop (𝓝 (T : ℝ)) := by
      simpa only [mul_zero, sub_zero] using
        (tendsto_const_nhds (x := (T : ℝ))).sub (hInv.const_mul (T : ℝ))
    apply hsub.congr
    intro n
    rw [show t n = T - T / ((n : ℝ≥0) + 1) from rfl, NNReal.coe_sub (hn n),
      NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, div_eq_mul_inv]
  let θ (n : ℕ) (ω : Ω) := min (τ ω) (t n)
  have hθ (n : ℕ) : IsStoppingTime F (fun ω ↦ (θ n ω : WithTop ℝ≥0)) := by
    simpa only [θ, WithTop.coe_min] using hτ.min_const (t n)
  have hθm (n : ℕ) : Measurable (θ n) := by
    simpa only [WithTop.untopD_coe] using (hθ n).measurable'.untopD (0 : ℝ≥0)
  have hpay : Tendsto (fun n ↦ ∫ ω, discountedPutPayoff p W stock (θ n) ω ∂μ) atTop
      (𝓝 (∫ ω, discountedPutPayoff p W stock τ ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ p.strike)
      (fun n ↦ (integrable_discountedPutPayoff_of_measurable_time p μ W hWm hs
        (hθm n)).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall (norm_discountedPutPayoff_le_strike p W hs (θ n))) ?_
    filter_upwards [hW.cont] with ω hω
    have hstop : Tendsto (fun n ↦ θ n ω) atTop (𝓝 (τ ω)) := by
      simpa only [min_eq_left (hτT ω)] using
        (tendsto_const_nhds (x := τ ω)).min htlim
    have hcont : Continuous (fun t : ℝ≥0 ↦ discountedPutPayoff p W stock (fun _ ↦ t) ω) := by
      unfold discountedPutPayoff stockProcess
      fun_prop
    exact hcont.continuousAt.tendsto.comp hstop
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hpay).1 level hp).exists
  refine ⟨t n, ht n, hn.trans_le (le_csSup (stoppingValues_bddAbove p μ F W hs (t n)) ?_)⟩
  exact ⟨θ n, hθ n, fun _ ↦ min_le_right _ _, rfl⟩

/-- The stopping value is left-continuous in maturity. -/
theorem continuousWithinAt_optimalStoppingPut_left
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ)
    {T : ℝ≥0} (hT : 0 < T) {stock : ℝ} (hs : 0 ≤ stock) :
    ContinuousWithinAt (optimalStoppingPut p μ F W stock) (Iic T) T := by
  apply tendsto_order.mpr
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨t, ht, hV⟩ := exists_lt_maturity_of_lt_optimalStoppingPut p μ F W hWm hW hT hs ha
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with u hu
    exact hV.trans_le (optimalStoppingPut_mono p μ F W hs (show t < u from hu).le)
  · filter_upwards [self_mem_nhdsWithin (s := Iic T) (a := T)] with u hu
    exact (optimalStoppingPut_mono p μ F W hs hu).trans_lt ha

/-- The stopping value is continuous in maturity. The upper bound compares nearly
optimal stopping strategies with the same strategies capped at the limiting maturity. -/
theorem continuous_optimalStoppingPut
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ)
    {stock : ℝ} (hs : 0 ≤ stock) :
    Continuous (optimalStoppingPut p μ F W stock) := by
  rw [continuous_iff_continuousAt]
  intro T
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro u hu
  let V := optimalStoppingPut p μ F W stock
  let payoff (τ : Ω → ℝ≥0) := discountedPutPayoff p W stock τ
  let ε (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hchoices (n : ℕ) : ∃ τ : Ω → ℝ≥0,
      IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (∀ ω, τ ω ≤ u n) ∧
        V (u n) - ε n < ∫ ω, payoff τ ω ∂μ := by
    have he : 0 < ε n := by dsimp [ε]; positivity
    obtain ⟨_, ⟨τ, hτ, hle, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
      (stoppingValues_nonempty p μ F W stock (u n)) (sub_lt_self (V (u n)) he)
    exact ⟨τ, hτ, hle, hlt⟩
  choose τ hτ hτle hτnear using hchoices
  let θ (n : ℕ) (ω : Ω) := min (τ n ω) T
  have hθ (n : ℕ) : IsStoppingTime F (fun ω ↦ (θ n ω : WithTop ℝ≥0)) := by
    simpa only [θ, WithTop.coe_min] using (hτ n).min_const T
  have hI {ρ : Ω → ℝ≥0} (hρ : IsStoppingTime F (fun ω ↦ (ρ ω : WithTop ℝ≥0))) :
      Integrable (payoff ρ) μ :=
    integrable_discountedPutPayoff_of_measurable_time p μ W hWm hs
      (by simpa only [WithTop.untopD_coe] using hρ.measurable'.untopD (0 : ℝ≥0))
  let E (n : ℕ) (ω : Ω) := payoff (τ n) ω - payoff (θ n) ω
  have hElim : Tendsto (fun n ↦ ∫ ω, E n ω ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ p.strike + p.strike)
      (fun n ↦ ((hI (hτ n)).sub (hI (hθ n))).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall fun ω ↦ (norm_sub_le _ _).trans
        (add_le_add (norm_discountedPutPayoff_le_strike p W hs (τ n) ω)
          (norm_discountedPutPayoff_le_strike p W hs (θ n) ω))) ?_
    filter_upwards [hW.cont] with ω hw
    let f (t : ℝ≥0) := payoff (fun _ ↦ t) ω
    have hf : Continuous f := by
      unfold f payoff discountedPutPayoff stockProcess
      fun_prop
    have harg : Tendsto (fun n ↦ max (τ n ω) T) atTop (𝓝 T) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [max_self] using hu.max (tendsto_const_nhds (x := T)))
        (fun _ ↦ le_max_right _ _) (fun n ↦ max_le_max_right T (hτle n ω))
    have heq (n : ℕ) : f (max (τ n ω) T) - f T = E n ω := by
      change f (max (τ n ω) T) - f T = f (τ n ω) - f (min (τ n ω) T)
      rcases le_total (τ n ω) T with h | h
      · rw [max_eq_right h, min_eq_left h, sub_self, sub_self]
      · rw [max_eq_left h, min_eq_right h]
    simpa only [sub_self] using (((hf.continuousAt.tendsto.comp harg).sub
      (tendsto_const_nhds (x := f T))).congr heq)
  have hupper (n : ℕ) : V (u n) ≤ V T + (∫ ω, E n ω ∂μ) + ε n := by
    have hcap : (∫ ω, payoff (θ n) ω ∂μ) ≤ V T :=
      le_csSup (stoppingValues_bddAbove p μ F W hs T)
        ⟨θ n, hθ n, fun ω ↦ min_le_right (τ n ω) T, rfl⟩
    have he : (∫ ω, E n ω ∂μ) = (∫ ω, payoff (τ n) ω ∂μ) - ∫ ω, payoff (θ n) ω ∂μ :=
      integral_sub (hI (hτ n)) (hI (hθ n))
    linarith [hτnear n]
  have hlower : Tendsto (fun n ↦ V (min (u n) T)) atTop (𝓝 (V T)) := by
    rcases eq_or_ne T 0 with h₀ | h₀
    · have hmin (n : ℕ) : min (u n) 0 = 0 := min_eq_right zero_le
      simpa only [h₀, hmin] using
        (tendsto_const_nhds (x := V 0) : Tendsto (fun _ : ℕ ↦ V 0) atTop (𝓝 (V 0)))
    · have hm : Tendsto (fun n ↦ min (u n) T) atTop (𝓝[Iic T] T) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa only [min_self] using hu.min (tendsto_const_nhds (x := T)),
            Eventually.of_forall fun n ↦ min_le_right (u n) T⟩
      exact (continuousWithinAt_optimalStoppingPut_left p μ F W hWm hW
        (pos_iff_ne_zero.mpr h₀) hs).tendsto.comp hm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower
    (by simpa only [add_zero] using ((tendsto_const_nhds (x := V T)).add hElim).add hε)
    (fun n ↦ optimalStoppingPut_mono p μ F W hs (min_le_left (u n) T)) hupper

/-- The optimal exercise threshold is left-continuous at positive maturities. -/
theorem continuousWithinAt_optimalStoppingBoundary_left
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ)
    {T : ℝ≥0} (hT : 0 < T) :
    ContinuousWithinAt (optimalStoppingBoundary p μ F W) (Iic T) T := by
  apply tendsto_order.mpr
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin (s := Iic T) (a := T)] with u hu
    exact ha.trans_le (optimalStoppingBoundary_antitone p μ F W hW hu)
  · have ha₀ : 0 ≤ a := (optimalStoppingBoundary_mem_contact p μ F W hWm hW T).1.1.trans ha.le
    by_cases hK : a ≤ p.strike
    · have hstrict : p.strike - a < optimalStoppingPut p μ F W a T := by
        have hlow := (le_max_left _ _).trans (payoff_le_optimalStoppingPut p μ F W hW ha₀ T)
        refine lt_of_le_of_ne hlow fun heq ↦ ha.not_ge ?_
        unfold optimalStoppingBoundary
        exact le_csSup ⟨p.strike, fun _ h ↦ h.1.2⟩ ⟨⟨ha₀, hK⟩, heq.symm⟩
      obtain ⟨t, ht, hV⟩ :=
        exists_lt_maturity_of_lt_optimalStoppingPut p μ F W hWm hW hT ha₀ hstrict
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with u hu
      by_contra! hb
      have heq := optimalStoppingPut_eq_exercisePayoff p μ F W hWm hW ha₀ hb
      exact ((hV.trans_le (optimalStoppingPut_mono p μ F W ha₀ (show t < u from hu).le)).ne) heq.symm
    · exact Eventually.of_forall fun u ↦
        (optimalStoppingBoundary_mem_contact p μ F W hWm hW u).1.2.trans_lt (lt_of_not_ge hK)

end AmericanPut.Stochastic
