import AmericanPut.Stochastic.ExerciseRate
import Mathlib.Analysis.Convex.Continuous

/-! # The exercise region of the Brownian stopping value -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- The absolute discounted payoff is bounded by the strike. -/
theorem norm_discountedPutPayoff_le_strike (p : Dividends.Parameters) (W : ℝ≥0 → Ω → ℝ)
    {stock : ℝ} (hstock : 0 ≤ stock) (τ : Ω → ℝ≥0) (ω : Ω) :
    ‖discountedPutPayoff p W stock τ ω‖ ≤ p.strike := by
  have hd : Real.exp (-p.rate * (τ ω : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.rate_pos.le) (τ ω).2)
  have hp : max (p.strike - stockProcess p W stock (τ ω) ω) 0 ≤ p.strike :=
    max_le (sub_le_self _ (mul_nonneg hstock (Real.exp_nonneg _))) p.strike_pos.le
  unfold discountedPutPayoff
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (le_max_right _ _))]
  exact (mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)).trans
    (mul_le_of_le_one_left p.strike_pos.le hd)

/-- An admissible discounted put payoff is integrable at every nonnegative spot. -/
theorem integrable_discountedPutPayoff_of_measurable_time (p : Dividends.Parameters)
    (μ : Measure Ω) [IsFiniteMeasure μ] (W : ℝ≥0 → Ω → ℝ) (hW : Measurable W.uncurry)
    {stock : ℝ} (hstock : 0 ≤ stock) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Integrable (discountedPutPayoff p W stock τ) μ := by
  have hT : Measurable (fun ω ↦ (τ ω : ℝ)) := NNReal.continuous_coe.measurable.comp hτ
  have hWt : Measurable (fun ω ↦ W (τ ω) ω) := hW.comp (hτ.prodMk measurable_id)
  have hS : Measurable (fun ω ↦ stockProcess p W stock (τ ω) ω) := by
    unfold stockProcess
    fun_prop
  have hD : Measurable (discountedPutPayoff p W stock τ) := by
    unfold discountedPutPayoff
    fun_prop
  exact (integrable_const p.strike).mono' hD.aestronglyMeasurable
    (Eventually.of_forall (norm_discountedPutPayoff_le_strike p W hstock τ))

omit [MeasurableSpace Ω] in
private theorem discountedPutPayoff_affine_le (p : Dividends.Parameters) (W : ℝ≥0 → Ω → ℝ)
    (τ : Ω → ℝ≥0) (ω : Ω) (x y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    discountedPutPayoff p W (a * x + b * y) τ ω ≤
      a * discountedPutPayoff p W x τ ω + b * discountedPutPayoff p W y τ ω := by
  let D := Real.exp (-p.rate * (τ ω : ℝ))
  let S := Real.exp (Dividends.drift p * (τ ω : ℝ) + p.volatility * W (τ ω) ω)
  change D * max (p.strike - (a * x + b * y) * S) 0 ≤
    a * (D * max (p.strike - x * S) 0) + b * (D * max (p.strike - y * S) 0)
  rw [mul_left_comm a, mul_left_comm b, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply max_le _ (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  calc
    _ = a * (p.strike - x * S) + b * (p.strike - y * S) := by
      linear_combination -p.strike * hab
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)

variable (p : Dividends.Parameters) (μ : Measure Ω) [IsProbabilityMeasure μ]
  (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ)

/-- Supremizing the convex stopped payoffs preserves convexity in the initial spot. -/
theorem convexOn_optimalStoppingPut (hW : Measurable W.uncurry) (T : ℝ≥0) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun stock ↦ optimalStoppingPut p μ F W stock T) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  apply csSup_le (stoppingValues_nonempty p μ F W (a * x + b * y) T)
  rintro r ⟨τ, hτ, hT, rfl⟩
  have hτm : Measurable τ :=
    by simpa only [WithTop.untopD_coe] using hτ.measurable'.untopD (0 : ℝ≥0)
  let f (s : ℝ) := discountedPutPayoff p W s τ
  have hfi (s : ℝ) (hs : 0 ≤ s) : Integrable (f s) μ :=
    integrable_discountedPutPayoff_of_measurable_time p μ W hW hs hτm
  have hv (s : ℝ) (hs : 0 ≤ s) : (∫ ω, f s ω ∂μ) ≤ optimalStoppingPut p μ F W s T :=
    le_csSup (stoppingValues_bddAbove p μ F W hs T) ⟨τ, hτ, hT, rfl⟩
  calc
    _ ≤ ∫ ω, a * f x ω + b * f y ω ∂μ := integral_mono
      (hfi _ (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)))
      (((hfi x hx).const_mul a).add ((hfi y hy).const_mul b))
      (discountedPutPayoff_affine_le p W τ · x y ha hb hab)
    _ = a * (∫ ω, f x ω ∂μ) + b * (∫ ω, f y ω ∂μ) := by
      rw [integral_add ((hfi x hx).const_mul a) ((hfi y hy).const_mul b), integral_const_mul,
        integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hv x hx) ha)
      (mul_le_mul_of_nonneg_left (hv y hy) hb)

/-- The Brownian stopping value is continuous in nonnegative spot, including zero. -/
theorem continuousOn_optimalStoppingPut (hWm : Measurable W.uncurry)
    (hW : IsBrownianReal W μ) (T : ℝ≥0) :
    ContinuousOn (fun stock ↦ optimalStoppingPut p μ F W stock T) (Ici 0) := by
  apply (convexOn_optimalStoppingPut p μ F W hWm T).continuousOn_Ici
  rw [ContinuousWithinAt, optimalStoppingPut_at_zero_spot p μ F W hW T]
  have hl : Tendsto (fun stock : ℝ ↦ p.strike - stock) (𝓝[Ici 0] 0) (𝓝 p.strike) := by
    have hc : Continuous (fun stock : ℝ ↦ p.strike - stock) := continuous_const.sub continuous_id
    simpa only [sub_zero] using (hc.continuousAt.continuousWithinAt.tendsto
      (x := (0 : ℝ)) (s := Ici 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ici 0)] with x hx
    exact (le_max_left _ _).trans (payoff_le_optimalStoppingPut p μ F W hW hx T)
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ici 0)] with x hx
    exact optimalStoppingPut_le_strike p μ F W hx T

/-- The supremum of the contact set attains contact. -/
theorem optimalStoppingBoundary_mem_contact (hWm : Measurable W.uncurry)
    (hW : IsBrownianReal W μ) (T : ℝ≥0) :
    let b := optimalStoppingBoundary p μ F W T
    b ∈ Icc 0 p.strike ∧ optimalStoppingPut p μ F W b T = p.strike - b := by
  let C := {s ∈ Icc (0 : ℝ) p.strike | optimalStoppingPut p μ F W s T = p.strike - s}
  have hc : Continuous (fun stock ↦ optimalStoppingPut p μ F W (max stock 0) T) :=
    (continuousOn_optimalStoppingPut p μ F W hWm hW T).comp_continuous
      (continuous_id.max continuous_const) (fun _ ↦ mem_Ici.mpr (le_max_right _ _))
  have hClosed : IsClosed C := by
    have he : C = Icc (0 : ℝ) p.strike ∩
        {s : ℝ | optimalStoppingPut p μ F W (max s 0) T = p.strike - s} := by
      ext s
      constructor
      · intro hs
        exact ⟨hs.1, by simpa only [mem_ofPred_eq, max_eq_left hs.1.1] using hs.2⟩
      · intro hs
        exact ⟨hs.1, by simpa only [mem_ofPred_eq, max_eq_left hs.1.1] using hs.2⟩
    rw [he]
    exact isClosed_Icc.inter (isClosed_eq hc (continuous_const.sub continuous_id))
  have h0 : 0 ∈ C := ⟨⟨le_rfl, p.strike_pos.le⟩, by
    rw [optimalStoppingPut_at_zero_spot p μ F W hW T, sub_zero]⟩
  have hBd : BddAbove C := ⟨p.strike, fun _ hs ↦ hs.1.2⟩
  exact hClosed.csSup_mem ⟨0, h0⟩ hBd

/-- Every nonnegative stock at or below the contact threshold has intrinsic value. -/
theorem optimalStoppingPut_eq_exercisePayoff (hWm : Measurable W.uncurry)
    (hW : IsBrownianReal W μ) {T : ℝ≥0} {stock : ℝ} (hs : 0 ≤ stock)
    (hB : stock ≤ optimalStoppingBoundary p μ F W T) :
    optimalStoppingPut p μ F W stock T = p.strike - stock := by
  let B := optimalStoppingBoundary p μ F W T
  obtain ⟨hBk, hBeq⟩ := optimalStoppingBoundary_mem_contact p μ F W hWm hW T
  change optimalStoppingPut p μ F W B T = p.strike - B at hBeq
  refine le_antisymm ?_ ((le_max_left _ _).trans (payoff_le_optimalStoppingPut p μ F W hW hs T))
  rcases hBk.1.eq_or_lt with h0 | h0
  · have hs' : stock = 0 := le_antisymm (hB.trans_eq h0.symm) hs
    rw [hs', optimalStoppingPut_at_zero_spot p μ F W hW T, sub_zero]
  · let weight := stock / B
    have hweight : 0 ≤ weight := div_nonneg hs h0.le
    have hweight₁ : weight ≤ 1 := (div_le_one h0).2 hB
    have hweightB : weight * B = stock := div_mul_cancel₀ _ h0.ne'
    have hconv := (convexOn_optimalStoppingPut p μ F W hWm T).2 (x := 0) (y := B)
      (mem_Ici.mpr le_rfl) hBk.1 (sub_nonneg.mpr hweight₁) hweight (sub_add_cancel (1 : ℝ) weight)
    simp only [smul_eq_mul, mul_zero, zero_add, hweightB,
      optimalStoppingPut_at_zero_spot p μ F W hW T, hBeq] at hconv
    calc
      _ ≤ (1 - weight) * p.strike + weight * (p.strike - B) := hconv
      _ = _ := by linear_combination -hweightB

/-- At positive maturity the value strictly exceeds immediate exercise above the threshold. -/
theorem payoff_lt_optimalStoppingPut_of_boundary_lt (hW : IsBrownianReal W μ)
    {T : ℝ≥0} (hT : 0 < T) {stock : ℝ} (hs : 0 < stock)
    (hB : optimalStoppingBoundary p μ F W T < stock) :
    max (p.strike - stock) 0 < optimalStoppingPut p μ F W stock T := by
  rcases le_or_gt stock p.strike with hk | hk
  · have hlo := payoff_le_optimalStoppingPut p μ F W hW hs.le T
    rw [max_eq_left (sub_nonneg.mpr hk)]
    rw [max_eq_left (sub_nonneg.mpr hk)] at hlo
    refine lt_of_le_of_ne hlo fun he ↦ hB.not_ge ?_
    unfold optimalStoppingBoundary
    exact le_csSup ⟨p.strike, fun _ h ↦ h.1.2⟩ ⟨⟨hs.le, hk⟩, he.symm⟩
  · rw [max_eq_right (sub_nonpos.mpr hk.le)]
    exact optimalStoppingPut_pos p μ F W hW.toIsPreBrownianReal hs hT

end AmericanPut.Stochastic
