import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A continuity criterion for an exercise boundary

The argument is deterministic. Conjugating the continuation slice by an exponential removes
its first derivative. Strict convexity of the resulting slice then prevents continuation
from occupying a whole interval immediately after contact.
-/

namespace AmericanPut.Dividends

open Filter Set
open scoped Topology

private noncomputable def weightedSlice (β : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (β * x) * g x

private theorem weightedSlice_hasDerivAt {β x : ℝ} {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (weightedSlice β g)
      (Real.exp (β * x) * (deriv g x + β * g x)) x := by
  have hLinear : HasDerivAt (fun y : ℝ => β * y) β x := by
    simpa only [id, mul_one] using (hasDerivAt_id x).const_mul β
  have hExp : HasDerivAt (fun y : ℝ => Real.exp (β * y)) (Real.exp (β * x) * β) x :=
    (Real.hasDerivAt_exp (β * x)).comp x hLinear
  convert hExp.mul hg.hasDerivAt using 1 <;> first | rfl | ring

private theorem weightedSlice_deriv_hasDerivAt {β x : ℝ} {g : ℝ → ℝ} {T : Set ℝ}
    (hT : IsOpen T) (hx : x ∈ T)
    (hg : ∀ y ∈ T, DifferentiableAt ℝ g y)
    (hg' : DifferentiableAt ℝ (deriv g) x) :
    HasDerivAt (deriv (weightedSlice β g))
      (Real.exp (β * x) * (deriv (deriv g) x + 2 * β * deriv g x + β ^ 2 * g x)) x := by
  have hLinear : HasDerivAt (fun y : ℝ => β * y) β x := by
    simpa only [id, mul_one] using (hasDerivAt_id x).const_mul β
  have hExp : HasDerivAt (fun y : ℝ => Real.exp (β * y)) (Real.exp (β * x) * β) x :=
    (Real.hasDerivAt_exp (β * x)).comp x hLinear
  have hShape : (fun y => Real.exp (β * y) * (deriv g y + β * g y)) =ᶠ[𝓝 x]
      deriv (weightedSlice β g) := by
    filter_upwards [hT.mem_nhds hx] with y hy
    exact (weightedSlice_hasDerivAt (β := β) (hg y hy)).deriv.symm
  convert (hExp.mul (hg'.hasDerivAt.add ((hg x hx).hasDerivAt.const_mul β))).congr_of_eventuallyEq
    hShape.symm using 1
  simp only [Pi.add_apply]
  ring

private theorem midpoint_lower_bound {u : ℝ → ℝ} {c ρ γ : ℝ}
    (hρ : 0 < ρ) (hcont : ContinuousOn u (Icc (c - ρ) (c + ρ)))
    (hderiv : ∀ x ∈ Ioo (c - ρ) (c + ρ), DifferentiableAt ℝ u x)
    (hderiv2 : ∀ x ∈ Ioo (c - ρ) (c + ρ), DifferentiableAt ℝ (deriv u) x)
    (hcurv : ∀ x ∈ Ioo (c - ρ) (c + ρ), γ ≤ deriv (deriv u) x) :
    2 * u c + γ * ρ ^ 2 ≤ u (c - ρ) + u (c + ρ) := by
  let v (x : ℝ) := u x - (γ / 2) * x ^ 2
  have hv (x : ℝ) (hx : x ∈ Ioo (c - ρ) (c + ρ)) :
      HasDerivAt v (deriv u x - γ * x) x := by
    have hs : HasDerivAt (fun y : ℝ => (γ / 2) * y ^ 2) (γ * x) x := by
      convert ((hasDerivAt_id x).pow 2).const_mul (γ / 2) using 1
      · rfl
      · simp only [id]
        norm_num
        ring
    exact (hderiv x hx).hasDerivAt.sub hs
  have hv' (x : ℝ) (hx : x ∈ Ioo (c - ρ) (c + ρ)) :
      HasDerivAt (deriv v) (deriv (deriv u) x - γ) x := by
    have heq : (fun y => deriv u y - γ * y) =ᶠ[𝓝 x] deriv v := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hv y hy).deriv.symm
    have hh := (hderiv2 x hx).hasDerivAt.sub ((hasDerivAt_id x).const_mul γ)
    simpa only [id, mul_one] using hh.congr_of_eventuallyEq heq.symm
  have hC : ConvexOn ℝ (Icc (c - ρ) (c + ρ)) v := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    · exact hcont.sub (Continuous.continuousOn (by fun_prop))
    · rw [interior_Icc]
      exact fun x hx => (hv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => (hv' x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      have he : (deriv^[2] v) x = deriv (deriv v) x := rfl
      rw [he, (hv' x hx).deriv]
      exact sub_nonneg.mpr (hcurv x hx)
  have hab : c - ρ ≤ c + ρ := by linarith
  have hh := hC.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num :
      (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hh
  have hm : (1 / 2 : ℝ) * (c - ρ) + 1 / 2 * (c + ρ) = c := by ring
  rw [hm] at hh
  dsimp [v] at hh
  nlinarith [hh]

/-- A nonnegative continuation slice with uniformly positive forcing has a weighted
midpoint deficit bounded below by a positive constant. -/
theorem continuation_midpoint_bound {g : ℝ → ℝ} {α c ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ)
    (hcont : ContinuousOn g (Icc (c - ρ) (c + ρ)))
    (hnonneg : ∀ x ∈ Ioo (c - ρ) (c + ρ), 0 ≤ g x)
    (hderiv : ∀ x ∈ Ioo (c - ρ) (c + ρ), DifferentiableAt ℝ g x)
    (hderiv2 : ∀ x ∈ Ioo (c - ρ) (c + ρ), DifferentiableAt ℝ (deriv g) x)
    (hforcing : ∀ x ∈ Ioo (c - ρ) (c + ρ), δ ≤ deriv (deriv g) x + α * deriv g x) :
    2 * (Real.exp (α / 2 * c) * g c) +
        Real.exp (min (α / 2 * (c - ρ)) (α / 2 * (c + ρ))) * δ * ρ ^ 2 ≤
      Real.exp (α / 2 * (c - ρ)) * g (c - ρ) +
        Real.exp (α / 2 * (c + ρ)) * g (c + ρ) := by
  let β := α / 2
  let lo := min (β * (c - ρ)) (β * (c + ρ))
  apply midpoint_lower_bound (u := weightedSlice β g) (γ := Real.exp lo * δ) hρ
  · exact (Continuous.continuousOn (by fun_prop : Continuous fun x => Real.exp (β * x))).mul hcont
  · exact fun x hx => (weightedSlice_hasDerivAt (β := β) (hderiv x hx)).differentiableAt
  · intro x hx
    exact (weightedSlice_deriv_hasDerivAt (β := β) isOpen_Ioo hx hderiv (hderiv2 x hx)).differentiableAt
  · intro x hx
    rw [(weightedSlice_deriv_hasDerivAt (β := β) isOpen_Ioo hx hderiv (hderiv2 x hx)).deriv]
    have hlo : lo ≤ β * x := by
      by_cases hb : 0 ≤ β
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hx.1.le hb)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hx.2.le (le_of_not_ge hb))
    have hc : δ ≤ deriv (deriv g) x + 2 * β * deriv g x + β ^ 2 * g x := by
      have hβ : 2 * β = α := by dsimp [β]; ring
      rw [hβ]
      exact (hforcing x hx).trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg β) (hnonneg x hx)))
    exact mul_le_mul (Real.exp_le_exp.mpr hlo) hc hδ.le (Real.exp_nonneg _)

/-- The pricing PDE implies the spatial lower bound on a continuation slice when the
intrinsic premium is nonnegative and nondecreasing in time to maturity. -/
theorem continuation_forcing_of_pde {gap : ℝ → ℝ → ℝ} {α r source x t : ℝ}
    (hmono : Monotone (gap x)) (hgap : 0 ≤ gap x t) (hr : 0 ≤ r)
    (hPDE : deriv (gap x) t = deriv (deriv (fun y => gap y t)) x +
      α * deriv (fun y => gap y t) x - r * gap x t - source) :
    source ≤ deriv (deriv (fun y => gap y t)) x + α * deriv (fun y => gap y t) x := by
  linarith [hmono.deriv_nonneg (x := t), mul_nonneg hr hgap]

/-- A deterministic formulation of contact, maturity continuity, and the elliptic
inequality obtained by restricting a classical continuation PDE to a spatial slice.
Here `gap x t` is the value minus intrinsic payoff, `b t` is in the same spatial
coordinate as `x`, and `carry x` is the forcing on the continuation side. -/
structure ClassicalExerciseSlices (b : ℝ → ℝ) (gap : ℝ → ℝ → ℝ)
    (carry : ℝ → ℝ) (α : ℝ) : Prop where
  antitone_boundary : Antitone b
  continuous_carry : Continuous carry
  continuous_time : ∀ x, Continuous (gap x)
  continuous_space : ∀ t > 0, Continuous (fun x => gap x t)
  contact : ∀ {x t : ℝ}, 0 ≤ t → x ≤ b t → gap x t = 0
  continuation_positive : ∀ {x t : ℝ}, 0 < t → b t < x → 0 < gap x t
  differentiable : ∀ {x t : ℝ}, 0 < t → b t < x →
    DifferentiableAt ℝ (fun y => gap y t) x
  differentiable_deriv : ∀ {x t : ℝ}, 0 < t → b t < x →
    DifferentiableAt ℝ (deriv (fun y => gap y t)) x
  forcing : ∀ {x t : ℝ}, 0 < t → b t < x →
    carry x ≤ deriv (deriv (fun y => gap y t)) x + α * deriv (fun y => gap y t) x

namespace ClassicalExerciseSlices

variable {b : ℝ → ℝ} {gap : ℝ → ℝ → ℝ} {carry : ℝ → ℝ} {α : ℝ}

/-- An interval of contact with positive forcing cannot disappear in a downward jump.
This version also applies when `a = 0` and only the portion below `target` has positive forcing. -/
theorem le_rightLim (data : ClassicalExerciseSlices b gap carry α) {a target : ℝ}
    (ha : 0 ≤ a) (htarget : target ≤ b a) (hcarry : ∀ x < target, 0 < carry x) :
    target ≤ Function.rightLim b a := by
  by_contra! hjump
  obtain ⟨c, hlc, hcr⟩ := exists_between hjump
  let δ := carry c / 2
  have hδ : 0 < δ := div_pos (hcarry c hcr) (by norm_num)
  have hδc : δ < carry c := by dsimp [δ]; linarith [hcarry c hcr]
  have hNear : ∀ᶠ x in 𝓝 c, δ < carry x :=
    data.continuous_carry.continuousAt.tendsto (Ioi_mem_nhds hδc)
  obtain ⟨ε, hε, hf⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  let ρ := min ε (min (c - Function.rightLim b a) (target - c)) / 2
  have hρ : 0 < ρ :=
    div_pos (lt_min hε (lt_min (sub_pos.mpr hlc) (sub_pos.mpr hcr))) (by norm_num)
  have hρε : ρ < ε := by
    have hm : min ε (min (c - Function.rightLim b a) (target - c)) ≤ ε := min_le_left _ _
    dsimp [ρ]
    linarith
  have hρl : Function.rightLim b a < c - ρ := by
    have hm : min ε (min (c - Function.rightLim b a) (target - c)) ≤ c - Function.rightLim b a :=
      (min_le_right _ _).trans (min_le_left _ _)
    dsimp [ρ]
    linarith
  have hρr : c + ρ < target := by
    have hm : min ε (min (c - Function.rightLim b a) (target - c)) ≤ target - c :=
      (min_le_right _ _).trans (min_le_right _ _)
    dsimp [ρ]
    linarith
  have hleft : gap (c - ρ) a = 0 := data.contact ha (by linarith)
  have hright : gap (c + ρ) a = 0 := data.contact ha (hρr.le.trans htarget)
  have hforcing : ∀ x ∈ Ioo (c - ρ) (c + ρ), δ ≤ carry x := by
    intro x hx
    apply (hf x ?_).le
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let e (x : ℝ) := Real.exp (α / 2 * x)
  let lower := Real.exp (min (α / 2 * (c - ρ)) (α / 2 * (c + ρ))) * δ * ρ ^ 2
  have hpos : 0 < lower := by dsimp [lower]; positivity
  have hFuture : ∀ᶠ t in 𝓝[>] a, a < t := self_mem_nhdsWithin
  have hBounds : ∀ᶠ t in 𝓝[>] a, lower ≤ e (c - ρ) * gap (c - ρ) t + e (c + ρ) * gap (c + ρ) t := by
    filter_upwards [hFuture] with t ht
    have htpos := ha.trans_lt ht
    have hxcont : ∀ x ∈ Ioo (c - ρ) (c + ρ), b t < x := fun x hx =>
      (data.antitone_boundary.le_rightLim ht).trans_lt (hρl.trans hx.1)
    have hmid := continuation_midpoint_bound hρ hδ (data.continuous_space t htpos).continuousOn
      (fun x hx => (data.continuation_positive htpos (hxcont x hx)).le)
      (fun x hx => data.differentiable htpos (hxcont x hx))
      (fun x hx => data.differentiable_deriv htpos (hxcont x hx))
      (fun x hx => (hforcing x hx).trans (data.forcing htpos (hxcont x hx)))
    have hge : 0 ≤ e c * gap c t :=
      mul_nonneg (Real.exp_nonneg _) (data.continuation_positive htpos (hxcont c ⟨by linarith, by linarith⟩)).le
    change 2 * (e c * gap c t) + lower ≤ e (c - ρ) * gap (c - ρ) t + e (c + ρ) * gap (c + ρ) t at hmid
    linarith
  have hLimit : Tendsto (fun t => e (c - ρ) * gap (c - ρ) t + e (c + ρ) * gap (c + ρ) t)
      (𝓝[>] a) (𝓝 0) := by
    have hL : Tendsto (gap (c - ρ)) (𝓝[>] a) (𝓝 (gap (c - ρ) a)) :=
      (data.continuous_time _).continuousAt.continuousWithinAt
    have hR : Tendsto (gap (c + ρ)) (𝓝[>] a) (𝓝 (gap (c + ρ) a)) :=
      (data.continuous_time _).continuousAt.continuousWithinAt
    simpa only [hleft, hright, mul_zero, zero_add] using
      (hL.const_mul (e (c - ρ))).add (hR.const_mul (e (c + ρ)))
  exact hpos.not_ge (ge_of_tendsto hLimit hBounds)

/-- Continuity of the gap and strict positivity in continuation give left continuity
of the boundary at every positive maturity. -/
theorem leftLim_eq (data : ClassicalExerciseSlices b gap carry α) {a : ℝ} (ha : 0 < a) :
    Function.leftLim b a = b a := by
  refine le_antisymm ?_ (data.antitone_boundary.le_leftLim le_rfl)
  by_contra! hjump
  obtain ⟨x, hx1, hx2⟩ := exists_between hjump
  have hPast : ∀ᶠ t in 𝓝[<] a, t < a := self_mem_nhdsWithin
  have hPositive : ∀ᶠ t in 𝓝[<] a, 0 < t := (lt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  have hZero : (gap x) =ᶠ[𝓝[<] a] (fun _ => 0) := by
    filter_upwards [hPast, hPositive] with t ht htpos
    exact data.contact htpos.le (hx2.le.trans (data.antitone_boundary.leftLim_le ht))
  have hLim : Tendsto (gap x) (𝓝[<] a) (𝓝 (gap x a)) :=
    (data.continuous_time x).continuousAt.continuousWithinAt
  have hEq := tendsto_nhds_unique hLim ((Filter.tendsto_congr' hZero).2 tendsto_const_nhds)
  exact (data.continuation_positive ha hx1).ne' hEq

/-- At a positive maturity the boundary is continuous wherever carry is positive
strictly below the contact threshold. -/
theorem continuousAt_boundary (data : ClassicalExerciseSlices b gap carry α) {a : ℝ}
    (ha : 0 < a) (hcarry : ∀ x < b a, 0 < carry x) : ContinuousAt b a := by
  have hRight : Function.rightLim b a = b a :=
    le_antisymm (data.antitone_boundary.rightLim_le le_rfl) (data.le_rightLim ha.le le_rfl hcarry)
  exact data.antitone_boundary.continuousAt_iff_leftLim_eq_rightLim.2
    ((data.leftLim_eq ha).trans hRight.symm)

/-- The right limit at expiry is the positive-carry cutoff when the entire initial
contact set contains the cutoff and the positive-time boundary lies below it. -/
theorem tendsto_expiry_boundary (data : ClassicalExerciseSlices b gap carry α) {cap : ℝ}
    (hinitial : cap ≤ b 0) (hcap : ∀ t > 0, b t ≤ cap) (hcarry : ∀ x < cap, 0 < carry x) :
    Tendsto b (𝓝[>] 0) (𝓝 cap) := by
  have hLim := data.antitone_boundary.tendsto_rightLim (0 : ℝ)
  have hPositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hUpper := le_of_tendsto hLim (hPositive.mono fun t ht => hcap t ht)
  have hEq : Function.rightLim b 0 = cap := le_antisymm hUpper (data.le_rightLim le_rfl hinitial hcarry)
  simpa only [hEq] using hLim

end ClassicalExerciseSlices
end AmericanPut.Dividends
