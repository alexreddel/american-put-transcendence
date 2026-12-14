import AmericanPut.Analysis.PremiumExpiry
import AmericanPut.Analysis.PremiumHeatBounds
import AmericanPut.Analysis.MovingHeatBoundary
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Local heat flow and the stopping-side payoff

The continuation-side price is a heat potential with the current source
spatially separated. On the stopping side, remove the evolution of the
full exponential sources and reflect their lower tails. This gives the
homogeneous heat equation for the difference from the intrinsic payoff.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Topology

/-- A time derivative and two spatial derivatives satisfying the heat
equation, with spatial differentiability in a neighborhood. -/
def LocalHeatEquation (f : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f t) y) ∧
    ∃ A B : ℝ, HasDerivAt (fun s ↦ f s x) B t ∧ HasDerivAt (f t) A x ∧
      HasDerivAt (deriv (f t)) B x

theorem LocalHeatEquation.sub {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : LocalHeatEquation f t x) (hg : LocalHeatEquation g t x) :
    LocalHeatEquation (fun s y ↦ f s y - g s y) t x := by
  obtain ⟨hfN, Af, Bf, hft, hfx, hfxx⟩ := hf
  obtain ⟨hgN, Ag, Bg, hgt, hgx, hgxx⟩ := hg
  have he : deriv (fun y ↦ f t y - g t y) =ᶠ[𝓝 x] (fun y ↦ deriv (f t) y - deriv (g t) y) := by
    filter_upwards [hfN, hgN] with y hfy hgy
    exact (hfy.hasDerivAt.sub hgy.hasDerivAt).deriv
  exact ⟨(hfN.and hgN).mono fun y hy ↦ hy.1.sub hy.2,
    Af - Ag, Bf - Bg, hft.sub hgt, hfx.sub hgx, he.hasDerivAt_iff.2 (hfxx.sub hgxx)⟩

theorem LocalHeatEquation.const_mul {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : LocalHeatEquation f t x) (a : ℝ) :
    LocalHeatEquation (fun s y ↦ a * f s y) t x := by
  obtain ⟨hfN, A, B, hft, hfx, hfxx⟩ := hf
  have he : deriv (fun y ↦ a * f t y) =ᶠ[𝓝 x] (fun y ↦ a * deriv (f t) y) := by
    filter_upwards [hfN] with y hy
    exact (hy.hasDerivAt.const_mul a).deriv
  exact ⟨hfN.mono fun y hy ↦ (hy.hasDerivAt.const_mul a).differentiableAt, a * A, a * B,
    hft.const_mul a, hfx.const_mul a, he.hasDerivAt_iff.2 (hfxx.const_mul a)⟩

theorem LocalHeatEquation.add {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : LocalHeatEquation f t x) (hg : LocalHeatEquation g t x) :
    LocalHeatEquation (fun s y ↦ f s y + g s y) t x := by
  simpa only [neg_one_mul, sub_neg_eq_add] using hf.sub (hg.const_mul (-1))

private theorem LocalHeatEquation.reflect {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : LocalHeatEquation f t (-x)) : LocalHeatEquation (fun s y ↦ f s (-y)) t x := by
  obtain ⟨hfN, A, B, hft, hfx, hfxx⟩ := hf
  have hneg : Tendsto (fun y : ℝ ↦ -y) (𝓝 x) (𝓝 (-x)) :=
    continuous_neg.continuousAt.tendsto
  have hxx := ((hfxx.comp x (hasDerivAt_neg' (x := x))).neg)
  have he : deriv (fun y ↦ f t (-y)) = fun y ↦ -deriv (f t) (-y) :=
    funext fun y ↦ deriv_comp_neg _ y
  refine ⟨(hneg.eventually hfN).mono (fun y hy ↦ hy.comp y differentiableAt_id.neg),
    -A, B, hft, ?_, ?_⟩
  · simpa only [Function.comp_def, mul_neg, mul_one] using hfx.comp x (hasDerivAt_neg' (x := x))
  · rw [he]
    change HasDerivAt (fun y ↦ -deriv (f t) (-y)) (-(B * -1)) x at hxx
    simpa only [mul_neg, mul_one, neg_neg] using hxx

private theorem LocalHeatEquation.congr {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : LocalHeatEquation f t x)
    (ht : (fun s ↦ g s x) =ᶠ[𝓝 t] (fun s ↦ f s x))
    (hx : g t =ᶠ[𝓝 x] f t) : LocalHeatEquation g t x := by
  obtain ⟨hfN, A, B, hft, hfx, hfxx⟩ := hf
  have he : deriv (g t) =ᶠ[𝓝 x] deriv (f t) := hx.deriv
  refine ⟨?_, A, B, hft.congr_of_eventuallyEq ht, hfx.congr_of_eventuallyEq hx,
    hfxx.congr_of_eventuallyEq he⟩
  filter_upwards [hfN, hx.eventuallyEq_nhds] with y hy hey
  exact hy.congr_of_eventuallyEq hey

theorem LocalHeatEquation.shift_space {f : ℝ → ℝ → ℝ} {t x : ℝ} (d : ℝ)
    (hf : LocalHeatEquation f t (x + d)) :
    LocalHeatEquation (fun s y ↦ f s (y + d)) t x := by
  obtain ⟨hN, A, B, ht, hx, hxx⟩ := hf
  have hshift : Tendsto (fun y : ℝ ↦ y + d) (𝓝 x) (𝓝 (x + d)) :=
    (continuous_id.add continuous_const).continuousAt.tendsto
  have he : (deriv (fun y ↦ f t (y + d))) = fun y ↦ deriv (f t) (y + d) :=
    funext fun y ↦ deriv_comp_add_const (f t) d y
  refine ⟨(hshift.eventually hN).mono (fun y hy ↦ hy.comp y ((hasDerivAt_id y).add_const d).differentiableAt),
    A, B, ht, ?_, ?_⟩
  · simpa only [Function.comp_def, id_eq, mul_one] using hx.comp x ((hasDerivAt_id x).add_const d)
  · rw [he]
    simpa only [Function.comp_def, id_eq, mul_one] using hxx.comp x ((hasDerivAt_id x).add_const d)

theorem LocalHeatEquation.shift_time {f : ℝ → ℝ → ℝ} {t x : ℝ} (d : ℝ)
    (hf : LocalHeatEquation f (t + d) x) :
    LocalHeatEquation (fun s y ↦ f (s + d) y) t x := by
  obtain ⟨hN, A, B, ht, hx, hxx⟩ := hf
  refine ⟨hN, A, B, ?_, hx, hxx⟩
  simpa only [Function.comp_def, id_eq, mul_one] using ht.comp t ((hasDerivAt_id t).add_const d)

private theorem heatTail_localHeatEquation (z c : ℝ) {t x : ℝ} (ht : 0 < t) :
    LocalHeatEquation (heatTailExtension z c) t x := by
  refine ⟨.of_forall fun y ↦ (hasDerivAt_heatTailExtension_space z c t y).differentiableAt,
    _, _, hasDerivAt_heatTailExtension_time z (fun he ↦ (ht.ne' he).elim),
    hasDerivAt_heatTailExtension_space z c t x, ?_⟩
  rw [show deriv (heatTailExtension z c t) = heatTailExtensionDx z c t from
    funext fun y ↦ (hasDerivAt_heatTailExtension_space z c t y).deriv]
  exact hasDerivAt_heatTailExtensionDx_space z c t x

private theorem heatTailPotential_localHeatEquation (z : ℝ) {c : ℝ → ℝ} (hc : Continuous c)
    {t x : ℝ} (ht : 0 < t) (hx : x < c t) : LocalHeatEquation (heatTailPotential z c) t x := by
  refine ⟨?_, hasDerivAt_heatTailPotential_heat z hc ht hx⟩
  filter_upwards [Iio_mem_nhds hx] with y hy
  obtain ⟨A, B, _, h, _⟩ := hasDerivAt_heatTailPotential_heat z hc ht hy
  exact h.differentiableAt

/-- The continuation-side premium price solves the homogeneous heat equation. -/
theorem localHeatEquation_heatPremiumPutWithExpiry_of_lt_logBoundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (ht : 0 < t) (hx : x < logBoundary p b t) :
    LocalHeatEquation (heatPremiumPutWithExpiry p b) t x := by
    have hF := (heatTail_localHeatEquation (rho p) 0 ht (x := x)).sub
      (heatTail_localHeatEquation (-1) 0 ht (x := x))
    have hP := heatTailPotential_localHeatEquation (rho p) (continuous_extendedLogBoundary hb)
      ht (by simpa only [extendedLogBoundary_eq p b ht.le] using hx)
    apply (hF.add (hP.const_mul (1 - rho p ^ 2))).congr
    · filter_upwards [Ioi_mem_nhds ht] with s hs
      have hs' : 0 < s := hs
      rw [heatPremiumPutWithExpiry_eq_tailPotential hb hs'.le]
      simp only [heatInitialEvolution, ite_eq_left hs', heatTailExtension_of_pos _ _ _ hs']
    · apply Eventually.of_forall
      intro y
      rw [heatPremiumPutWithExpiry_eq_tailPotential hb ht.le]
      simp only [heatInitialEvolution, ite_eq_left ht, heatTailExtension_of_pos _ _ _ ht]

theorem heatPremiumPutWithExpiry_heat_of_lt_logBoundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (ht : 0 < t) (hx : x < logBoundary p b t) :
    ∃ A B : ℝ, HasDerivAt (fun s ↦ heatPremiumPutWithExpiry p b s x) B t ∧
      HasDerivAt (heatPremiumPutWithExpiry p b t) A x ∧
      HasDerivAt (deriv (heatPremiumPutWithExpiry p b t)) B x :=
  (localHeatEquation_heatPremiumPutWithExpiry_of_lt_logBoundary hb ht hx).2

private theorem intervalIntegrable_heatTailIntegrand (z : ℝ) {c : ℝ → ℝ} (hc : Continuous c)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    IntervalIntegrable (fun r ↦ Real.exp r * heatTailExtension z (c r) (t - r) x) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hC : Continuous (fun r : ℝ ↦ Real.exp (r + (z * x + z ^ 2 * (t - r)))) := by fun_prop
  have hCI := (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht).mp
    (hC.intervalIntegrable 0 t)
  apply hCI.mono'
  · exact (Real.continuous_exp.measurable.mul ((measurable_heatTailExtension z).comp
      (show Measurable (fun r : ℝ ↦ (t - r, c r, x)) by fun_prop))).aestronglyMeasurable
  · exact Eventually.of_forall fun r ↦ by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos r), Real.exp_add]
      exact mul_le_mul_of_nonneg_left (norm_heatTailExtension_le z (c r) (t - r) x) (Real.exp_nonneg r)

private theorem heatTailPotential_add_reflected (z : ℝ) {c : ℝ → ℝ} (hc : Continuous c)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    heatTailPotential z c t x + heatTailPotential (-z) (-c) t (-x) =
      ∫ r in (0 : ℝ)..t, Real.exp (z * x + z ^ 2 * t + (1 - z ^ 2) * r) := by
  rw [heatTailPotential, heatTailPotential,
    ← intervalIntegral.integral_add (intervalIntegrable_heatTailIntegrand z hc ht x)
      (intervalIntegrable_heatTailIntegrand (-z) hc.neg ht (-x)),
    intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hr' : 0 < t - r := sub_pos.mpr hr.2
  simp only [Pi.neg_apply, heatTailExtension_of_pos _ _ _ hr', ← mul_add,
    heatGaussianTail_add_reflected hr', ← Real.exp_add]
  congr 1
  ring

private theorem heatTailPotential_add_reflected_mul (z : ℝ) (hz : 1 - z ^ 2 ≠ 0)
    {c : ℝ → ℝ} (hc : Continuous c) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    (1 - z ^ 2) * (heatTailPotential z c t x + heatTailPotential (-z) (-c) t (-x)) =
      Real.exp (t + z * x) - Real.exp (z * x + z ^ 2 * t) := by
  let κ := 1 - z ^ 2
  have hκ : κ ≠ 0 := hz
  let F := fun r : ℝ ↦ Real.exp (z * x + z ^ 2 * t + κ * r)
  rw [heatTailPotential_add_reflected z hc ht x]
  change κ * (∫ r in (0 : ℝ)..t, F r) = _
  have hFTC : (∫ r in (0 : ℝ)..t, F r) = F t / κ - F 0 / κ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => F r / κ)
      (fun r _ ↦ ?_) ((show Continuous F by dsimp [F]; fun_prop).intervalIntegrable 0 t)
    have hd : HasDerivAt (fun r : ℝ ↦ z * x + z ^ 2 * t + κ * r) κ r := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id r).const_mul κ).const_add (z * x + z ^ 2 * t))
    have h := hd.exp.div_const κ
    simpa only [F, mul_div_cancel_right₀ _ hκ] using h
  rw [hFTC]
  simp only [F, mul_zero, add_zero]
  rw [show z * x + z ^ 2 * t + κ * t = t + z * x by dsimp [κ]; ring]
  field_simp [hκ]

theorem premium_sub_payoff_eq_reflected {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    heatPremiumPutWithExpiry p b t x - heatPayoff p t x =
      heatTailExtension 1 0 t (-x) - heatTailExtension (-rho p) 0 t (-x) -
        (1 - rho p ^ 2) * heatTailPotential (-rho p) (-extendedLogBoundary p b) t (-x) := by
  have hz : 1 - rho p ^ 2 ≠ 0 := by
    have hh := mul_pos (one_sub_rho_pos p) (one_add_rho_pos p)
    exact (show 0 < 1 - rho p ^ 2 by nlinarith only [hh]).ne'
  have hP := heatTailPotential_add_reflected_mul (rho p) hz (continuous_extendedLogBoundary hb) ht.le x
  have hρ := eq_sub_of_add_eq (heatGaussianTail_add_reflected ht (rho p) 0 x)
  have h₁ := eq_sub_of_add_eq (heatGaussianTail_add_reflected ht (-1) 0 x)
  rw [heatPremiumPutWithExpiry_eq_tailPotential hb ht.le, heatInitialEvolution, ite_eq_left ht,
    heatPayoff_eq_of_nonneg hx, heatTailExtension_of_pos _ _ _ ht, heatTailExtension_of_pos _ _ _ ht,
    hρ, h₁]
  simp only [neg_zero, neg_neg, neg_one_mul, Even.neg_pow (by decide : Even 2), one_pow, one_mul]
  rw [add_comm (-x) t]
  linear_combination hP

private theorem extendedLogBoundary_nonneg {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (t : ℝ) : 0 ≤ extendedLogBoundary p b t :=
  sub_nonneg.mpr (extendedBoundaryGap_mem_Icc hb t).2

private theorem premium_sub_payoff_heat {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (ht : 0 < t) (hx : extendedLogBoundary p b t < x) :
    LocalHeatEquation (fun s y ↦ heatPremiumPutWithExpiry p b s y - heatPayoff p s y) t x := by
  have hx₀ : 0 < x := (extendedLogBoundary_nonneg hb t).trans_lt hx
  have h₁ := (heatTail_localHeatEquation 1 0 ht (x := -x)).reflect
  have hρ := (heatTail_localHeatEquation (-rho p) 0 ht (x := -x)).reflect
  have hP := (heatTailPotential_localHeatEquation (-rho p) (continuous_extendedLogBoundary hb).neg
    ht (neg_lt_neg hx)).reflect
  apply ((h₁.sub hρ).sub (hP.const_mul (1 - rho p ^ 2))).congr
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    exact premium_sub_payoff_eq_reflected hb hs hx₀.le
  · filter_upwards [Ioi_mem_nhds hx₀] with y hy
    exact premium_sub_payoff_eq_reflected hb ht (show 0 < y from hy).le

/-- The price given by the premium equation equals the intrinsic payoff
throughout the stopping region. -/
theorem heatPremiumPutWithExpiry_eq_payoff_of_logBoundary_le {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (ht : 0 ≤ t) (hx : logBoundary p b t ≤ x) :
    heatPremiumPutWithExpiry p b t x = heatPayoff p t x := by
  let a := extendedLogBoundary p b
  let u (q : ℝ × ℝ) := heatPremiumPutWithExpiry p b q.1 q.2 - heatPayoff p q.1 q.2
  have ha : ContinuousOn a (Ici 0) := (continuous_extendedLogBoundary hb).continuousOn
  have hu : ContinuousOn u (Analysis.movingHeatDomain a) := by
    have hpay : Continuous (fun q : ℝ × ℝ ↦ heatPayoff p q.1 q.2) := by unfold heatPayoff; fun_prop
    exact ((continuousOn_heatPremiumPutWithExpiry hb).sub hpay.continuousOn).mono
      fun q hq ↦ ⟨hq.1, mem_univ q.2⟩
  have hinit : ∀ y ≥ a 0, u (0, y) = 0 := fun y _ ↦ by simp [u]
  have hboundary : ∀ s ≥ 0, u (s, a s) = 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hs'
    · simp [u]
    · change heatPremiumPutWithExpiry p b s (extendedLogBoundary p b s) -
        heatPayoff p s (extendedLogBoundary p b s) = 0
      rw [extendedLogBoundary_eq p b hs, heatPremiumPutWithExpiry_of_pos p b hs',
        heatPremiumPut_eq_payoff_on_boundary hb hs', sub_self]
  have hgrowth : ∀ T ≥ 0, ∃ C : ℝ, ∀ s ∈ Icc 0 T, ∀ y ≥ a s, |u (s, y)| ≤ C * Real.exp y := by
    intro T hT
    refine ⟨Real.exp T, fun s hs y hy ↦ ?_⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs₀
    · simp [u]; positivity
    · have hy₀ : 0 ≤ y := (extendedLogBoundary_nonneg hb s).trans hy
      have hρ : |rho p| ≤ 1 := abs_le.mpr ⟨(rho_mem_Ioo p).1.le, (rho_mem_Ioo p).2.le⟩
      change |heatPremiumPutWithExpiry p b s y - _| ≤ _
      rw [heatPremiumPutWithExpiry_of_pos p b hs₀]
      refine (heatPremiumPut_sub_payoff_growth hb hs₀ hs.2 y).trans ?_
      rw [abs_of_nonneg hy₀]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_left hy₀ hρ))
        (Real.exp_nonneg _)
  have hh := Analysis.heat_eq_zero_of_moving_boundary ha
    (fun s _ ↦ extendedLogBoundary_nonneg hb s) hu hinit hboundary hgrowth
    (fun s hs y hy ↦ (premium_sub_payoff_heat hb hs hy).2) ht
    (show a t ≤ x by simpa only [a, extendedLogBoundary_eq p b ht] using hx)
  exact sub_eq_zero.mp hh

theorem heatPremiumPut_eq_payoff_of_logBoundary_le {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (ht : 0 < t) (hx : logBoundary p b t ≤ x) :
    heatPremiumPut p b t x = heatPayoff p t x := by
  rw [← heatPremiumPutWithExpiry_of_pos p b ht]
  exact heatPremiumPutWithExpiry_eq_payoff_of_logBoundary_le hb ht.le hx

end AmericanPut
