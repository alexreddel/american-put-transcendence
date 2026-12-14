import AmericanPut.Analysis.InitialContinuation

/-!
# The first two boundary traces

The explicit square-root formula gives a continuous representative on
each bank. The jump at the origin has an odd analytic parametrization.
-/

namespace AmericanPut

open Complex Filter Set
open scoped Topology

/-- Continuous square-root representative on one bank of the slit. -/
noncomputable def bankSqrt (upper : Bool) (s : ℂ) : ℂ :=
  (Real.sqrt ((‖s‖ + s.re) / 2) : ℂ) +
    (if upper then 1 else -1) * (Real.sqrt ((‖s‖ - s.re) / 2) : ℂ) * I

theorem continuous_bankSqrt (upper : Bool) : Continuous (bankSqrt upper) := by
  unfold bankSqrt
  fun_prop

theorem bankSqrt_re_nonneg (upper : Bool) (s : ℂ) : 0 ≤ (bankSqrt upper s).re := by
  cases upper <;> simp [bankSqrt] <;> positivity

theorem bankSqrt_ofReal_nonneg (upper : Bool) {x : ℝ} (hx : 0 ≤ x) :
    bankSqrt upper (x : ℂ) = (Real.sqrt x : ℂ) := by
  cases upper <;> simp [bankSqrt, norm_real, Real.norm_eq_abs, abs_of_nonneg hx]

theorem bankSqrt_true_eq {s : ℂ} (hs : 0 ≤ s.im) : bankSqrt true s = Complex.sqrt s := by
  simp [bankSqrt, sqrt_eq_real_add_ite, hs]

theorem bankSqrt_false_eq {s : ℂ} (hs : s.im < 0) : bankSqrt false s = Complex.sqrt s := by
  simp [bankSqrt, sqrt_eq_real_add_ite, hs.not_ge]

theorem bankSqrt_neg_real (upper : Bool) {x : ℝ} (hx : 0 ≤ x) :
    bankSqrt upper (-(x : ℂ)) =
      (if upper then 1 else -1) * (Real.sqrt x : ℂ) * I := by
  unfold bankSqrt
  simp only [norm_neg, norm_real, Real.norm_eq_abs, abs_of_nonneg hx, neg_re, ofReal_re,
    add_neg_cancel, zero_div, Real.sqrt_zero, ofReal_zero, zero_add]
  rw [show (x - -x) / 2 = x by ring]

/-- Holomorphic function of the square-root variable before composing with
the branch. -/
noncomputable def initialGapInRoot (p : Parameters) (u : ℝ → ℝ) (z : ℂ) : ℂ :=
  continuedElementaryTransform p z + continuedGapRemainder u 1 (rho p) z

theorem analyticAt_initialGapInRoot (p : Parameters) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    {z : ℂ} (hzn : z ≠ -1) (hz : -(1 : ℝ) < (z ^ 2).re) :
    AnalyticAt ℂ (initialGapInRoot p u) z := by
  exact (analyticOnNhd_continuedElementaryTransform p z hzn).add
    (analyticOnNhd_continuedGapRemainder 1 (rho p) hu hM hdecay z hz)

private theorem analyticAt_initialGapInRoot_bank (p : Parameters) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (upper : Bool) {x : ℝ} (hx : x ∈ Ico 0 1) :
    AnalyticAt ℂ (initialGapInRoot p u) (bankSqrt upper (-(x : ℂ))) := by
  have hsq : (bankSqrt upper (-(x : ℂ))) ^ 2 = -(x : ℂ) := by
    rw [bankSqrt_neg_real upper hx.1]
    have hs : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by exact_mod_cast Real.sq_sqrt hx.1
    cases upper <;> simp [mul_pow, hs, I_sq]
  apply analyticAt_initialGapInRoot p hu hM hdecay
  · intro h
    rw [h] at hsq
    have hr := congrArg Complex.re hsq
    norm_num at hr
    linarith [hx.1]
  · rw [hsq, neg_re, ofReal_re]
    linarith [hx.2]

theorem tendsto_initialGapContinuation_bank (p : Parameters) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (upper : Bool) {x : ℝ} (hx : x ∈ Ico 0 1) :
    Tendsto (initialGapContinuation p u)
      (𝓝[{s : ℂ | if upper then 0 < s.im else s.im < 0}] (-(x : ℂ)))
      (𝓝 (initialGapInRoot p u ((if upper then 1 else -1) * (Real.sqrt x : ℂ) * I))) := by
  rw [← bankSqrt_neg_real upper hx.1]
  have hg := (analyticAt_initialGapInRoot_bank p hu hM hdecay upper hx).continuousAt
  have ht := hg.tendsto.comp (continuous_bankSqrt upper).continuousAt.tendsto
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have he : bankSqrt upper z = Complex.sqrt z := by
    cases upper with
    | false => exact bankSqrt_false_eq hz
    | true => exact bankSqrt_true_eq hz.le
  change initialGapInRoot p u (bankSqrt upper z) = initialGapInRoot p u (Complex.sqrt z)
  rw [he]

/-- The jump at cut depth `x`, pulled back by `x = w²`. The lower bank
comes first, in agreement with the orientation of Laplace inversion. -/
noncomputable def initialJumpPullback (p : Parameters) (u : ℝ → ℝ) (w : ℂ) : ℂ :=
  (initialGapInRoot p u (-I * w) - initialGapInRoot p u (I * w)) / (2 * (Real.pi : ℂ) * I)

theorem analyticAt_initialJumpPullback (p : Parameters) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    AnalyticAt ℂ (initialJumpPullback p u) 0 := by
  have hg := analyticAt_initialGapInRoot p hu hM hdecay (z := 0)
    (by norm_num) (by norm_num)
  have hl : AnalyticAt ℂ (fun w : ℂ ↦ initialGapInRoot p u (-I * w)) 0 :=
    (show AnalyticAt ℂ (initialGapInRoot p u) (-I * 0) by simpa using hg).comp
      (by fun_prop)
  have hr : AnalyticAt ℂ (fun w : ℂ ↦ initialGapInRoot p u (I * w)) 0 :=
    (show AnalyticAt ℂ (initialGapInRoot p u) (I * 0) by simpa using hg).comp
      (by fun_prop)
  exact (hl.sub hr).div_const

theorem initialJumpPullback_neg (p : Parameters) (u : ℝ → ℝ) (w : ℂ) :
    initialJumpPullback p u (-w) = -initialJumpPullback p u w := by
  simp only [initialJumpPullback, mul_neg, neg_mul, neg_neg]
  rw [← neg_div, neg_sub]

end AmericanPut
