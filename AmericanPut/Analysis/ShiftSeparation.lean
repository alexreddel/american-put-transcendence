import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Convex.PathConnected

/-!
# Separation of integer shifts

An identity between a locally finite family of translates yields an identity for
its individual terms when zero on the first unit interval determines each term.
-/

open Filter Set
open scoped Topology BigOperators

namespace AmericanPut

/-- Translation of a function supported on the positive real axis by a natural number. -/
noncomputable def integerShift {A : Type*} [Zero A] (n : ℕ) (f : ℝ → A) (x : ℝ) : A :=
  if (n : ℝ) < x then f (x - n) else 0

/-- The translate with index `n` is the only possible nonzero summand on `(n,n+1)` once
all the terms with smaller indices have been shown to vanish on the positive ray. -/
theorem eq_zero_of_sum_integerShift {A : Type*} [AddCommMonoid A]
    (f : ℕ → ℝ → A)
    (hunique : ∀ n, (∀ x ∈ Ioo (0 : ℝ) 1, f n x = 0) → ∀ x > 0, f n x = 0)
    (hsum : ∀ (n : ℕ) (x : ℝ), x ∈ Ioo (n : ℝ) (n + 1) →
      (∑ k ∈ Finset.range (n + 1), integerShift k (f k) x) = 0) :
    ∀ n x, 0 < x → f n x = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply hunique n
    intro x hx
    have hnx : (n : ℝ) < n + x := by linarith [hx.1]
    have hn1 : (n : ℝ) + x < n + 1 := by linarith [hx.2]
    have h := hsum n ((n : ℝ) + x) ⟨hnx, hn1⟩
    rw [Finset.sum_range_succ] at h
    have hprior : ∑ k ∈ Finset.range n, integerShift k (f k) ((n : ℝ) + x) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkn := Finset.mem_range.mp hk
      by_cases hkx : (k : ℝ) < n + x
      · rw [integerShift, ite_eq_left hkx]
        exact ih k hkn _ (sub_pos.mpr hkx)
      · simp [integerShift, hkx]
    rwa [hprior, zero_add, integerShift, ite_eq_left hnx, add_sub_cancel_left] at h

/-- The open upper right quadrant in the complex plane. -/
def upperRightQuadrant : Set ℂ := {z | 0 < z.re ∧ 0 < z.im}

/-- The upper right quadrant together with the positive real axis. -/
def upperRightQuadrantWithTrace : Set ℂ := {z | 0 < z.re ∧ 0 ≤ z.im}

theorem isOpen_upperRightQuadrant : IsOpen upperRightQuadrant :=
  (Complex.isOpen_re_gt 0).inter (Complex.isOpen_im_gt 0)

private theorem isPreconnected_upperRightQuadrant : IsPreconnected upperRightQuadrant := by
  have hre : Convex ℝ {z : ℂ | 0 < z.re} :=
    convex_halfSpace_gt Complex.reCLM.isLinear 0
  have him : Convex ℝ {z : ℂ | 0 < z.im} :=
    convex_halfSpace_gt Complex.imCLM.isLinear 0
  exact (hre.inter him).isPreconnected

private theorem upperRightQuadrantWithTrace_subset_closure :
    upperRightQuadrantWithTrace ⊆ closure upperRightQuadrant := by
  intro z hz
  by_cases him : 0 < z.im
  · exact subset_closure ⟨hz.1, him⟩
  · have him0 : z.im = 0 := le_antisymm (le_of_not_gt him) hz.2
    have hzero : (0 : ℝ) ∈ closure (Ioi 0) := by simp [closure_Ioi]
    have hcont : Continuous (fun y : ℝ ↦ z + y * Complex.I) := by fun_prop
    have hmem := mem_closure_image hcont.continuousAt hzero
    have hmap : (fun y : ℝ ↦ z + y * Complex.I) '' Ioi 0 ⊆ upperRightQuadrant := by
      rintro _ ⟨y, hy, rfl⟩
      simpa [upperRightQuadrant, Complex.mul_re, Complex.mul_im, him0] using
        (show 0 < z.re ∧ 0 < y from ⟨hz.1, hy⟩)
    simpa using closure_mono hmap hmem

/-- A holomorphic function on the upper right quadrant with continuous trace, and analytic
across a short initial interval of the positive ray, is determined by its trace on any initial
open interval of the positive ray.
A convergent Puiseux germ gives the local extension used here. -/
theorem trace_eq_zero_of_eq_zero_on_Ioo {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f upperRightQuadrant)
    (hc : ContinuousOn f upperRightQuadrantWithTrace)
    (hgerm : ∃ ε > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) ε, AnalyticAt ℂ f (x : ℂ))
    {δ : ℝ} (hδ : 0 < δ) (hz : ∀ x ∈ Ioo (0 : ℝ) δ, f (x : ℂ) = 0) :
    ∀ x : ℝ, 0 < x → f (x : ℂ) = 0 := by
  obtain ⟨ε, hε, hεf⟩ := hgerm
  let a : ℝ := min ε δ / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have haε : a < ε := by dsimp [a]; linarith [min_le_left ε δ]
  have haδ : a < δ := by dsimp [a]; linarith [min_le_right ε δ]
  have han := hεf a ⟨ha, haε⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (a : ℂ), f z = 0 := by
    change ∃ᶠ z in 𝓝[≠] (a : ℂ), z ∈ {z | f z = 0}
    rw [← mem_closure_ne_iff_frequently_within]
    have hI : a ∈ closure (Ioo a δ) := by simp [closure_Ioo haδ.ne, haδ.le]
    have hmap : Complex.ofReal '' Ioo a δ ⊆ {z | f z = 0} \ {(a : ℂ)} := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨hz y ⟨ha.trans hy.1, hy.2⟩, by simpa using hy.1.ne'⟩
    exact closure_mono hmap (mem_closure_image Complex.continuous_ofReal.continuousAt hI)
  have hnear := han.frequently_zero_iff_eventually_zero.mp hfreq
  have haClosure : (a : ℂ) ∈ closure upperRightQuadrant :=
    upperRightQuadrantWithTrace_subset_closure (by simp [upperRightQuadrantWithTrace, ha])
  obtain ⟨r, hr, hrZero⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  obtain ⟨z, hzQ, hzBall⟩ := Metric.mem_closure_iff.mp haClosure r hr
  have hnearQ : ∀ᶠ w in 𝓝 z, f w = 0 :=
    (Metric.isOpen_ball.eventually_mem (by simpa [Metric.mem_ball, dist_comm] using hzBall)).mono hrZero
  have hqZero := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_upperRightQuadrant hzQ hnearQ
  have hclosedZero := hqZero.of_subset_closure hc continuousOn_const
    (fun _ hzQ' ↦ ⟨hzQ'.1, hzQ'.2.le⟩) upperRightQuadrantWithTrace_subset_closure
  intro x hx
  exact hclosedZero (by simp [upperRightQuadrantWithTrace, hx])

/-- If a locally finite shifted sum of holomorphic traces is zero on the positive ray, each trace
is zero there. It suffices to test the sum away from integers. -/
theorem trace_eq_zero_of_sum_integerShift (f : ℕ → ℂ → ℂ)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) upperRightQuadrant)
    (hc : ∀ n, ContinuousOn (f n) upperRightQuadrantWithTrace)
    (hgerm : ∀ n, ∃ ε > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) ε, AnalyticAt ℂ (f n) (x : ℂ))
    (hsum : ∀ (n : ℕ) (x : ℝ), x ∈ Ioo (n : ℝ) (n + 1) →
      (∑ k ∈ Finset.range (n + 1), integerShift k (fun u ↦ f k (u : ℂ)) x) = 0) :
    ∀ (n : ℕ) (x : ℝ), 0 < x → f n (x : ℂ) = 0 :=
  eq_zero_of_sum_integerShift (fun n x ↦ f n (x : ℂ))
    (fun n ↦ trace_eq_zero_of_eq_zero_on_Ioo (hf n) (hc n) (hgerm n) zero_lt_one) hsum

private theorem integral_nonpos_clip {f : ℝ → ℂ} (hf : Continuous f) (h₀ : ∀ x ≤ 0, f x = 0)
    (a b : ℝ) : (∫ y in a..b, f y) = ∫ y in max a 0..max b 0, f y := by
  have hsplit (a b : ℝ) : (∫ y in a..b, f y) = (∫ y in 0..b, f y) - ∫ y in 0..a, f y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 a)
      (hf.intervalIntegrable a b), add_sub_cancel_left]
  have hc (a : ℝ) : (∫ y in 0..a, f y) = ∫ y in 0..max a 0, f y := by
    by_cases ha : 0 ≤ a
    · rw [max_eq_left ha]
    · rw [max_eq_right (le_of_not_ge ha), intervalIntegral.integral_same]
      rw [show (∫ y in 0..a, f y) = ∫ y in 0..a, (0 : ℂ) by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_ge (le_of_not_ge ha)] at hy
        exact h₀ y hy.2]
      simp
  rw [hsplit a b, hsplit (max a 0) (max b 0), hc a, hc b]

/-- A continuous boundary trace determines a holomorphic function on the upper
right quadrant. Extending a zero trace by zero across the interval gives a
holomorphic function on the corresponding vertical strip by Morera's theorem. -/
theorem trace_eq_zero_of_zero_interval {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f upperRightQuadrant)
    (hc : ContinuousOn f upperRightQuadrantWithTrace)
    {δ : ℝ} (hδ : 0 < δ) (hz : ∀ x ∈ Ioo (0 : ℝ) δ, f (x : ℂ) = 0) :
    ∀ x : ℝ, 0 < x → f (x : ℂ) = 0 := by
  classical
  let U := Complex.re ⁻¹' Ioo (0 : ℝ) δ
  let T : Set ℂ := {z | 0 ≤ z.im}
  let F : ℂ → ℂ := T.piecewise f (fun _ ↦ 0)
  have hU : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hT : IsClosed T := isClosed_le continuous_const Complex.continuous_im
  have hboundary (z : ℂ) (hzU : z ∈ U) (hzim : z.im = 0) : f z = 0 := by
    rw [← show (z.re : ℂ) = z from Complex.ext rfl hzim.symm]
    exact hz z.re hzU
  have hbelow (z : ℂ) (hzU : z ∈ U) (hzim : z.im ≤ 0) : F z = 0 := by
    change T.piecewise f (fun _ ↦ (0 : ℂ)) z = 0
    by_cases hpos : 0 ≤ z.im
    · rw [piecewise_eq_of_mem T f _ hpos]
      exact hboundary z hzU (le_antisymm hzim hpos)
    · exact piecewise_eq_of_notMem T f _ hpos
  have habove (z : ℂ) (him : 0 ≤ z.im) : F z = f z := piecewise_eq_of_mem T f _ him
  have hFc : ContinuousOn F U := by
    refine ContinuousOn.piecewise (fun z hz' ↦ ?_) ?_ continuousOn_const
    · have hz'₂ := hz'.2
      change z ∈ frontier {w : ℂ | 0 ≤ w.im} at hz'₂
      rw [Complex.frontier_setOfPred_le_im] at hz'₂
      exact hboundary z hz'.1 hz'₂
    · rw [hT.closure_eq]
      exact hc.mono fun _ h ↦ ⟨h.1.1, h.2⟩
  have hcons : Complex.IsConservativeOn F U := by
    intro z w hrect
    have hzU := hrect (show z ∈ Complex.Rectangle z w from ⟨left_mem_uIcc, left_mem_uIcc⟩)
    have hwU := hrect (show w ∈ Complex.Rectangle z w from ⟨right_mem_uIcc, right_mem_uIcc⟩)
    have hre (x : ℝ) (hx : x ∈ uIcc z.re w.re) : x ∈ Ioo (0 : ℝ) δ :=
      ⟨(lt_min hzU.1 hwU.1).trans_le hx.1, hx.2.trans_lt (max_lt hzU.2 hwU.2)⟩
    let p : ℂ := ⟨z.re, max z.im 0⟩
    let q : ℂ := ⟨w.re, max w.im 0⟩
    have hCG := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      F p q (hFc.mono fun v hv ↦ hre v.re hv.1) (fun v hv ↦ ?_)
    · rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
      have hh (t : ℝ) : (∫ x in z.re..w.re, F (x + t * Complex.I)) =
          ∫ x in z.re..w.re, F (x + max t 0 * Complex.I) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        by_cases ht : 0 ≤ t
        · rw [max_eq_left ht]
        · have hmem (y : ℝ) : (x + y * Complex.I : ℂ) ∈ U := by
            simpa [U, Complex.add_re, Complex.mul_re] using hre x hx
          rw [max_eq_right (le_of_not_ge ht), hbelow _ (hmem t), hbelow _ (hmem 0)] <;>
            simp [Complex.mul_im, Complex.add_im, le_of_not_ge ht]
      have hv (x : ℝ) (hx : x ∈ uIcc z.re w.re) :
          (∫ y in z.im..w.im, F (x + y * Complex.I)) =
            ∫ y in max z.im 0..max w.im 0, F (x + y * Complex.I) := by
        have hmem (y : ℝ) : (x + y * Complex.I : ℂ) ∈ U := by
          simpa [U, Complex.add_re, Complex.mul_re] using hre x hx
        have hcont : Continuous (fun y : ℝ ↦ F (x + y * Complex.I)) :=
          continuousOn_univ.mp (hFc.comp (by fun_prop) (fun y _ ↦ hmem y))
        exact integral_nonpos_clip hcont (fun y hy ↦ hbelow _ (hmem y) (by simpa [Complex.mul_im] using hy)) _ _
      rw [hh z.im, hh w.im, hv w.re right_mem_uIcc, hv z.re left_mem_uIcc]
      exact hCG
    · have hre' : 0 < v.re := hre v.re ⟨hv.1.1.le, hv.1.2.le⟩ |>.1
      have him' : 0 < v.im := (le_min (le_max_right z.im 0) (le_max_right w.im 0)).trans_lt hv.2.1
      have hEq : f =ᶠ[𝓝 v] F :=
        ((Complex.isOpen_im_gt 0).eventually_mem him').mono (fun u hu ↦ (habove u hu.le).symm)
      exact ((hf v ⟨hre', him'⟩).differentiableAt.congr_of_eventuallyEq hEq.symm).differentiableWithinAt
  have hFa : AnalyticOnNhd ℂ F U :=
    ((Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp ⟨hcons, hFc⟩).analyticOnNhd hU
  have hUpre : IsPreconnected U := ((convex_Ioo (0 : ℝ) δ).linear_preimage Complex.reLm).isPreconnected
  let z₀ : ℂ := ⟨δ / 2, -1⟩
  have hz₀ : z₀ ∈ U := ⟨by dsimp [z₀]; linarith, by dsimp [z₀]; linarith⟩
  have hnear : ∀ᶠ z in 𝓝 z₀, F z = 0 := by
    filter_upwards [hU.eventually_mem hz₀, (Complex.isOpen_im_lt 0).eventually_mem
      (show z₀.im < 0 by norm_num [z₀])] with z hzU hzIm
    exact hbelow z hzU hzIm.le
  have hFU := hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUpre hz₀ hnear
  let z₁ : ℂ := ⟨δ / 2, 1⟩
  have hz₁ : z₁ ∈ U ∩ upperRightQuadrant :=
    ⟨⟨by dsimp [z₁]; linarith, by dsimp [z₁]; linarith⟩,
      ⟨by dsimp [z₁]; linarith, by norm_num [z₁]⟩⟩
  have hnear₁ : ∀ᶠ z in 𝓝 z₁, f z = 0 :=
    ((hU.inter isOpen_upperRightQuadrant).eventually_mem hz₁).mono fun z hzu ↦
      (habove z hzu.2.2.le).symm.trans (hFU hzu.1)
  have hqZero := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_upperRightQuadrant hz₁.2 hnear₁
  have hclosedZero := hqZero.of_subset_closure hc continuousOn_const
    (fun _ hzQ ↦ ⟨hzQ.1, hzQ.2.le⟩) upperRightQuadrantWithTrace_subset_closure
  intro x hx
  exact hclosedZero (by simp [upperRightQuadrantWithTrace, hx])

end AmericanPut
