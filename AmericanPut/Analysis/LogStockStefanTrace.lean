import AmericanPut.Analysis.LogStockPremium
import AmericanPut.Analysis.StefanLayerTrace
import AmericanPut.Analysis.StefanSlopeBound

/-!
# Inward velocity trace and log-boundary slope in diffusion time

Positive-time differentiability and continuity of the log-boundary slope
permit the exact Gaussian trace argument on the premium-formula profile.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Topology

private theorem logStockBoundary_elapsed_shift_le {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ (logStockBoundary p b) s)
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {s : ℝ} (hs : 0 < s) (k : ℝ) :
    ∃ B ≥ 0, ∀ h ∈ Ioc 0 s,
      |logStockBoundary p b s - logStockBoundary p b (max (s - h) 0) + (k - 1) * h| ≤ B * h := by
  let a := logStockBoundary p b
  let A := |deriv a s| + 1
  have hnear : {q : ℝ | |deriv a q| < A} ∈ 𝓝 s :=
    ((hc s hs).continuousAt (Ioi_mem_nhds hs)).abs.tendsto
      (Iio_mem_nhds (show |deriv a s| < A from lt_add_of_pos_right _ (by norm_num)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let δ := min (r / 2) (s / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδs : δ ≤ s / 2 := min_le_right _ _
  have hδr : δ ≤ r / 2 := min_le_left _ _
  let V := -Real.log (perpetualBoundary p / p.strike)
  have hV : 0 ≤ V := by
    have h := (logStockBoundary_lower hb (s := 0) le_rfl)
    rw [logStockBoundary_zero hb] at h
    exact neg_nonneg.mpr h
  let C := max A (V / δ)
  have hC : 0 ≤ C := (show 0 ≤ A by dsimp [A]; positivity).trans (le_max_left _ _)
  refine ⟨C + |k - 1|, add_nonneg hC (abs_nonneg _), ?_⟩
  intro h hh
  rw [max_eq_left (sub_nonneg.mpr hh.2)]
  have hbound : |a s - a (s - h)| ≤ C * h := by
    by_cases hn : h ≤ δ
    · have hsub : 0 < s - h := by linarith
      have hDeriv (q : ℝ) (hq : q ∈ Icc (s - h) s) : ‖deriv a q‖ ≤ A := by
        have hqd : q ∈ Metric.ball s r := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hq.2)]
          linarith [hq.1]
        exact (Real.norm_eq_abs _).trans_le (hball hqd).le
      have hL := (convex_Icc (s - h) s).norm_image_sub_le_of_norm_deriv_le
        (fun q (hq : q ∈ Icc (s - h) s) ↦ hDiff q (hsub.trans_le hq.1)) hDeriv (x := s - h) (y := s)
        (left_mem_Icc.mpr (by linarith [hh.1])) (right_mem_Icc.mpr (by linarith [hh.1]))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show s - (s - h) = h by ring, abs_of_pos hh.1] at hL
      exact hL.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.1.le)
    · have ht : 0 ≤ s - h := sub_nonneg.mpr hh.2
      have hanti := antitoneOn_logStockBoundary hb
      have h1 : a s ≤ a (s - h) := hanti ht hs.le (by linarith [hh.1])
      have h2 : a (s - h) ≤ 0 := (hanti (show (0 : ℝ) ≤ 0 from le_rfl) ht ht).trans_eq
        (logStockBoundary_zero hb)
      have h3 := logStockBoundary_lower hb hs.le
      rw [abs_of_nonpos (sub_nonpos.mpr h1)]
      calc
        _ ≤ V := by dsimp [V, a] at *; linarith
        _ = (V / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ (V / δ) * h := mul_le_mul_of_nonneg_left (le_of_not_ge hn) (div_nonneg hV hδ.le)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hh.1.le
  calc
    _ ≤ |a s - a (s - h)| + |(k - 1) * h| := abs_add_le _ _
    _ ≤ (C + |k - 1|) * h := by rw [add_mul, abs_mul, abs_of_pos hh.1]; exact add_le_add hbound le_rfl

private theorem elapsed_logStockBoundary_deriv_continuousWithinAt {p : Parameters} {b : ℝ → ℝ}
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    ContinuousWithinAt (fun h ↦ deriv (logStockBoundary p b) (s - h)) (Ici 0) 0 := by
  have h : ContinuousAt (deriv (logStockBoundary p b)) (s - 0) := by
    simpa only [sub_zero] using (hc s hs).continuousAt (Ioi_mem_nhds hs)
  exact (h.comp (show ContinuousAt (fun h : ℝ ↦ s - h) 0 by fun_prop)).continuousWithinAt

private theorem elapsed_logStockBoundary_deriv_intervalIntegrable {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ (logStockBoundary p b) s) {s δ : ℝ} (hδs : δ ≤ s) :
    IntervalIntegrable (fun h ↦ |deriv (logStockBoundary p b) (s - h)|) volume δ s := by
  have hi := ((intervalIntegrable_abs_deriv_logStockBoundary_of_differentiable hb hDiff
    (sub_nonneg.mpr hδs)).1.comp_sub_left s).symm
  simpa only [sub_zero, sub_sub_cancel] using hi

private theorem logStockBoundary_deriv_nonpos {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {q : ℝ} (hq : 0 ≤ q) : deriv (logStockBoundary p b) q ≤ 0 := by
  rcases hq.eq_or_lt with rfl | hq
  · by_cases hd : DifferentiableAt ℝ (logStockBoundary p b) 0
    · rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)]
      exact (antitoneOn_logStockBoundary hb).derivWithin_nonpos
    · rw [deriv_zero_of_not_differentiableAt hd]
  · rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hq)]
    exact (antitoneOn_logStockBoundary hb).derivWithin_nonpos

/-- The actual Gaussian velocity profile has the Stefan inward derivative at
positive times once the elapsed log-boundary slope is continuous. -/
theorem logStockStefanProfile_inward_trace {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    logStockStefanProfile p b (diffusionDiscountRate p) s 0 = 0 ∧
      Tendsto (deriv (logStockStefanProfile p b (diffusionDiscountRate p) s)) (𝓝[>] 0)
        (𝓝 (-diffusionDiscountRate p * deriv (logStockBoundary p b) s)) ∧
        HasDerivWithinAt (logStockStefanProfile p b (diffusionDiscountRate p) s)
          (-diffusionDiscountRate p * deriv (logStockBoundary p b) s) (Ici 0) 0 := by
  let a := logStockBoundary p b
  let k := diffusionDiscountRate p
  let d := fun h ↦ a s - a (max (s - h) 0)
  let g := fun h ↦ deriv a (s - h)
  have hDiff' (q : ℝ) (hq : 0 < q) : DifferentiableAt ℝ a q :=
    differentiableAt_logStockBoundary_of_stock hb hDiff hq
  obtain ⟨B, hB, hD⟩ := logStockBoundary_elapsed_shift_le hb hDiff' hc hs k
  have hdc : Continuous d := continuous_const.sub
    ((continuousOn_logStockBoundary hb).comp_continuous (f := fun h : ℝ ↦ max (s - h) 0)
      (by fun_prop) (fun h ↦ le_max_right (s - h) 0))
  have hgm : Measurable g := (measurable_deriv a).comp (measurable_const.sub measurable_id)
  have hk : 0 < k := div_pos p.rate_pos (diffusionTimeScale_pos p)
  simpa only [logStockStefanProfile, d, g, a, k, sub_zero] using stefanProfile_inward_trace (d := d) (g := g)
    hk.le hs hB hdc.measurable hgm hD (elapsed_logStockBoundary_deriv_continuousWithinAt hc hs)
    (fun _ _ hδs ↦ elapsed_logStockBoundary_deriv_intervalIntegrable hb hDiff' hδs)
    (fun y hy ↦ logStockStefanProfile_eq_zero_of_neg hb hDiff hs hy)

/-- The Gaussian Stefan trace gives a uniform bound on the slope on every
positive-time tail of a continuously differentiable log boundary. -/
theorem abs_logStockBoundary_deriv_le_of_continuous {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {ε s : ℝ} (hε : 0 < ε)
    (hs : ε ≤ s) :
    |deriv (logStockBoundary p b) s| ≤ stefanSlopeBound (diffusionDiscountRate p) ε := by
  let a := logStockBoundary p b
  let k := diffusionDiscountRate p
  let d := fun h ↦ a s - a (max (s - h) 0)
  let g := fun h ↦ deriv a (s - h)
  have hs' := hε.trans_le hs
  have hDiff' (q : ℝ) (hq : 0 < q) : DifferentiableAt ℝ a q :=
    differentiableAt_logStockBoundary_of_stock hb hDiff hq
  have hdc : Continuous d := continuous_const.sub
    ((continuousOn_logStockBoundary hb).comp_continuous (f := fun h : ℝ ↦ max (s - h) 0)
      (by fun_prop) (fun h ↦ le_max_right (s - h) 0))
  have hgm : Measurable g := (measurable_deriv a).comp (measurable_const.sub measurable_id)
  have hd (h : ℝ) (hh : h ∈ Ioc 0 s) : d h ≤ 0 := by
    refine sub_nonpos.mpr (antitoneOn_logStockBoundary hb (mem_Ici.mpr (le_max_right _ _)) hs'.le ?_)
    exact max_le (sub_le_self _ hh.1.le) hs'.le
  have hg (h : ℝ) (hh : h ∈ Ioc 0 s) : g h ≤ 0 :=
    logStockBoundary_deriv_nonpos hb (sub_nonneg.mpr hh.2)
  have hg₀ : g 0 ≤ 0 := by simpa only [g, a, sub_zero] using logStockBoundary_deriv_nonpos hb hs'.le
  have hk : 0 < k := div_pos p.rate_pos (diffusionTimeScale_pos p)
  obtain ⟨hzero, _, htrace⟩ := logStockStefanProfile_inward_trace hb hDiff hc hs'
  have htrace' : HasDerivWithinAt (stefanProfile k s (a s) d g) (-k * g 0) (Ici 0) 0 := by
    simpa only [logStockStefanProfile, k, g, a, sub_zero] using htrace
  simpa only [g, sub_zero] using abs_stefanSlope_le_of_profile_traces (d := d) (g := g)
    hk hε hs hdc.measurable hgm hd hg hg₀ (elapsed_logStockBoundary_deriv_continuousWithinAt hc hs')
    (fun _ _ hδs ↦ elapsed_logStockBoundary_deriv_intervalIntegrable hb hDiff' hδs) hzero htrace'

/-- Uniform value and derivative bounds for the exact Gaussian velocity profile
on every positive-time tail. -/
theorem uniform_logStockStefanProfile_bounds_of_continuous {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ s ≥ 2 * ε, ∀ y > 0,
      |logStockStefanProfile p b (diffusionDiscountRate p) s y| ≤ C ∧
        DifferentiableAt ℝ (logStockStefanProfile p b (diffusionDiscountRate p) s) y ∧
      |deriv (logStockStefanProfile p b (diffusionDiscountRate p) s) y| ≤ C := by
  have hk : 0 ≤ diffusionDiscountRate p := (div_pos p.rate_pos (diffusionTimeScale_pos p)).le
  have hVel (s : ℝ) (hs : ε ≤ s) := abs_logStockBoundary_deriv_le_of_continuous hb hDiff hc hε hs
  have hA := (abs_nonneg (deriv (logStockBoundary p b) ε)).trans (hVel ε le_rfl)
  exact uniform_logStockStefanProfile_bounds_of_velocity_bound hb
    (fun _ hq ↦ differentiableAt_logStockBoundary_of_stock hb hDiff hq) hε hk hA hVel

end AmericanPut
