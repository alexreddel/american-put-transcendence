import AmericanPut.Analysis.LogStockPremium

/-!
# Continuity at the Stefan interface

The Gaussian velocity potential is jointly continuous at positive times.
The source near the present time is bounded by the reciprocal square root
of elapsed time. The earlier source is bounded by the total variation of
the boundary before the present time.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Interval Topology

private theorem continuousAt_stefanGaussian (k : ℝ) {t x : ℝ} (ht : 0 < t) :
    ContinuousAt (fun q : ℝ × ℝ ↦ stefanGaussian k q.1 q.2) (t, x) := by
  have h₁ : Real.sqrt (4 * Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h₂ : 4 * t ≠ 0 := (by positivity : 0 < 4 * t).ne'
  unfold stefanGaussian heatGaussian
  fun_prop (disch := first | exact h₁ | exact h₂)

set_option maxHeartbeats 800000 in
private theorem continuousAt_stefanGaussian_potential
    {k : ℝ} (hk : 0 ≤ k) {a g : ℝ → ℝ} (ha : Continuous a) (hgm : Measurable g)
    (hgc : ContinuousOn g (Ioi 0))
    (hgI : ∀ T > 0, IntervalIntegrable (fun r ↦ |g r|) volume 0 T)
    {t x : ℝ} (ht : 0 < t) :
    ContinuousAt (fun q : ℝ × ℝ ↦ ∫ r in (0 : ℝ)..q.1,
      stefanGaussian k (q.1 - r) (q.2 + a q.1 - a r) * g r) (t, x) := by
  let δ := t / 4
  let T := t + δ
  let C := (Real.sqrt (4 * Real.pi))⁻¹
  let F (q : ℝ × ℝ) (r : ℝ) := stefanGaussian k (q.1 - r) (q.2 + a q.1 - a r) * g r
  let N (q : ℝ × ℝ) (h : ℝ) := F q (q.1 - h)
  let G (q : ℝ × ℝ) := (Iic (q.1 - δ)).indicator (F q)
  have hδ : 0 < δ := div_pos ht (by norm_num)
  have hT : 0 < T := add_pos ht hδ
  have htl : 0 < t - δ := by dsimp [δ]; linarith
  have hwindow : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, x), t - δ < q.1 ∧ q.1 < T :=
    (continuousAt_const.eventually_lt continuous_fst.continuousAt (sub_lt_self t hδ)).and
      (continuous_fst.continuousAt.eventually_lt continuousAt_const (lt_add_of_pos_right t hδ))
  have hfM (q : ℝ × ℝ) : Measurable (F q) := by unfold F stefanGaussian heatGaussian; fun_prop
  have hnM (q : ℝ × ℝ) : Measurable (N q) :=
    (hfM q).comp (measurable_const.sub measurable_id)
  have hN (q : ℝ × ℝ) (h : ℝ) :
      N q h = stefanGaussian k h (q.2 + a q.1 - a (q.1 - h)) * g (q.1 - h) := by
    dsimp [N, F]
    rw [sub_sub_cancel]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := δ) (b := T)).exists_bound_of_continuousOn
    (hgc.mono fun _ hr ↦ hδ.trans_le hr.1)
  have hN_bound (q : ℝ × ℝ) (hq : t - δ < q.1 ∧ q.1 < T) {h : ℝ} (hh : h ∈ Ioc 0 δ) :
      ‖N q h‖ ≤ (C * M) * (Real.sqrt h)⁻¹ := by
    have hr : q.1 - h ∈ Icc δ T := by
      constructor
      · linarith only [hq.1, hh.2, hδ, show t = 4 * δ by dsimp [δ]; ring]
      · exact (sub_le_self _ hh.1.le).trans hq.2.le
    rw [hN, norm_mul, Real.norm_of_nonneg (stefanGaussian_nonneg _ _ _), mul_right_comm]
    exact mul_le_mul (stefanGaussian_le_of_time_le _ hk hh.1 le_rfl) (hM _ hr)
      (norm_nonneg _) (by dsimp [C]; positivity)
  have hNBI : IntegrableOn (fun h : ℝ ↦ (C * M) * (Real.sqrt h)⁻¹) (Ioc 0 δ) :=
    ((intervalIntegrable_inv_sqrt_of_nonneg hδ.le).const_mul (C * M)).1
  have hNI (q : ℝ × ℝ) (hq : t - δ < q.1 ∧ q.1 < T) :
      IntervalIntegrable (N q) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le]
    exact hNBI.mono' (hnM q).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hh ↦ hN_bound q hq hh)
  let K := C * (Real.sqrt δ)⁻¹
  have hFBI : IntegrableOn (fun r ↦ K * |g r|) (Ioc 0 T) :=
    ((hgI T hT).const_mul K).1
  have hF_bound (q : ℝ × ℝ) {r : ℝ} (hr : r ≤ q.1 - δ) :
      ‖F q r‖ ≤ K * |g r| := by
    have hlag : δ ≤ q.1 - r := by linarith
    simp only [F, norm_mul, Real.norm_of_nonneg (stefanGaussian_nonneg _ _ _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (stefanGaussian_le_of_time_le _ hk hδ hlag) (abs_nonneg _)
  have hFI (q : ℝ × ℝ) (hq : t - δ < q.1 ∧ q.1 < T) :
      IntervalIntegrable (F q) volume 0 (q.1 - δ) := by
    have hqδ : 0 ≤ q.1 - δ := by linarith only [htl, hq.1, show t = 4 * δ by dsimp [δ]; ring]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hqδ]
    refine (hFBI.mono_set (Ioc_subset_Ioc_right (by linarith only [hq.2, hδ]))).mono'
      (hfM q).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hr ↦ hF_bound q hr.2)
  have hsplit (q : ℝ × ℝ) (hq : t - δ < q.1 ∧ q.1 < T) :
      (∫ r in (0 : ℝ)..q.1, F q r) =
        (∫ r in Ioc 0 T, G q r) + ∫ h in Ioc 0 δ, N q h := by
    have hqδ : 0 ≤ q.1 - δ := by linarith only [htl, hq.1, show t = 4 * δ by dsimp [δ]; ring]
    have hnF : IntervalIntegrable (F q) volume (q.1 - δ) q.1 := by
      simpa only [N, sub_zero, sub_sub_cancel] using ((hNI q hq).comp_sub_left q.1).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals (hFI q hq) hnF]
    have hFar : (∫ r in (0 : ℝ)..q.1 - δ, F q r) = ∫ r in Ioc 0 T, G q r := by
      have he : Ioc 0 (q.1 - δ) = Ioc 0 T ∩ Iic (q.1 - δ) := by
        ext r
        exact ⟨fun hr ↦ ⟨⟨hr.1, by linarith only [hr.2, hq.2, hδ]⟩, hr.2⟩,
          fun hr ↦ ⟨hr.1.1, hr.2⟩⟩
      simp only [G, intervalIntegral.integral_of_le hqδ, setIntegral_indicator measurableSet_Iic, ← he]
    have hNear : (∫ r in q.1 - δ..q.1, F q r) = ∫ h in Ioc 0 δ, N q h := by
      rw [← intervalIntegral.integral_of_le hδ.le]
      simp only [N, intervalIntegral.integral_comp_sub_left, sub_zero]
    rw [hFar, hNear]
  have hFCont : ContinuousAt (fun q ↦ ∫ r in Ioc 0 T, G q r) (t, x) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r ↦ K * |g r|) ?_ ?_ hFBI ?_
    · exact .of_forall fun q ↦ ((hfM q).indicator measurableSet_Iic).aestronglyMeasurable
    · apply Eventually.of_forall
      intro q
      apply Eventually.of_forall
      intro r
      by_cases hr : r ≤ q.1 - δ
      · simpa only [G, indicator_of_mem (show r ∈ Iic (q.1 - δ) from hr)] using hF_bound q hr
      · simp only [G, indicator_of_notMem (show r ∉ Iic (q.1 - δ) from hr), norm_zero]
        exact mul_nonneg (by dsimp [K, C]; positivity) (abs_nonneg _)
    · filter_upwards [(volume.restrict (Ioc 0 T)).ae_ne (t - δ)] with r hr
      have hcut : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 - δ) (t, x) := by fun_prop
      rcases lt_or_gt_of_ne hr with hr | hr
      · have he := continuousAt_const.eventually_lt hcut hr
        have hLag : 0 < t - r := by linarith only [hr, hδ]
        have hmap : Continuous (fun q : ℝ × ℝ ↦ (q.1 - r, q.2 + a q.1 - a r)) := by fun_prop
        have hFpt : ContinuousAt (F · r) (t, x) :=
          (((continuousAt_stefanGaussian k hLag).comp (x := (t, x)) hmap.continuousAt).mul_const _)
        simp only [G, indicator_of_mem (show r ∈ Iic ((t, x).1 - δ) from hr.le)]
        exact hFpt.tendsto.congr' (he.mono fun q hq ↦
          (indicator_of_mem (show r ∈ Iic (q.1 - δ) from hq.le) _).symm)
      · have he := hcut.eventually_lt continuousAt_const hr
        simp only [G, indicator_of_notMem (show r ∉ Iic ((t, x).1 - δ) from not_le.mpr hr)]
        exact tendsto_const_nhds.congr' (he.mono fun q hq ↦
          (indicator_of_notMem (show r ∉ Iic (q.1 - δ) from not_le.mpr hq) _).symm)
  have hNCont : ContinuousAt (fun q ↦ ∫ h in Ioc 0 δ, N q h) (t, x) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun h ↦ (C * M) * (Real.sqrt h)⁻¹)
      ?_ ?_ hNBI ?_
    · exact .of_forall fun q ↦ (hnM q).aestronglyMeasurable
    · exact hwindow.mono fun q hq ↦
        ae_restrict_of_forall_mem measurableSet_Ioc fun _ hh ↦ hN_bound q hq hh
    · apply ae_restrict_of_forall_mem measurableSet_Ioc
      intro h hh
      have hLag : Continuous (fun q : ℝ × ℝ ↦ (h, q.2 + a q.1 - a (q.1 - h))) := by fun_prop
      have hlagpos : 0 < t - h := htl.trans_le (sub_le_sub_left hh.2 t)
      have hgAt : ContinuousAt g (t - h) :=
        (hgc _ hlagpos).continuousAt (Ioi_mem_nhds hlagpos)
      have hmap : Continuous (fun q : ℝ × ℝ ↦ q.1 - h) := by fun_prop
      simp only [hN]
      exact (((continuousAt_stefanGaussian k hh.1).comp (x := (t, x)) hLag.continuousAt).mul
        (hgAt.comp (x := (t, x)) hmap.continuousAt)).tendsto
  change ContinuousAt (fun q : ℝ × ℝ ↦ ∫ r in (0 : ℝ)..q.1, F q r) (t, x)
  exact (hFCont.add hNCont).congr (hwindow.mono fun q hq ↦ (hsplit q hq).symm)

set_option maxHeartbeats 2000000 in
/-- Joint continuity of the exact Gaussian velocity profile at every
positive time, on both sides of the interface. -/
theorem continuousAt_logStockStefanProfile {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ logStockStefanProfile p b (diffusionDiscountRate p) q.1 q.2)
      (t, x) := by
  let k := diffusionDiscountRate p
  let a := logStockBoundary p b
  let A := fun s : ℝ ↦ a (max s 0)
  let g := deriv A
  have ha : Continuous A := (continuousOn_logStockBoundary hb).comp_continuous
    (continuous_id.max continuous_const) (fun s ↦ (show 0 ≤ max s 0 from le_max_right s 0))
  have ha_eq {s : ℝ} (hs : 0 ≤ s) : A s = a s := by simp [A, max_eq_left hs]
  have hg_eq {s : ℝ} (hs : 0 < s) : g s = deriv a s := by
    have he : A =ᶠ[𝓝 s] a := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      exact ha_eq (show 0 < r from hr).le
    exact he.deriv_eq
  have hgC : ContinuousOn g (Ioi 0) := hc.congr fun _ hr ↦ hg_eq hr
  have hgI (T : ℝ) (hT : 0 < T) : IntervalIntegrable (fun r ↦ |g r|) volume 0 T := by
    refine (intervalIntegrable_abs_deriv_logStockBoundary hb hDiff hT.le).1.congr_uIoo ?_
    rw [uIoo_of_le hT.le]
    exact fun _ hr ↦ congrArg abs (hg_eq hr.1).symm
  have hk : 0 ≤ k := (div_pos p.rate_pos (diffusionTimeScale_pos p)).le
  have hKmap : Continuous (fun q : ℝ × ℝ ↦ (q.1, A q.1 + q.2)) := by fun_prop
  have hK : ContinuousAt (fun q : ℝ × ℝ ↦ stefanGaussian k q.1 (A q.1 + q.2)) (t, x) := by
    change ContinuousAt ((fun r : ℝ × ℝ ↦ stefanGaussian k r.1 r.2) ∘
      (fun q : ℝ × ℝ ↦ (q.1, A q.1 + q.2))) (t, x)
    exact (continuousAt_stefanGaussian k (x := A t + x) ht).comp_of_eq hKmap.continuousAt rfl
  let P (q : ℝ × ℝ) := ∫ r in (0 : ℝ)..q.1, stefanGaussian k (q.1 - r) (q.2 + A q.1 - A r) * g r
  have hP : ContinuousAt P (t, x) :=
    continuousAt_stefanGaussian_potential hk ha (measurable_deriv A) hgC hgI ht
  have he (q : ℝ × ℝ) (hq : 0 < q.1) :
      stefanGaussian k q.1 (A q.1 + q.2) + k * P q =
        logStockStefanProfile p b (diffusionDiscountRate p) q.1 q.2 := by
    rw [ha_eq hq.le, logStockStefanProfile, stefanProfile]
    have hp : P q = ∫ h in (0 : ℝ)..q.1,
        stefanSource k (fun h ↦ a q.1 - a (max (q.1 - h) 0)) (fun h ↦ deriv a (q.1 - h)) q.2 h := by
      calc
        P q = ∫ h in (0 : ℝ)..q.1, stefanGaussian k (q.1 - (q.1 - h))
            (q.2 + A q.1 - A (q.1 - h)) * g (q.1 - h) := by
          simpa only [P, sub_self, sub_zero] using
            (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := q.1)
              (fun r ↦ stefanGaussian k (q.1 - r) (q.2 + A q.1 - A r) * g r) q.1).symm
        _ = _ := by
          apply intervalIntegral.integral_congr_Ioo_of_le hq.le
          intro h hh
          have hlag := sub_pos.mpr hh.2
          simp only [sub_sub_cancel, hg_eq hlag, ha_eq hq.le, ha_eq hlag.le,
            stefanSource, max_eq_left hlag.le]
          have harg : q.2 + a q.1 - a (q.1 - h) = q.2 + (a q.1 - a (q.1 - h)) := by ring
          rw [harg]
    rw [hp]
  exact (hK.add (hP.const_mul k)).congr
    ((continuousAt_const.eventually_lt continuous_fst.continuousAt ht).mono he)

/-- The Gaussian velocity profile has zero value at the interface. -/
theorem logStockStefanProfile_zero_at_interface {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) : logStockStefanProfile p b (diffusionDiscountRate p) t 0 = 0 := by
  let v := logStockStefanProfile p b (diffusionDiscountRate p) t
  have hmap : Continuous (fun y : ℝ ↦ (t, y)) := by fun_prop
  have hv : ContinuousAt v 0 :=
    (continuousAt_logStockStefanProfile hb hDiff hc ht 0).comp (x := 0) hmap.continuousAt
  have h₁ : Tendsto v (𝓝[Iio 0] 0) (𝓝 (v 0)) := hv.tendsto.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto v (𝓝[Iio 0] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with y hy
    exact (logStockStefanProfile_eq_zero_of_neg hb hDiff ht hy).symm
  exact tendsto_nhds_unique h₁ h₂

end AmericanPut
