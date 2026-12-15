import AmericanPut.Analysis.StefanProfileTail

/-!
# Interior continuity of the Gaussian velocity derivative

At an interior point the newest Gaussian sources stay a positive
spatial distance away, giving a uniform integrable derivative bound.
-/

namespace AmericanPut

open Filter MeasureTheory Metric Set
open scoped Topology

private theorem continuousAt_stefanGaussian_spatialDeriv (k : ℝ) {h x : ℝ} (hh : 0 < h) :
    ContinuousAt (fun q : ℝ × ℝ ↦ deriv (stefanGaussian k q.1) q.2) (h, x) := by
  have h₁ : Real.sqrt (4 * Real.pi * h) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h₂ : 4 * h ≠ 0 := (by positivity : 0 < 4 * h).ne'
  have h₃ : 2 * h ≠ 0 := (by positivity : 0 < 2 * h).ne'
  simp_rw [(hasDerivAt_stefanGaussian_space _ _ _).deriv]
  unfold stefanGaussian heatGaussian
  fun_prop (disch := first | exact h₁ | exact h₂ | exact h₃)

set_option maxHeartbeats 1200000 in
/-- The derivative integral for the source layer is jointly continuous
in time and space in the open half-line. -/
theorem continuousAt_stefanSource_spatialDeriv {a g : ℝ → ℝ} (ha : Continuous a)
    (hgM : Measurable g) (hDensity : ∀ T > 0, IntegrableOn (fun r ↦ |g r|) (Ioo 0 T))
    {k s y : ℝ} (hk : 0 ≤ k) (hs : 0 < s) (hy : 0 < y) :
    ContinuousAt (fun q : ℝ × ℝ ↦ ∫ r in Ioo (0 : ℝ) q.1,
      deriv (stefanGaussian k (q.1 - r)) (q.2 + a q.1 - a r) * g r) (s, y) := by
  let T := s + 1
  let C₀ := (Real.sqrt (4 * Real.pi))⁻¹
  let F (q : ℝ × ℝ) (r : ℝ) := deriv (stefanGaussian k (q.1 - r)) (q.2 + a q.1 - a r) * g r
  let G (q : ℝ × ℝ) := (Iio q.1).indicator (F q)
  let Z (v : (ℝ × ℝ) × ℝ) := v.1.2 + a v.1.1 - a (v.1.1 - v.2) + (k - 1) * v.2
  have hFM (q : ℝ × ℝ) : Measurable (F q) := by
    simp_rw [F, (hasDerivAt_stefanGaussian_space _ _ _).deriv]
    unfold stefanGaussian heatGaussian
    fun_prop
  have hT : s < T := by dsimp [T]; linarith
  have hTpos := hs.trans hT
  have hqT : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, y), q.1 < T :=
    continuous_fst.continuousAt.eventually_lt continuousAt_const hT
  have hz : Continuous Z := by unfold Z; fun_prop
  have hzy : Z ((s, y), 0) = y := by simp [Z]
  have hzSmall : {v | y / 2 < Z v} ∈ 𝓝 ((s, y), (0 : ℝ)) :=
    hz.continuousAt (Ioi_mem_nhds (show y / 2 < Z ((s, y), 0) by rw [hzy]; linarith))
  obtain ⟨δ, hδ, hδz⟩ := Metric.mem_nhds_iff.mp hzSmall
  let C := 32 * C₀ * Real.sqrt T / (y / 2) ^ 3 + C₀ / δ
  have hC : 0 ≤ C := by dsimp [C, C₀]; positivity
  have hseparation (q : ℝ × ℝ) {r : ℝ} (hq : q ∈ ball (s, y) δ) (hr : 0 < q.1 - r)
      (hrδ : q.1 - r < δ) : y / 2 ≤ |q.2 + a q.1 - a r + (k - 1) * (q.1 - r)| := by
    have hzB : (q, q.1 - r) ∈ ball ((s, y), 0) δ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨hq, ?_⟩
      change dist (q.1 - r) 0 < δ
      rwa [Real.dist_eq, sub_zero, abs_of_pos hr]
    have h := hδz hzB
    change y / 2 < Z (q, q.1 - r) at h
    simp only [Z, sub_sub_cancel] at h
    exact h.le.trans (le_abs_self _)
  have hBound (q : ℝ × ℝ) (hq : q ∈ ball (s, y) δ) (hqT : q.1 < T)
      {r : ℝ} (hr : r ∈ Ioo 0 T) : ‖G q r‖ ≤ C * |g r| := by
    by_cases hqr : r < q.1
    · simp only [G, indicator_of_mem (show r ∈ Iio q.1 from hqr), F, norm_mul, Real.norm_eq_abs (g r)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have hh := sub_pos.mpr hqr
      by_cases hrδ : q.1 - r < δ
      · exact (abs_deriv_stefanGaussian_le_inv_cube hk hh
          ((sub_le_self _ hr.1.le).trans hqT.le) (by positivity)
          (hseparation q hq hh hrδ)).trans (le_add_of_nonneg_right (by dsimp [C₀]; positivity))
      · rw [Real.norm_eq_abs]
        exact (abs_deriv_stefanGaussian_le_of_time_le _ hk hδ (le_of_not_gt hrδ)).trans
          (le_add_of_nonneg_left (by dsimp [C₀]; positivity))
    · simp only [G, indicator_of_notMem (show r ∉ Iio q.1 from hqr), norm_zero]
      exact mul_nonneg hC (abs_nonneg _)
  have hVol := hDensity T hTpos
  have hGCont : ContinuousAt (fun q ↦ ∫ r in Ioo (0 : ℝ) T, G q r) (s, y) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r ↦ C * |g r|) ?_ ?_
      (hVol.const_mul C) ?_
    · exact .of_forall fun q ↦ ((hFM q).indicator measurableSet_Iio).aestronglyMeasurable
    · filter_upwards [ball_mem_nhds (s, y) hδ, hqT] with q hq hq'
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun _ hr ↦ hBound q hq hq' hr
    · filter_upwards [(volume.restrict (Ioo 0 T)).ae_ne s] with r hr
      rcases lt_or_gt_of_ne hr with hr | hr
      · have hqr : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, y), r < q.1 :=
          continuousAt_const.eventually_lt continuous_fst.continuousAt hr
        have hmap : Continuous (fun q : ℝ × ℝ ↦ (q.1 - r, q.2 + a q.1 - a r)) := by fun_prop
        have hFCont : ContinuousAt (F · r) (s, y) :=
          ((continuousAt_stefanGaussian_spatialDeriv k (sub_pos.mpr hr)).comp_of_eq
            hmap.continuousAt rfl).mul_const _
        simp only [G, indicator_of_mem (show r ∈ Iio (s, y).1 from hr)]
        exact hFCont.tendsto.congr' (hqr.mono fun q hq ↦
          (indicator_of_mem (show r ∈ Iio q.1 from hq) _).symm)
      · have hqr : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, y), q.1 < r :=
          continuous_fst.continuousAt.eventually_lt continuousAt_const hr
        simp only [G, indicator_of_notMem (show r ∉ Iio (s, y).1 from not_lt.mpr hr.le)]
        exact tendsto_const_nhds.congr' (hqr.mono fun q hq ↦
          (indicator_of_notMem (show r ∉ Iio q.1 from not_lt.mpr hq.le) _).symm)
  have hFixed (q : ℝ × ℝ) (hq : q.1 ≤ T) :
      (∫ r in Ioo (0 : ℝ) q.1, F q r) = ∫ r in Ioo (0 : ℝ) T, G q r := by
    have hset : Ioo (0 : ℝ) q.1 = Ioo 0 T ∩ Iio q.1 := by
      ext r
      exact ⟨fun hr ↦ ⟨⟨hr.1, hr.2.trans_le hq⟩, hr.2⟩, fun hr ↦ ⟨hr.1.1, hr.2⟩⟩
    simp only [G, setIntegral_indicator measurableSet_Iio, ← hset]
  apply hGCont.congr
  exact hqT.mono fun q hq ↦ (hFixed q hq.le).symm

set_option maxHeartbeats 1200000 in
/-- Joint continuity in time and space of the first spatial derivative
on the open continuation half-line. -/
theorem continuousAt_deriv_logStockStefanProfile_interior {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    {k s y : ℝ} (hk : 0 ≤ k) (hs : 0 < s) (hy : 0 < y) :
    ContinuousAt (fun q : ℝ × ℝ ↦ deriv (logStockStefanProfile p b k q.1) q.2) (s, y) := by
  let a := logStockBoundary p b
  let A (r : ℝ) := a (max r 0)
  let g := deriv a
  have hA : Continuous A := (continuousOn_logStockBoundary hb).comp_continuous
    (f := fun r : ℝ ↦ max r 0) (by fun_prop) (fun _ ↦ mem_Ici.mpr (le_max_right _ _))
  have hGCont := continuousAt_stefanSource_spatialDeriv hA (measurable_deriv a)
    (fun T hT ↦ (intervalIntegrable_abs_deriv_logStockBoundary hb hDiff hT.le).1.1.mono_set
      Ioo_subset_Ioc_self) hk hs hy
  have hShift : Continuous (fun q : ℝ × ℝ ↦ (q.1, A q.1 + q.2)) := by fun_prop
  have hInit : ContinuousAt (fun q : ℝ × ℝ ↦ deriv (stefanGaussian k q.1) (A q.1 + q.2)) (s, y) := by
    change ContinuousAt ((fun q : ℝ × ℝ ↦ deriv (stefanGaussian k q.1) q.2) ∘
      (fun q : ℝ × ℝ ↦ (q.1, A q.1 + q.2))) (s, y)
    exact (continuousAt_stefanGaussian_spatialDeriv k hs).comp_of_eq hShift.continuousAt rfl
  apply (hInit.add (hGCont.const_mul k)).congr
  filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hs,
    continuousAt_const.eventually_lt continuous_snd.continuousAt hy] with q hq₁ hq₂
  change deriv (stefanGaussian k q.1) (A q.1 + q.2) + k * (∫ r in Ioo (0 : ℝ) q.1,
    deriv (stefanGaussian k (q.1 - r)) (q.2 + A q.1 - A r) * g r) =
    deriv (logStockStefanProfile p b k q.1) q.2
  rw [deriv_logStockStefanProfile_eq_source_time_of_pos hb hDiff hk hq₁ hq₂]
  simp only [A, a, g, max_eq_left hq₁.le]

end AmericanPut
