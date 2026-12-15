import AmericanPut.Analysis.StefanLayerRestart

/-!
# Restart of a weighted Gaussian source layer
-/

namespace AmericanPut

open MeasureTheory Set
open scoped Interval

/-- The source layer in coordinates translated by the wall (a). -/
noncomputable def stefanSourceLayer (a f : ℝ → ℝ) (k t y : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, stefanGaussian k (t - r) (y + a t - a r) * f r

set_option maxHeartbeats 1600000 in
/-- An independently weighted Gaussian layer satisfies the restarted heat
Duhamel equation. Pulses before the base time enter through its initial trace. -/
theorem stefanSourceLayer_eq_heatDuhamel_from_time
    {a g f : ℝ → ℝ} (haM : Measurable a) (hgM : Measurable g) (hfM : Measurable f)
    {k s t M : ℝ} (hs : 0 < s) (hst : s < t) (hk : 0 ≤ k) (hM : 0 ≤ M) (y : ℝ)
    (ha : ContinuousOn a (Icc 0 t)) (hDiff : ∀ u ∈ Ioo 0 t, HasDerivAt a (g u) u)
    (hg : IntervalIntegrable (fun r ↦ |g r|) volume 0 t)
    (hf : IntervalIntegrable (fun r ↦ |f r|) volume 0 t)
    (hlocal : ∀ r ∈ Ioc (t / 2) t, |g r| + |f r| ≤ M) :
    IntervalIntegrable (fun u ↦ ∫ x : ℝ, heatForcingKernel k (k - 1 + g u) (t - u) y x *
      stefanSourceLayer a f k u x) volume s t ∧
    stefanSourceLayer a f k t y =
      (∫ x : ℝ, heatGaussian (t - s) (y - x) * stefanSourceLayer a f k s x) +
        (∫ r in s..t, heatGaussian (t - r) y * f r) +
        ∫ u in s..t, ∫ x : ℝ,
          heatForcingKernel k (k - 1 + g u) (t - u) y x * stefanSourceLayer a f k u x := by
  have ht := hs.trans hst
  let F (r u : ℝ) := stefanPulseForcing a g k t y r u * f r
  let G (q : ℝ × ℝ) := if q.1 < q.2 then F q.1 q.2 else 0
  let R (u : ℝ) := ∫ r in (0 : ℝ)..u, F r u
  let J (u : ℝ) := ∫ x : ℝ, heatForcingKernel k (k - 1 + g u) (t - u) y x *
    stefanSourceLayer a f k u x
  let H (r : ℝ) := heatGaussian (t - r) y * f r
  have hGI : Integrable G ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) :=
    integrable_stefanPulseForcing_layer_of_weight haM hgM hfM ht hk hM y hg.1 hf.1 hlocal
  have hsSet : Ioc (0 : ℝ) s ⊆ Ioc 0 t := Ioc_subset_Ioc_right hst.le
  have hsRestrict : volume.restrict (Ioc (0 : ℝ) s) ≤ volume.restrict (Ioc 0 t) :=
    Measure.restrict_mono hsSet le_rfl
  have hGIs : Integrable G ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 s))) :=
    hGI.mono_measure (Measure.prod_mono hsRestrict hsRestrict)
  have hColₛ := (intervalIntegrable_triangle_rows hs.le hGIs).2
  obtain ⟨hRₜ, hColₜ⟩ := intervalIntegrable_triangle_rows ht.le hGI
  have hg' : IntervalIntegrable g volume 0 t := hg.mono_fun hgM.aestronglyMeasurable
    (Filter.Eventually.of_forall fun r ↦ by simp only [Real.norm_eq_abs, abs_abs, le_rfl])
  have hHₜ : IntervalIntegrable H volume 0 t :=
    intervalIntegrable_heatGaussian_source hfM ht hf
      (fun r hr ↦ (le_add_of_nonneg_left (abs_nonneg (g r))).trans (hlocal r hr)) y
  have hInitialSet : uIcc (0 : ℝ) s ⊆ uIcc 0 t := by
    rw [uIcc_of_le hs.le, uIcc_of_le ht.le]
    exact Icc_subset_Icc_right hst.le
  have hFinalSet : uIcc s t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hst.le, uIcc_of_le ht.le]
    exact Icc_subset_Icc_left hs.le
  have hHₛ := hHₜ.mono_set hInitialSet
  have hJ u (hu : u ∈ Ioo (0 : ℝ) t) : J u = R u := by
    let K := heatForcingKernel k (k - 1 + g u) (t - u) y
    have hKM := measurable_heatForcingKernel k (k - 1 + g u) (t - u) y
    have hK := norm_heatForcingKernel_le (sub_pos.mpr hu.2) k (k - 1 + g u) y
    change (∫ x : ℝ, K x * (∫ r in (0 : ℝ)..u,
      stefanGaussian k (u - r) (x + a u - a r) * f r)) = R u
    rw [integral_mul_stefanSourceLayer haM hfM hKM hu.1 hk hK
      (hf.1.mono_set (Ioc_subset_Ioc_right hu.2.le))]
    apply intervalIntegral.integral_congr_Ioo_of_le hu.1.le
    intro r hr
    exact congrArg (· * f r) (stefanPulseForcing_eq_heatForcingKernel hr.2 hu.2
      (a := a) (g := g) (k := k) (y := y)).symm
  have hJₜ : IntervalIntegrable J volume 0 t := by
    refine hRₜ.congr_uIoo ?_
    rw [uIoo_of_le ht.le]
    exact fun u hu ↦ (hJ u hu).symm
  have hPulse r (hr : r ∈ Ioo (0 : ℝ) s) :
      pulseAtBase a k t y r s = heatGaussian (t - r) y + ∫ u in r..s, stefanPulseForcing a g k t y r u := by
    have hsub : Icc r s ⊆ Icc 0 t := Icc_subset_Icc hr.1.le hst.le
    refine pulseAtBase_eq_integral hr.2.le (ha.mono hsub)
      (fun u hu ↦ hDiff u ⟨hr.1.trans hu.1, hu.2.trans hst⟩) (hg'.mono_set ?_)
    rwa [uIcc_of_le hr.2.le, uIcc_of_le ht.le]
  have hPulseSum :
      (∫ r in (0 : ℝ)..s, pulseAtBase a k t y r s * f r) =
      (∫ r in (0 : ℝ)..s, H r) + ∫ u in (0 : ℝ)..s, R u := by
    rw [show (∫ u in (0 : ℝ)..s, R u) = ∫ r in (0 : ℝ)..s, ∫ u in r..s, F r u from
      (intervalIntegral_triangle_swap hs.le hGIs).symm, ← intervalIntegral.integral_add hHₛ hColₛ]
    apply intervalIntegral.integral_congr_Ioo_of_le hs.le
    intro r hr
    change pulseAtBase a k t y r s * f r = H r + ∫ u in r..s, F r u
    rw [hPulse r hr]
    simp only [add_mul, H, F, intervalIntegral.integral_mul_const]
  have hConvolution :
      (∫ x : ℝ, heatGaussian (t - s) (y - x) * stefanSourceLayer a f k s x) =
        (∫ r in (0 : ℝ)..s, H r) + ∫ u in (0 : ℝ)..s, J u := by
    let K := fun x : ℝ ↦ heatGaussian (t - s) (y - x)
    have hKM : Measurable K := by unfold K heatGaussian; fun_prop
    have hK x := heatGaussian_bound (sub_pos.mpr hst) (y - x)
    unfold stefanSourceLayer
    rw [integral_mul_stefanSourceLayer haM hfM hKM hs hk hK (hf.1.mono_set hsSet)]
    have hEarlier : (∫ r in (0 : ℝ)..s, (∫ x : ℝ, K x *
        stefanGaussian k (s - r) (x + a s - a r)) * f r) =
        ∫ r in (0 : ℝ)..s, pulseAtBase a k t y r s * f r := by
      apply intervalIntegral.integral_congr_Ioo_of_le hs.le
      intro r hr
      exact congrArg (· * f r) (integral_heatGaussian_pulse_at_base (a := a) (k := k) hst hr.2 y)
    rw [hEarlier, hPulseSum]
    congr 1
    exact intervalIntegral.integral_congr_Ioo_of_le hs.le fun u hu ↦
      (hJ u ⟨hu.1, hu.2.trans hst⟩).symm
  have hFull : stefanSourceLayer a f k t y =
      (∫ r in (0 : ℝ)..t, H r) + ∫ u in (0 : ℝ)..t, J u := by
    have hJR : (∫ u in (0 : ℝ)..t, J u) = ∫ u in (0 : ℝ)..t, R u :=
      intervalIntegral.integral_congr_Ioo_of_le ht.le hJ
    rw [hJR, show (∫ u in (0 : ℝ)..t, R u) = ∫ r in (0 : ℝ)..t, ∫ u in r..t, F r u from
      (intervalIntegral_triangle_swap ht.le hGI).symm, ← intervalIntegral.integral_add hHₜ hColₜ]
    apply intervalIntegral.integral_congr_Ioo_of_le ht.le
    intro r hr
    have hsub : Icc r t ⊆ Icc 0 t := Icc_subset_Icc_left hr.1.le
    have hDiff' u (hu : u ∈ Ioo r t) : HasDerivAt a (g u) u :=
      hDiff u ⟨hr.1.trans hu.1, hu.2⟩
    have hg'' : IntervalIntegrable g volume r t :=
      hg'.mono_set (by rw [uIcc_of_le hr.2.le, uIcc_of_le ht.le]; exact hsub)
    change stefanGaussian k (t - r) (y + a t - a r) * f r =
      heatGaussian (t - r) y * f r + ∫ u in r..t, F r u
    rw [stefanGaussian_pulse_eq_integral_forcing hr.2 (ha.mono hsub) hDiff' hg'' k y]
    simp only [add_mul, F, intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_add_adjacent_intervals hHₛ (hHₜ.mono_set hFinalSet),
    ← intervalIntegral.integral_add_adjacent_intervals (hJₜ.mono_set hInitialSet) (hJₜ.mono_set hFinalSet)]
      at hFull
  refine ⟨hJₜ.mono_set hFinalSet, ?_⟩
  rw [hFull, hConvolution]
  change _ = _ + _ + ∫ u in s..t, J u
  ring

end AmericanPut
