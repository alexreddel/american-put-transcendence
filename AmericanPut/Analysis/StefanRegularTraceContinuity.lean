import AmericanPut.Analysis.StefanLayerTrace

/-!
# Continuity of the regular part of the Stefan trace

The source velocity is kept in calendar coordinates, so its measurability
and local boundedness suffice. The contribution near the moving time endpoint
is uniformly small by the integrable inverse-square-root estimate.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

/-- The regular spatial Gaussian derivative in calendar-time source coordinates. -/
noncomputable def regularTraceKernel (k : ℝ) (a : ℝ → ℝ) (s r : ℝ) : ℝ :=
  -((a s - a r + (k - 1) * (s - r)) / (2 * (s - r))) * stefanGaussian k (s - r) (a s - a r)

private theorem continuousAt_regularTraceKernel {k s r : ℝ} {a : ℝ → ℝ}
    (ha : Continuous a) (hr : r < s) : ContinuousAt (fun t ↦ regularTraceKernel k a t r) s := by
  have hlag : 0 < s - r := sub_pos.mpr hr
  have harg : 0 < 4 * Real.pi * (s - r) := by positivity
  have hsqrt : 0 < Real.sqrt (4 * Real.pi * (s - r)) := Real.sqrt_pos.mpr harg
  unfold regularTraceKernel stefanGaussian heatGaussian
  fun_prop (disch := positivity)

private theorem norm_regularTraceKernel_far {k s r δ : ℝ} {a : ℝ → ℝ}
    (hk : 0 ≤ k) (hδ : 0 < δ) (hr : δ ≤ s - r) :
    |regularTraceKernel k a s r| ≤ (Real.sqrt (4 * Real.pi))⁻¹ / δ := by
  simpa only [regularTraceKernel, (hasDerivAt_stefanGaussian_space _ _ _).deriv] using
    abs_deriv_stefanGaussian_le_of_time_le (a s - a r) hk hδ hr

private theorem norm_regularTraceKernel_near {k s r A : ℝ} {a : ℝ → ℝ}
    (hk : 0 ≤ k) (hr : r < s) (hA : |a s - a r| ≤ A * (s - r)) :
    |regularTraceKernel k a s r| ≤
      (((A + |k - 1|) / 2) * (Real.sqrt (4 * Real.pi))⁻¹) * (Real.sqrt (s - r))⁻¹ := by
  have hlag := sub_pos.mpr hr
  have hS : |a s - a r + (k - 1) * (s - r)| ≤ (A + |k - 1|) * (s - r) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hlag, add_mul]
    exact add_le_add hA le_rfl
  have hQ : |(a s - a r + (k - 1) * (s - r)) / (2 * (s - r))| ≤ (A + |k - 1|) / 2 := by
    rw [abs_div, abs_of_pos (mul_pos (by norm_num) hlag)]
    refine (div_le_iff₀ (mul_pos (by norm_num) hlag)).2 (hS.trans_eq ?_)
    ring
  unfold regularTraceKernel
  rw [abs_mul, abs_neg, abs_of_nonneg (stefanGaussian_nonneg _ _ _)]
  calc
    _ ≤ (A + |k - 1|) / 2 * ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt (s - r))⁻¹) :=
      mul_le_mul hQ (stefanGaussian_le_of_time_le _ hk hlag le_rfl) (stefanGaussian_nonneg _ _ _)
        ((abs_nonneg _).trans hQ)
    _ = _ := by ring

/-- Continuity of the regular trace with locally Lipschitz displacement and
locally bounded velocity. -/
theorem continuousAt_stefanRegularTraceIntegral {k A M t : ℝ} {a g : ℝ → ℝ}
    (hk : 0 ≤ k) (ht : 0 < t) (hA : 0 ≤ A) (hM : 0 ≤ M) (ha : Continuous a) (hg : Measurable g)
    (hLip : ∀ s ∈ Icc (t / 4) (2 * t), ∀ r ∈ Icc (t / 4) (2 * t),
      |a s - a r| ≤ A * |s - r|)
    (hbound : ∀ r ∈ Icc (t / 4) (2 * t), |g r| ≤ M)
    (hgi : IntervalIntegrable (fun r ↦ |g r|) volume 0 (2 * t)) :
    ContinuousAt (fun s ↦ ∫ r in (0 : ℝ)..s, regularTraceKernel k a s r * g r) t := by
  let K := (((A + |k - 1|) / 2) * (Real.sqrt (4 * Real.pi))⁻¹) * M
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let F := fun s r ↦ regularTraceKernel k a s r * g r
  have hFm (s : ℝ) : Measurable (F s) := by
    have := ha.measurable
    unfold F regularTraceKernel stefanGaussian heatGaussian
    fun_prop
  rw [Metric.continuousAt_iff]
  intro ε hε
  let e := ε / (6 * (K + 1))
  have he : 0 < e := by dsimp [e]; positivity
  let δ := min (t / 8) ((e / 2) ^ 2)
  let u := t - δ
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδt : δ ≤ t / 8 := min_le_left _ _
  have hu : 0 < u := by dsimp [u]; linarith
  have hu₂ : u ≤ 2 * t := by dsimp [u]; linarith
  have hroot : Real.sqrt (2 * δ) ≤ e := by
    have hδe : δ ≤ (e / 2) ^ 2 := min_le_right _ _
    exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg e])).trans_eq (Real.sqrt_sq he.le)
  have hsmall : K * (2 * Real.sqrt (2 * δ)) < ε / 3 := by
    calc
      _ ≤ K * (2 * e) := by gcongr
      _ < (K + 1) * (2 * e) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = _ := by dsimp [e]; field_simp [show K + 1 ≠ 0 by positivity]; ring
  let W := Ioo (t - δ / 2) (t + δ / 2)
  have htW : t ∈ W := ⟨by linarith, by linarith⟩
  have hpos (s : ℝ) (hs : s ∈ W) : u < s := by dsimp [u]; linarith [hs.1]
  have hs₂ (s : ℝ) (hs : s ∈ W) : s ≤ 2 * t := by linarith [hs.2]
  let K' := (Real.sqrt (4 * Real.pi))⁻¹ / (δ / 2)
  have hIO : IntervalIntegrable (fun r ↦ K' * |g r|) volume 0 u :=
    (hgi.mono_set (uIcc_subset_uIcc_left (x := u) (by
      rw [uIcc_of_le (show 0 ≤ 2 * t by positivity)]
      exact ⟨hu.le, hu₂⟩))).const_mul K'
  have hOB (s r : ℝ) (hs : s ∈ W) (hr : r ∈ Ioc 0 u) : ‖F s r‖ ≤ K' * |g r| := by
    simp only [F, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_regularTraceKernel_far hk (by positivity)
      (by dsimp [u] at hr; linarith [hs.1, hr.2])) (abs_nonneg _)
  have hOI (s : ℝ) (hs : s ∈ W) : IntervalIntegrable (F s) volume 0 u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le]
    refine hIO.1.mono' (hFm s).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hOB s r hs hr
  have hOC : ContinuousAt (fun s ↦ ∫ r in (0 : ℝ)..u, F s r) t := by
    refine intervalIntegral.continuousAt_of_dominated_interval (.of_forall fun s ↦ (hFm s).aestronglyMeasurable)
      ?_ hIO ?_
    · have hW : ∀ᶠ s in 𝓝 t, s ∈ W := Ioo_mem_nhds htW.1 htW.2
      exact hW.mono fun s hs ↦ ae_of_all _ fun r hr ↦ hOB s r hs (by rwa [uIoc_of_le hu.le] at hr)
    · refine ae_of_all _ fun r hr ↦ ?_
      rw [uIoc_of_le hu.le] at hr
      exact (continuousAt_regularTraceKernel ha (hr.2.trans_lt (sub_lt_self t hδ))).mul_const _
  have hNB (s h : ℝ) (hs : s ∈ W) (hh : h ∈ Ioc 0 (s - u)) :
      ‖F s (s - h)‖ ≤ K * (Real.sqrt h)⁻¹ := by
    have hr₁ : t / 4 ≤ s - h := by dsimp [u] at hh; linarith [hh.2]
    have hr₂ : s - h ≤ 2 * t := (sub_le_self _ hh.1.le).trans (hs₂ s hs)
    have hs₁ : t / 4 ≤ s := by linarith [hs.1]
    have hLip' : |a s - a (s - h)| ≤ A * (s - (s - h)) := by
      simpa only [sub_sub_cancel, abs_of_pos hh.1] using
        hLip s ⟨hs₁, hs₂ s hs⟩ (s - h) ⟨hr₁, hr₂⟩
    have hNB' := norm_regularTraceKernel_near hk (show s - h < s by linarith [hh.1]) hLip'
    simp only [sub_sub_cancel] at hNB'
    simp only [F, norm_mul, Real.norm_eq_abs]
    have hb := mul_le_mul hNB' (hbound (s - h) ⟨hr₁, hr₂⟩) (abs_nonneg _) (by positivity)
    exact hb.trans_eq (by dsimp [K]; ring)
  have hN (s : ℝ) (hs : s ∈ W) : IntervalIntegrable (F s) volume u s ∧
      ‖∫ r in u..s, F s r‖ < ε / 3 := by
    have hv := sub_pos.mpr (hpos s hs)
    have hv₂ : s - u ≤ 2 * δ := by dsimp [u]; linarith [hs.2]
    have hNI := (intervalIntegrable_inv_sqrt_of_nonneg hv.le).const_mul K
    have hFI : IntervalIntegrable (fun h ↦ F s (s - h)) volume 0 (s - u) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hv.le]
      refine hNI.1.mono' ((hFm s).comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
      exact hNB s h hs hh
    refine ⟨?_, ?_⟩
    · simpa only [sub_zero, sub_sub_cancel] using (hFI.comp_sub_left s).symm
    · have hnorm := intervalIntegral.norm_integral_le_of_norm_le hv.le
        (ae_of_all _ fun h hh ↦ hNB s h hs hh) hNI
      rw [intervalIntegral.integral_comp_sub_left _ s, sub_zero, sub_sub_cancel,
        intervalIntegral.integral_const_mul, integral_inv_sqrt_of_nonneg hv.le] at hnorm
      exact hnorm.trans_lt ((show K * (2 * Real.sqrt (s - u)) ≤ K * (2 * Real.sqrt (2 * δ)) by
        gcongr).trans_lt hsmall)
  rw [Metric.continuousAt_iff] at hOC
  obtain ⟨r, hr, hOC'⟩ := hOC (ε / 3) (by positivity)
  refine ⟨min r (δ / 2), lt_min hr (by positivity), fun s hs ↦ ?_⟩
  have hsd := hs.trans_le (min_le_right r (δ / 2))
  rw [Real.dist_eq, abs_lt] at hsd
  have hsW : s ∈ W := ⟨by linarith [hsd.1], by linarith [hsd.2]⟩
  have hold := hOC' (hs.trans_le (min_le_left r (δ / 2)))
  rw [Real.dist_eq, ← Real.norm_eq_abs] at hold
  change dist (∫ r in (0 : ℝ)..s, F s r) (∫ r in (0 : ℝ)..t, F t r) < ε
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← intervalIntegral.integral_add_adjacent_intervals (hOI s hsW) (hN s hsW).1,
    ← intervalIntegral.integral_add_adjacent_intervals (hOI t htW) (hN t htW).1]
  calc
    _ = ‖((∫ r in (0 : ℝ)..u, F s r) - ∫ r in (0 : ℝ)..u, F t r) +
      ((∫ r in u..s, F s r) - ∫ r in u..t, F t r)‖ := by congr 1; ring
    _ ≤ ‖(∫ r in (0 : ℝ)..u, F s r) - ∫ r in (0 : ℝ)..u, F t r‖ +
      (‖∫ r in u..s, F s r‖ + ‖∫ r in u..t, F t r‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ < ε := by linarith only [hold, (hN s hsW).2, (hN t htW).2]

private theorem stefan_localLipschitz_bounds {a : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hLip : ∀ u v, 0 < u → u < v → ∃ C : ℝ≥0, LipschitzOnWith C a (Icc u v)) :
    ∃ A ≥ 0, (∀ s ∈ Icc (t / 4) (2 * t), ∀ r ∈ Icc (t / 4) (2 * t),
      |a s - a r| ≤ A * |s - r|) ∧ ∀ r ∈ Icc (t / 4) (2 * t), |deriv a r| ≤ A := by
  obtain ⟨C, hC⟩ := hLip (t / 8) (3 * t) (by positivity) (by linarith)
  have hm (r : ℝ) (hr : r ∈ Icc (t / 4) (2 * t)) : t / 8 < r ∧ r < 3 * t := by
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine ⟨C, C.2, ?_, ?_⟩
  · intro s hs r hr
    simpa only [Real.dist_eq] using hC.dist_le_mul s ⟨(hm s hs).1.le, (hm s hs).2.le⟩
      r ⟨(hm r hr).1.le, (hm r hr).2.le⟩
  · intro r hr
    simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitzOn
      (Icc_mem_nhds (hm r hr).1 (hm r hr).2) hC

theorem stefan_elapsed_shift_le_of_locallyLipschitz {a : ℝ → ℝ} {s A : ℝ}
    (hs : 0 < s) (hA : 0 ≤ A) (ha : Antitone a)
    (hL : ∀ q ∈ Icc (s / 4) (2 * s), ∀ r ∈ Icc (s / 4) (2 * s), |a q - a r| ≤ A * |q - r|)
    (k : ℝ) : ∃ B ≥ 0, ∀ h ∈ Ioc 0 s, |a s - a (s - h) + (k - 1) * h| ≤ B * h := by
  let V := a 0 - a s
  let C := max A (V / (s / 2))
  have hV : 0 ≤ V := sub_nonneg.mpr (ha hs.le)
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨C + |k - 1|, add_nonneg hC (abs_nonneg _), fun h hh ↦ ?_⟩
  have hb : |a s - a (s - h)| ≤ C * h := by
    by_cases hn : h ≤ s / 2
    · have hNear := hL s ⟨by linarith, by linarith⟩ (s - h) ⟨by linarith, by linarith [hh.1]⟩
      rw [sub_sub_cancel, abs_of_pos hh.1] at hNear
      exact hNear.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.1.le)
    · rw [abs_of_nonpos (sub_nonpos.mpr (ha (sub_le_self _ hh.1.le)))]
      calc
        _ ≤ V := by dsimp [V]; linarith [ha (sub_nonneg.mpr hh.2)]
        _ = V / (s / 2) * (s / 2) := (div_mul_cancel₀ _ (by positivity)).symm
        _ ≤ V / (s / 2) * h := mul_le_mul_of_nonneg_left (le_of_not_ge hn) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hh.1.le
  calc
    _ ≤ |a s - a (s - h)| + |(k - 1) * h| := abs_add_le _ _
    _ ≤ (C + |k - 1|) * h := by rw [add_mul, abs_mul, abs_of_pos hh.1]; exact add_le_add hb le_rfl

private theorem stefanTraceRegular_eq_calendar {a g : ℝ → ℝ} {k s : ℝ} (ha₀ : a 0 = 0) :
    stefanTraceRegular k s (a s) (fun h ↦ a s - a (s - h)) (fun h ↦ g (s - h)) =
      regularTraceKernel k a s 0 + k * ∫ r in (0 : ℝ)..s, regularTraceKernel k a s r * g r := by
  have hi : (∫ r in (0 : ℝ)..s, regularTraceKernel k a s r * g r) =
      ∫ h in (0 : ℝ)..s, regularTraceKernel k a s (s - h) * g (s - h) := by
    rw [intervalIntegral.integral_comp_sub_left (fun r ↦ regularTraceKernel k a s r * g r) s,
      sub_zero, sub_self]
  rw [hi, regularTraceKernel, ha₀, sub_zero, sub_zero]
  change -((a s + (k - 1) * s) / (2 * s)) * stefanGaussian k s (a s) -
      k * (∫ h in (0 : ℝ)..s, ((a s - a (s - h) + (k - 1) * h) / (2 * h)) *
        (stefanGaussian k h (0 + (a s - a (s - h))) * g (s - h))) =
    -((a s + (k - 1) * s) / (2 * s)) * stefanGaussian k s (a s) +
      k * ∫ h in (0 : ℝ)..s, regularTraceKernel k a s (s - h) * g (s - h)
  have he (h : ℝ) : regularTraceKernel k a s (s - h) * g (s - h) =
      -(((a s - a (s - h) + (k - 1) * h) / (2 * h)) *
        (stefanGaussian k h (0 + (a s - a (s - h))) * g (s - h))) := by
    unfold regularTraceKernel
    rw [sub_sub_cancel, zero_add]
    ring
  simp_rw [he, intervalIntegral.integral_neg, mul_neg, sub_eq_add_neg]

/-- A locally Lipschitz boundary for which the velocity vanishes on the
stopping side has a continuous representative of its derivative. -/
theorem exists_continuousOn_ae_deriv_of_stefanProfile_zero {a : ℝ → ℝ} {k : ℝ}
    (hk : 0 < k) (ha : Continuous a) (ha₀ : a 0 = 0) (hanti : Antitone a)
    (hLip : ∀ u v, 0 < u → u < v → ∃ C : ℝ≥0, LipschitzOnWith C a (Icc u v))
    (hstop : ∀ s > 0, ∀ y < 0,
      stefanProfile k s (a s) (fun h ↦ a s - a (s - h)) (fun h ↦ deriv a (s - h)) y = 0) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Ioi 0) ∧ ∀ᵐ s, 0 < s → deriv a s = v s := by
  let g := deriv a
  have hgm : Measurable g := measurable_deriv a
  have hgi (u v : ℝ) : IntervalIntegrable g volume u v := by
    have hg := ((hanti.neg.monotoneOn (s := uIcc u v)).intervalIntegrable_deriv).neg
    change IntervalIntegrable (-deriv (-a)) volume u v at hg
    rw [deriv.neg'] at hg
    simpa only [g, Pi.neg_def, neg_neg] using hg
  have hgL : LocallyIntegrable g volume := by
    intro s
    have hab : s - 1 ≤ s + 1 := by linarith
    exact ⟨Icc (s - 1) (s + 1), Icc_mem_nhds (by linarith) (by linarith),
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hgi (s - 1) (s + 1))⟩
  let v := fun s ↦ (-2 / k) * (regularTraceKernel k a s 0 +
    k * ∫ r in (0 : ℝ)..s, regularTraceKernel k a s r * g r)
  refine ⟨v, ?_, ?_⟩
  · intro s hs
    obtain ⟨A, hA, hL, hG⟩ := stefan_localLipschitz_bounds hs hLip
    have hR := continuousAt_stefanRegularTraceIntegral hk.le hs hA hA ha hgm hL hG (hgi 0 (2 * s)).abs
    have hC := ((continuousAt_regularTraceKernel (k := k) (r := 0) ha hs).add
      (hR.const_mul k)).const_mul (-2 / k)
    exact hC.continuousWithinAt
  · filter_upwards [ae_elapsed_initial_means hgL] with s hsMean hs
    let d := fun h ↦ a s - a (s - h)
    let γ := fun h ↦ g (s - h)
    have hdm : Measurable d := by have := ha.measurable; unfold d; fun_prop
    have hγm : Measurable γ := by unfold γ; fun_prop
    obtain ⟨A, hA, hL, hG⟩ := stefan_localLipschitz_bounds hs hLip
    obtain ⟨B, hB, hD⟩ := stefan_elapsed_shift_le_of_locallyLipschitz hs hA hanti hL k
    let δ := min (s / 2) 1
    have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
    have hδ₂ : δ ≤ s / 2 := min_le_left _ _
    have hloc : ∃ r ∈ Ioc 0 s, r ≤ 1 ∧ ∃ M ≥ 0, ∀ h ∈ Ioc 0 r, |γ h| ≤ M := by
      refine ⟨δ, ⟨hδ, by linarith⟩, min_le_right _ _, A, hA, fun h hh ↦ hG (s - h) ?_⟩
      exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
    have hγI (r : ℝ) (hrs : r ≤ s) : IntervalIntegrable (fun h ↦ |γ h|) volume r s := by
      have hi := (((hgi 0 (s - r)).abs).comp_sub_left s).symm
      simpa only [γ, sub_zero, sub_sub_cancel] using hi
    have hR := (stefanProfile_inward_trace_at_lebesguePoint (center := a s) hk.le hs hB
      hdm hγm hD hloc (by simpa only [γ, sub_zero] using hsMean s hs)
      (fun r _ hrs ↦ hγI r hrs) (hstop s hs)).2.2.2
    rw [stefanTraceRegular_eq_calendar ha₀] at hR
    dsimp only [v]
    rw [hR]
    change g s = (-2 / k) * (-k * (g (s - 0) / 2))
    rw [sub_zero]
    field_simp [hk.ne']

private theorem stefanRegularWithFree_eq_calendar {a f g : ℝ → ℝ} {s : ℝ} :
    stefanRegularWithFree s f (fun h ↦ a s - a (s - h)) (fun h ↦ g (s - h)) =
      deriv f 0 + ∫ r in (0 : ℝ)..s, regularTraceKernel 1 a s r * g r := by
  have hi : (∫ r in (0 : ℝ)..s, regularTraceKernel 1 a s r * g r) =
      ∫ h in (0 : ℝ)..s, regularTraceKernel 1 a s (s - h) * g (s - h) := by
    rw [intervalIntegral.integral_comp_sub_left (fun r ↦ regularTraceKernel 1 a s r * g r) s,
      sub_zero, sub_self]
  have he (h : ℝ) : regularTraceKernel 1 a s (s - h) * g (s - h) =
      -(((a s - a (s - h)) / (2 * h)) * stefanSource 1 (fun h ↦ a s - a (s - h))
        (fun h ↦ g (s - h)) 0 h) := by
    unfold regularTraceKernel stefanSource
    simp only [sub_sub_cancel, sub_self, zero_mul, add_zero, zero_add, neg_mul]
    ring
  rw [hi, stefanRegularWithFree, stefanTraceRegular]
  simp_rw [he, intervalIntegral.integral_neg]
  change deriv f 0 + (-((0 + ((1 : ℝ) - 1) * s) / (2 * s)) * stefanGaussian 1 s 0 -
      1 * ∫ h in (0 : ℝ)..s, (a s - a (s - h) + ((1 : ℝ) - 1) * h) / (2 * h) *
        stefanSource 1 (fun h ↦ a s - a (s - h)) (fun h ↦ g (s - h)) 0 h) = _
  simp only [sub_self, zero_mul, add_zero, zero_div, neg_zero, one_mul, zero_sub]

set_option maxHeartbeats 900000 in
/-- For a stopped Gaussian layer with a smooth free term, the source
density has a continuous representative on the positive time axis. -/
theorem exists_continuousOn_ae_density_of_stefanProfileWithFree_zero {a g : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} (ha : Continuous a) (hanti : Antitone a)
    (hLip : ∀ u v, 0 < u → u < v → ∃ C : ℝ≥0, LipschitzOnWith C a (Icc u v))
    (hf : ∀ s > 0, Differentiable ℝ (f s)) (hfx : ∀ s > 0, ContinuousAt (deriv (f s)) 0)
    (hft : ContinuousOn (fun s ↦ deriv (f s) 0) (Ioi 0))
    (hgm : Measurable g) (hgi : ∀ u v, IntervalIntegrable g volume u v)
    (hgb : ∀ u v, 0 < u → u < v → ∃ M ≥ 0, ∀ r ∈ Icc u v, |g r| ≤ M)
    (hstop : ∀ s > 0, ∀ y < 0,
      stefanProfileWithFree s (f s) (fun h ↦ a s - a (s - h)) (fun h ↦ g (s - h)) y = 0) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Ioi 0) ∧ ∀ᵐ s, 0 < s → g s = v s := by
  have hgL : LocallyIntegrable g volume := by
    intro s
    have hab : s - 1 ≤ s + 1 := by linarith
    exact ⟨Icc (s - 1) (s + 1), Icc_mem_nhds (by linarith) (by linarith),
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hgi (s - 1) (s + 1))⟩
  let v := fun s ↦ -2 * (deriv (f s) 0 + ∫ r in (0 : ℝ)..s, regularTraceKernel 1 a s r * g r)
  refine ⟨v, ?_, ?_⟩
  · intro s hs
    have hs₀ : 0 < s := hs
    obtain ⟨A, hA, hL, _⟩ := stefan_localLipschitz_bounds hs hLip
    obtain ⟨M, hM, hG⟩ := hgb (s / 4) (2 * s) (by linarith [hs₀]) (by linarith [hs₀])
    have hR := continuousAt_stefanRegularTraceIntegral zero_le_one hs hA hM ha hgm hL hG (hgi 0 (2 * s)).abs
    exact ((hft s hs).add hR.continuousWithinAt).const_mul (-2)
  · filter_upwards [ae_elapsed_initial_means hgL] with s hsMean hs
    let d := fun h ↦ a s - a (s - h)
    let γ := fun h ↦ g (s - h)
    have hdm : Measurable d := by have := ha.measurable; unfold d; fun_prop
    have hγm : Measurable γ := by unfold γ; fun_prop
    obtain ⟨A, hA, hL, _⟩ := stefan_localLipschitz_bounds hs hLip
    obtain ⟨M, hM, hG⟩ := hgb (s / 4) (2 * s) (by linarith) (by linarith)
    obtain ⟨B, hB, hD⟩ := stefan_elapsed_shift_le_of_locallyLipschitz hs hA hanti hL 1
    let δ := min (s / 2) 1
    have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
    have hδ₂ : δ ≤ s / 2 := min_le_left _ _
    have hloc : ∃ r ∈ Ioc 0 s, r ≤ 1 ∧ ∃ M ≥ 0, ∀ h ∈ Ioc 0 r, |γ h| ≤ M := by
      refine ⟨δ, ⟨hδ, by linarith⟩, min_le_right _ _, M, hM, fun h hh ↦ hG (s - h) ?_⟩
      exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
    have hγI (r : ℝ) (hrs : r ≤ s) : IntervalIntegrable (fun h ↦ |γ h|) volume r s := by
      have hi := (((hgi 0 (s - r)).abs).comp_sub_left s).symm
      simpa only [γ, sub_zero, sub_sub_cancel] using hi
    have hR := (stefanProfileWithFree_inward_trace_at_lebesguePoint hs hB hdm hγm
      (by simpa only [d, sub_self, zero_mul, add_zero] using hD) (hf s hs) (hfx s hs)
      hloc (by simpa only [γ, sub_zero] using hsMean s hs)
      (fun r _ hrs ↦ hγI r hrs) (hstop s hs)).2.2.2
    rw [stefanRegularWithFree_eq_calendar] at hR
    dsimp only [v]
    rw [hR]
    simp only [γ, sub_zero]
    ring

end AmericanPut
