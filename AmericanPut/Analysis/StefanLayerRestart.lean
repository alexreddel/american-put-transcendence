import AmericanPut.Analysis.StefanLayerDuhamel

/-!
# Restarting the heat evolution at a positive time

Earlier Gaussian sources contribute to the initial profile, while later
sources remain in the Duhamel integral.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Interval Topology

private noncomputable def pulseAtBase (a : ℝ → ℝ) (k t y r s : ℝ) : ℝ :=
  Real.exp (-k * (s - r)) * heatGaussian (t - r) (y + a s - a r + (k - 1) * (s - r))

private theorem intervalIntegrable_pulseForcing {a g : ℝ → ℝ} {k t y r s : ℝ}
    (hrs : r ≤ s) (ha : ContinuousOn a (Icc r s)) (hg : IntervalIntegrable g volume r s) :
    IntervalIntegrable (stefanPulseForcing a g k t y r) volume r s := by
  let E := fun u : ℝ ↦ Real.exp (-k * (u - r))
  let Z := fun u : ℝ ↦ y + a u - a r + (k - 1) * (u - r)
  have hE : Continuous E := by unfold E; fun_prop
  have hZ : ContinuousOn Z (Icc r s) := by unfold Z; fun_prop
  have hD : Continuous (deriv (heatGaussian (t - r))) := continuous_iff_continuousAt.mpr
    fun z ↦ (hasDerivAt_heatGaussian_space₂ (t - r) z).continuousAt
  have hG : Continuous (heatGaussian (t - r)) := continuous_iff_continuousAt.mpr
    fun z ↦ (hasDerivAt_heatGaussian_space (t - r) z).continuousAt
  have hFirst := (intervalIntegrable_const (c := k - 1)).add hg
  have hC := (hE.continuousOn.mul (hD.comp_continuousOn hZ) :
    ContinuousOn (fun u ↦ E u * deriv (heatGaussian (t - r)) (Z u)) (Icc r s))
  have hLast := ((hE.continuousOn.mul (hG.comp_continuousOn hZ)).intervalIntegrable_of_Icc
    (μ := volume) hrs).const_mul k
  have hi := (hFirst.continuousOn_mul (by simpa only [uIcc_of_le hrs] using hC)).sub hLast
  refine hi.congr_uIoo fun u _ ↦ ?_
  simp only [stefanPulseForcing, Z, E, Pi.mul_apply, Function.comp_def]
  ring

set_option maxHeartbeats 500000 in
private theorem pulseAtBase_eq_integral {a g : ℝ → ℝ} {k t y r s : ℝ}
    (hrs : r ≤ s) (ha : ContinuousOn a (Icc r s))
    (hd : ∀ u ∈ Ioo r s, HasDerivAt a (g u) u)
    (hg : IntervalIntegrable g volume r s) :
    pulseAtBase a k t y r s =
      heatGaussian (t - r) y + ∫ u in r..s, stefanPulseForcing a g k t y r u := by
  have hc : ContinuousOn (pulseAtBase a k t y r) (Icc r s) := by
    have hG : Continuous (heatGaussian (t - r)) := continuous_iff_continuousAt.mpr
      fun z ↦ (hasDerivAt_heatGaussian_space (t - r) z).continuousAt
    unfold pulseAtBase
    fun_prop
  have hderiv u (hu : u ∈ Ioo r s) :
      HasDerivAt (pulseAtBase a k t y r) (stefanPulseForcing a g k t y r u) u := by
    have he := (((hasDerivAt_id u).sub_const r).const_mul (-k)).exp
    let Z : ℝ → ℝ := fun v ↦ y + a v - a r + (k - 1) * (v - r)
    have hZ : HasDerivAt Z (g u + (k - 1)) u := by
      have hZ₁ : HasDerivAt (fun v : ℝ ↦ y + a v - a r) (g u) u :=
        ((hd u hu).const_add y).sub_const (a r)
      have hZ₂ : HasDerivAt (fun v : ℝ ↦ (k - 1) * (v - r)) (k - 1) u := by
        simpa only [id_eq, mul_one] using (((hasDerivAt_id u).sub_const r).const_mul (k - 1))
      exact hZ₁.add hZ₂
    have hKernel : HasDerivAt (heatGaussian (t - r)) (deriv (heatGaussian (t - r)) (Z u)) (Z u) :=
      (hasDerivAt_heatGaussian_space (t - r) (Z u)).differentiableAt.hasDerivAt
    have hGauss := hKernel.comp u hZ
    have h := he.mul hGauss
    change HasDerivAt (pulseAtBase a k t y r) _ u at h
    refine h.congr_deriv ?_
    simp only [stefanPulseForcing, Z, id_eq, mul_one, Function.comp_def]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrs hc hderiv
    (intervalIntegrable_pulseForcing hrs ha hg)]
  simp [pulseAtBase]

private theorem intervalIntegrable_triangle_rows {b : ℝ} (hb : 0 ≤ b) {F : ℝ → ℝ → ℝ}
    (hI : Integrable (fun q : ℝ × ℝ ↦ if q.1 < q.2 then F q.1 q.2 else 0)
      ((volume.restrict (Ioc 0 b)).prod (volume.restrict (Ioc 0 b)))) :
    IntervalIntegrable (fun u ↦ ∫ r in (0 : ℝ)..u, F r u) volume 0 b ∧
      IntervalIntegrable (fun r ↦ ∫ u in r..b, F r u) volume 0 b := by
  let G (q : ℝ × ℝ) := if q.1 < q.2 then F q.1 q.2 else 0
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb, intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  constructor
  · refine hI.integral_prod_right.congr ?_
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro u hu
    change (∫ r in Ioc 0 b, G (r, u)) = ∫ r in (0 : ℝ)..u, F r u
    have he : (fun r ↦ G (r, u)) = (Iio u).indicator (fun r ↦ F r u) := by funext r; rfl
    rw [he, setIntegral_indicator measurableSet_Iio, intervalIntegral.integral_of_le hu.1.le,
      integral_Ioc_eq_integral_Ioo]
    have hs : Ioc 0 b ∩ Iio u = Ioo 0 u := by
      ext r
      exact ⟨fun hr ↦ ⟨hr.1.1, hr.2⟩, fun hr ↦ ⟨⟨hr.1, hr.2.le.trans hu.2⟩, hr.2⟩⟩
    rw [hs]
  · refine hI.integral_prod_left.congr ?_
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro r hr
    change (∫ u in Ioc 0 b, G (r, u)) = ∫ u in r..b, F r u
    have he : (fun u ↦ G (r, u)) = (Ioi r).indicator (F r) := by funext u; rfl
    rw [he, setIntegral_indicator measurableSet_Ioi, intervalIntegral.integral_of_le hr.2]
    have hs : Ioc 0 b ∩ Ioi r = Ioc r b := by
      ext u
      exact ⟨fun hu ↦ ⟨hu.2, hu.1.2⟩, fun hu ↦ ⟨⟨hr.1.trans hu.1, hu.2⟩, hu.1⟩⟩
    rw [hs]

private theorem intervalIntegrable_heatGaussian_source {g : ℝ → ℝ} (hgM : Measurable g)
    {t M : ℝ} (ht : 0 < t) (hg : IntervalIntegrable (fun r ↦ |g r|) volume 0 t)
    (hlocal : ∀ r ∈ Ioc (t / 2) t, |g r| ≤ M) (y : ℝ) :
    IntervalIntegrable (fun r ↦ heatGaussian (t - r) y * g r) volume 0 t := by
  have hi := intervalIntegrable_stefanPulse_source_time (a := id) measurable_id hgM ht
    (k := 0) le_rfl hg hlocal y
  refine hi.congr_uIoo ?_
  intro r _
  have he : y + id t - id r + (0 - 1) * (t - r) = y := by simp only [id_eq]; ring
  change stefanGaussian 0 (t - r) (y + id t - id r) * g r = heatGaussian (t - r) y * g r
  rw [stefanGaussian, he, neg_zero, zero_mul, Real.exp_zero, one_mul]

private theorem integral_heatGaussian_pulse_at_base {a : ℝ → ℝ} {k s t r : ℝ}
    (hst : s < t) (hrs : r < s) (y : ℝ) :
    (∫ x : ℝ, heatGaussian (t - s) (y - x) * stefanGaussian k (s - r) (x + a s - a r)) =
      pulseAtBase a k t y r s := by
  simp only [add_sub_assoc]
  rw [integral_heatGaussian_stefanGaussian (sub_pos.mpr hst) (sub_pos.mpr hrs)]
  unfold pulseAtBase
  rw [show t - s + (s - r) = t - r by ring]
  congr 2
  ring

set_option maxHeartbeats 1100000 in
/-- The Gaussian layer satisfies the whole-line Duhamel formula starting
at any positive base time. -/
theorem stefanWholeLineLayer_eq_heatDuhamel_from_time
    {a g : ℝ → ℝ} (haM : Measurable a) (hgM : Measurable g) {k s t M : ℝ}
    (hs : 0 < s) (hst : s < t) (hk : 0 ≤ k) (hM : 0 ≤ M) (y : ℝ)
    (ha : ContinuousOn a (Icc 0 t)) (hDiff : ∀ u ∈ Ioo 0 t, HasDerivAt a (g u) u)
    (hg : IntervalIntegrable (fun r ↦ |g r|) volume 0 t)
    (hlocal : ∀ r ∈ Ioc (t / 2) t, |g r| ≤ M) :
    stefanWholeLineLayer a g k t y =
      (∫ x : ℝ, heatGaussian (t - s) (y - x) * stefanWholeLineLayer a g k s x) +
        k * (∫ r in s..t, heatGaussian (t - r) y * g r) +
        ∫ u in s..t, ∫ x : ℝ,
          heatForcingKernel k (k - 1 + g u) (t - u) y x * stefanWholeLineLayer a g k u x := by
  have ht := hs.trans hst
  let F (r u : ℝ) := stefanPulseForcing a g k t y r u * g r
  let G (q : ℝ × ℝ) := if q.1 < q.2 then F q.1 q.2 else 0
  let R (u : ℝ) := ∫ r in (0 : ℝ)..u, F r u
  let J (u : ℝ) := ∫ x : ℝ, heatForcingKernel k (k - 1 + g u) (t - u) y x *
    stefanWholeLineLayer a g k u x
  let H (r : ℝ) := heatGaussian (t - r) y * g r
  let P (u : ℝ) := stefanPulseForcing a g k t y 0 u
  have hGI : Integrable G ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) :=
    integrable_stefanPulseForcing_layer haM hgM ht hk hM y hg.1 hlocal
  have hsSet : Ioc (0 : ℝ) s ⊆ Ioc 0 t := Ioc_subset_Ioc_right hst.le
  have hsRestrict : volume.restrict (Ioc (0 : ℝ) s) ≤ volume.restrict (Ioc 0 t) :=
    Measure.restrict_mono hsSet le_rfl
  have hGIs : Integrable G ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 s))) :=
    hGI.mono_measure (Measure.prod_mono hsRestrict hsRestrict)
  have hRₛ := (intervalIntegrable_triangle_rows hs.le hGIs).1
  have hColₛ := (intervalIntegrable_triangle_rows hs.le hGIs).2
  have hRₜ := (intervalIntegrable_triangle_rows ht.le hGI).1
  have hg' : IntervalIntegrable g volume 0 t := hg.mono_fun hgM.aestronglyMeasurable
    (Eventually.of_forall fun r ↦ by simp only [Real.norm_eq_abs, abs_abs, le_rfl])
  have hPₜ : IntervalIntegrable P volume 0 t := intervalIntegrable_pulseForcing ht.le ha hg'
  have hHₜ : IntervalIntegrable H volume 0 t := intervalIntegrable_heatGaussian_source hgM ht hg hlocal y
  have hInitialSet : uIcc (0 : ℝ) s ⊆ uIcc 0 t := by
    rw [uIcc_of_le hs.le, uIcc_of_le ht.le]
    exact Icc_subset_Icc_right hst.le
  have hFinalSet : uIcc s t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hst.le, uIcc_of_le ht.le]
    exact Icc_subset_Icc_left hs.le
  have hPₛ := hPₜ.mono_set hInitialSet
  have hHₛ := hHₜ.mono_set hInitialSet
  have hJ : ∀ u ∈ Ioo (0 : ℝ) t, J u = P u + k * R u := fun u hu ↦
    heatForcingKernel_integral_stefanWholeLineLayer haM hgM hu.1 hu.2 hk y
      (hg.1.mono_set (Ioc_subset_Ioc_right hu.2.le))
  have hJₜ : IntervalIntegrable J volume 0 t := by
    refine (hPₜ.add (hRₜ.const_mul k)).congr_uIoo ?_
    rw [uIoo_of_le ht.le]
    exact fun u hu ↦ (hJ u hu).symm
  have hPulse r (hr : r ∈ Ioo (0 : ℝ) s) :
      pulseAtBase a k t y r s = heatGaussian (t - r) y + ∫ u in r..s, stefanPulseForcing a g k t y r u := by
    have hsub : Icc r s ⊆ Icc 0 t := Icc_subset_Icc hr.1.le hst.le
    refine pulseAtBase_eq_integral hr.2.le (ha.mono hsub)
      (fun u hu ↦ hDiff u ⟨hr.1.trans hu.1, hu.2.trans hst⟩) (hg'.mono_set ?_)
    rwa [uIcc_of_le hr.2.le, uIcc_of_le ht.le]
  have hPulseSum :
      (∫ r in (0 : ℝ)..s, pulseAtBase a k t y r s * g r) =
      (∫ r in (0 : ℝ)..s, H r) + ∫ u in (0 : ℝ)..s, R u := by
    rw [show (∫ u in (0 : ℝ)..s, R u) = ∫ r in (0 : ℝ)..s, ∫ u in r..s, F r u from
      (intervalIntegral_triangle_swap hs.le hGIs).symm, ← intervalIntegral.integral_add hHₛ hColₛ]
    apply intervalIntegral.integral_congr_Ioo_of_le hs.le
    intro r hr
    change pulseAtBase a k t y r s * g r = H r + ∫ u in r..s, F r u
    rw [hPulse r hr]
    simp only [add_mul, H, F, intervalIntegral.integral_mul_const]
  have hConvolution :
      (∫ x : ℝ, heatGaussian (t - s) (y - x) * stefanWholeLineLayer a g k s x) =
        heatGaussian t y + k * (∫ r in (0 : ℝ)..s, H r) + ∫ u in (0 : ℝ)..s, J u := by
    let K := fun x : ℝ ↦ heatGaussian (t - s) (y - x)
    have hK_M : Measurable K := by unfold K heatGaussian; fun_prop
    have hK x : ‖K x‖ ≤ (Real.sqrt (4 * Real.pi * (t - s)))⁻¹ := by
      rw [Real.norm_of_nonneg (heatGaussian_nonneg _ _)]
      unfold heatGaussian
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have he := integral_mul_stefanWholeLineLayer haM hgM hK_M hs hk hK (hg.1.mono_set hsSet)
    change (∫ x : ℝ, K x * stefanWholeLineLayer a g k s x) = _
    rw [he]
    have hZero : (∫ x : ℝ, K x * stefanGaussian k s (x + a s - a 0)) = pulseAtBase a k t y 0 s := by
      simpa only [K, sub_zero] using integral_heatGaussian_pulse_at_base (a := a) (k := k) hst hs y
    have hEarlier : (∫ r in (0 : ℝ)..s, (∫ x : ℝ, K x *
        stefanGaussian k (s - r) (x + a s - a r)) * g r) =
        ∫ r in (0 : ℝ)..s, pulseAtBase a k t y r s * g r := by
      apply intervalIntegral.integral_congr_Ioo_of_le hs.le
      intro r hr
      exact congrArg (fun v : ℝ ↦ v * g r) (integral_heatGaussian_pulse_at_base (a := a) (k := k) hst hr.2 y)
    have hSlope₀ := pulseAtBase_eq_integral (k := k) (t := t) (y := y) hs.le
      (ha.mono (Icc_subset_Icc_right hst.le))
      (fun u hu ↦ hDiff u ⟨hu.1, hu.2.trans hst⟩) (hg'.mono_set hInitialSet)
    rw [hZero, hEarlier, hPulseSum, hSlope₀, sub_zero]
    have hJₛ : (∫ u in (0 : ℝ)..s, J u) =
        (∫ u in (0 : ℝ)..s, P u) + k * ∫ u in (0 : ℝ)..s, R u := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hPₛ (hRₛ.const_mul k)]
      exact intervalIntegral.integral_congr_Ioo_of_le hs.le (fun u hu ↦ hJ u ⟨hu.1, hu.2.trans hst⟩)
    rw [hJₛ]
    ring
  have hfull := stefanWholeLineLayer_eq_heatDuhamel haM hgM ht hk hM y ha hDiff hg hlocal
  change stefanWholeLineLayer a g k t y =
    heatGaussian t y + k * (∫ r in (0 : ℝ)..t, H r) + ∫ u in (0 : ℝ)..t, J u at hfull
  rw [← intervalIntegral.integral_add_adjacent_intervals hHₛ (hHₜ.mono_set hFinalSet),
    ← intervalIntegral.integral_add_adjacent_intervals (hJₜ.mono_set hInitialSet) (hJₜ.mono_set hFinalSet)] at hfull
  rw [hfull, hConvolution]
  change _ = _ + _ + ∫ u in s..t, J u
  ring

end AmericanPut
