import AmericanPut.Analysis.StefanPulseDuhamel
import AmericanPut.Analysis.StefanPotential

/-!
# Duhamel identity for the Gaussian layer

Integrating the pulse identity and applying triangular Fubini gives the
whole-line Duhamel representation in moving coordinates.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Interval

/-- Integrability of the Gaussian source requires a slope bound only
near the current time and finite total variation before that. -/
theorem intervalIntegrable_stefanPulse_source_time {a g : ℝ → ℝ}
    (ha : Measurable a) (hgM : Measurable g) {k t M : ℝ} (ht : 0 < t) (hk : 0 ≤ k)
    (hg : IntervalIntegrable (fun r ↦ |g r|) volume 0 t)
    (hlocal : ∀ r ∈ Ioc (t / 2) t, |g r| ≤ M) (y : ℝ) :
    IntervalIntegrable (fun r ↦ stefanGaussian k (t - r) (y + a t - a r) * g r) volume 0 t := by
  let δ := t / 3
  let d (h : ℝ) := a t - a (t - h)
  let v (h : ℝ) := g (t - h)
  have hδ : 0 < δ := div_pos ht (by norm_num)
  have hδt : δ ≤ t := by dsimp [δ]; linarith
  have hdM : Measurable d := measurable_const.sub (ha.comp (measurable_const.sub measurable_id))
  have hvM : Measurable v := hgM.comp (measurable_const.sub measurable_id)
  have hnear : IntervalIntegrable (stefanSource k d v y) volume 0 δ :=
    intervalIntegrable_stefanSource_near hk hδ.le hdM hvM fun h hh ↦
      hlocal (t - h) ⟨by linarith only [hh.2, ht, show δ = t / 3 from rfl],
        sub_le_self _ hh.1.le⟩
  have hgt : IntervalIntegrable (fun h ↦ |v h|) volume 0 t := by
    simpa only [v, sub_zero, sub_self] using (hg.comp_sub_left t).symm
  have hfar : IntervalIntegrable (stefanSource k d v y) volume δ t :=
    intervalIntegrable_stefanSource_far hk hδ hδt hdM hvM
      (hgt.mono_set (by rw [uIcc_of_le hδt, uIcc_of_le ht.le]; exact Icc_subset_Icc_left hδ.le))
  have h := ((hnear.trans hfar).comp_sub_left t).symm
  simpa only [stefanSource, d, v, sub_sub_cancel, sub_zero, sub_self, add_sub_assoc] using h

theorem stefanGaussian_pulse_eq_integral_forcing {a g : ℝ → ℝ} {r t : ℝ}
    (hrt : r < t) (ha : ContinuousOn a (Icc r t))
    (hDiff : ∀ u ∈ Ioo r t, HasDerivAt a (g u) u)
    (hg : IntervalIntegrable g volume r t) (k y : ℝ) :
    stefanGaussian k (t - r) (y + a t - a r) =
      heatGaussian (t - r) y + ∫ u in r..t, stefanPulseForcing a g k t y r u := by
  have h := stefanGaussian_pulse_eq_heatDuhamel le_rfl hrt ha hDiff hg k y
  simp only [sub_self, mul_zero, add_zero, Real.exp_zero, one_mul] at h
  rw [show y + a r - a r = y by ring] at h
  rw [h]
  congr 1
  exact intervalIntegral.integral_congr_Ioo_of_le (μ := volume) hrt.le fun u hu ↦
    (stefanPulseForcing_eq_convolution hu.1 hu.2).symm

/-- The whole-line velocity of a curve with Gaussian initial velocity
and a Gaussian single-layer source. -/
noncomputable def stefanWholeLineLayer (a g : ℝ → ℝ) (k t y : ℝ) : ℝ :=
  stefanGaussian k t (y + a t - a 0) +
    k * ∫ r in (0 : ℝ)..t, stefanGaussian k (t - r) (y + a t - a r) * g r

theorem integrable_stefanGaussian_shift {h : ℝ} (hh : 0 < h) (k z : ℝ) :
    Integrable (fun x : ℝ ↦ stefanGaussian k h (x + z)) := by
  have hi := integrable_exp_mul_heatGaussian hh 0 (-(z + (k - 1) * h))
  simp only [zero_mul, Real.exp_zero, one_mul, sub_neg_eq_add] at hi
  simpa only [stefanGaussian, add_assoc] using hi.const_mul (Real.exp (-k * h))

theorem integral_stefanGaussian_shift {h : ℝ} (hh : 0 < h) (k z : ℝ) :
    (∫ x : ℝ, stefanGaussian k h (x + z)) = Real.exp (-k * h) := by
  simp_rw [stefanGaussian, add_assoc, ← sub_neg_eq_add, integral_const_mul,
    integral_heatGaussian hh, mul_one]

private theorem integrable_mul_stefanGaussian_shift {K : ℝ → ℝ} (hKM : Measurable K)
    {h : ℝ} (hh : 0 < h) {C : ℝ} (hK : ∀ x, ‖K x‖ ≤ C) (k z : ℝ) :
    Integrable (fun x : ℝ ↦ K x * stefanGaussian k h (x + z)) := by
  have hM : Measurable (fun x : ℝ ↦ stefanGaussian k h (x + z)) := by
    unfold stefanGaussian heatGaussian
    fun_prop
  refine ((integrable_stefanGaussian_shift hh k z).norm.const_mul C).mono'
    (hKM.mul hM).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)

set_option maxHeartbeats 1000000 in
private theorem integrable_stefanSource_prod
    {a g K : ℝ → ℝ} (haM : Measurable a) (hgM : Measurable g) (hKM : Measurable K)
    {k t C : ℝ} (hk : 0 ≤ k) (hK : ∀ x, ‖K x‖ ≤ C)
    (hg : IntegrableOn (fun r ↦ |g r|) (Ioc 0 t)) :
    Integrable (fun q : ℝ × ℝ ↦ K q.2 *
      (stefanGaussian k (t - q.1) (q.2 + a t - a q.1) * g q.1))
      ((volume.restrict (Ioc 0 t)).prod volume) := by
  let μ := volume.restrict (Ioc 0 t)
  let F (r x : ℝ) := stefanGaussian k (t - r) (x + a t - a r) * g r
  let G (r x : ℝ) := K x * F r x
  have hFM : Measurable (fun q : ℝ × ℝ ↦ F q.1 q.2) := by unfold F stefanGaussian heatGaussian; fun_prop
  have hGM : Measurable (fun q : ℝ × ℝ ↦ G q.1 q.2) := (hKM.comp measurable_snd).mul hFM
  have hAE : ∀ᵐ r ∂μ, r ∈ Ioo 0 t := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t)),
      μ.ae_ne t] with r hr hne
    exact ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
  have hFI : Integrable (fun q : ℝ × ℝ ↦ F q.1 q.2) (μ.prod volume) := by
    refine (integrable_prod_iff hFM.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hAE] with r hr
      have hI := integrable_stefanGaussian_shift (sub_pos.mpr hr.2) k (a t - a r)
      simpa only [F, add_sub_assoc] using hI.mul_const (g r)
    · refine hg.mono' hFM.aestronglyMeasurable.norm.integral_prod_right' ?_
      filter_upwards [hAE] with r hr
      have hp : 0 < t - r := sub_pos.mpr hr.2
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp only [F, norm_mul, Real.norm_of_nonneg (stefanGaussian_nonneg _ _ _), Real.norm_eq_abs,
        integral_mul_const, add_sub_assoc, integral_stefanGaussian_shift hp]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
        (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hk hp.le)))
  have hGI : Integrable (fun q : ℝ × ℝ ↦ G q.1 q.2) (μ.prod volume) := by
    refine (hFI.norm.const_mul C).mono' hGM.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    simp only [G, norm_mul]
    exact mul_le_mul_of_nonneg_right (hK q.2) (norm_nonneg _)
  exact hGI

set_option maxHeartbeats 1000000 in
/-- A bounded spatial kernel may be passed through the source integral. -/
theorem integral_mul_stefanSourceLayer
    {a g K : ℝ → ℝ} (haM : Measurable a) (hgM : Measurable g) (hKM : Measurable K)
    {k t C : ℝ} (ht : 0 < t) (hk : 0 ≤ k) (hK : ∀ x, ‖K x‖ ≤ C)
    (hg : IntegrableOn (fun r ↦ |g r|) (Ioc 0 t)) :
    (∫ x : ℝ, K x * (∫ r in (0 : ℝ)..t, stefanGaussian k (t - r) (x + a t - a r) * g r)) =
      ∫ r in (0 : ℝ)..t, (∫ x : ℝ, K x * stefanGaussian k (t - r) (x + a t - a r)) * g r := by
  let G (r x : ℝ) := K x * (stefanGaussian k (t - r) (x + a t - a r) * g r)
  have hGI := integrable_stefanSource_prod haM hgM hKM hk hK hg
  simp only [intervalIntegral.integral_of_le ht.le, ← integral_const_mul]
  change (∫ x : ℝ, ∫ r in Ioc 0 t, G r x) = _
  rw [← integral_integral_swap (f := G) hGI]
  simp only [G, ← mul_assoc, integral_mul_const]

/-- The source layer is spatially integrable when the temporal pulse
weights have finite total variation. -/
theorem integrable_mul_stefanSourceLayer
    {a g K : ℝ → ℝ} (haM : Measurable a) (hgM : Measurable g) (hKM : Measurable K)
    {k t C : ℝ} (ht : 0 < t) (hk : 0 ≤ k) (hK : ∀ x, ‖K x‖ ≤ C)
    (hg : IntegrableOn (fun r ↦ |g r|) (Ioc 0 t)) :
    Integrable (fun x : ℝ ↦ K x * (∫ r in (0 : ℝ)..t,
      stefanGaussian k (t - r) (x + a t - a r) * g r)) := by
  have hGI := integrable_stefanSource_prod haM hgM hKM hk hK hg
  simpa only [intervalIntegral.integral_of_le ht.le, ← integral_const_mul]
    using hGI.integral_prod_right

set_option maxHeartbeats 1000000 in
/-- A bounded spatial kernel may be passed through the whole-line layer.
The total mass of each shifted pulse bounds the absolute integral. -/
theorem integral_mul_stefanWholeLineLayer
    {a g K : ℝ → ℝ} (haM : Measurable a) (hgM : Measurable g) (hKM : Measurable K)
    {k t C : ℝ} (ht : 0 < t) (hk : 0 ≤ k) (hK : ∀ x, ‖K x‖ ≤ C)
    (hg : IntegrableOn (fun r ↦ |g r|) (Ioc 0 t)) :
    (∫ x : ℝ, K x * stefanWholeLineLayer a g k t x) =
      (∫ x : ℝ, K x * stefanGaussian k t (x + a t - a 0)) +
        k * ∫ r in (0 : ℝ)..t, (∫ x : ℝ, K x * stefanGaussian k (t - r) (x + a t - a r)) * g r := by
  have hInitI : Integrable (fun x : ℝ ↦ K x * stefanGaussian k t (x + a t - a 0)) := by
    simpa only [add_sub_assoc] using integrable_mul_stefanGaussian_shift hKM ht hK k (a t - a 0)
  have hsource := integrable_mul_stefanSourceLayer haM hgM hKM ht hk hK hg
  simp only [stefanWholeLineLayer, mul_add, mul_left_comm (K _)]
  rw [integral_add hInitI (hsource.const_mul k), integral_const_mul,
    integral_mul_stefanSourceLayer haM hgM hKM ht hk hK hg]

set_option maxHeartbeats 800000 in
/-- Summing the moving pulse identities leaves an even source term and
the time integral of the already-convolved drift and killing sources. -/
theorem stefanWholeLineLayer_eq_integral_forcing
    {a g : ℝ → ℝ} (haM : Measurable a) (hgM : Measurable g) {k t M : ℝ}
    (ht : 0 < t) (hk : 0 ≤ k) (hM : 0 ≤ M) (y : ℝ)
    (ha : ContinuousOn a (Icc 0 t)) (hDiff : ∀ u ∈ Ioo 0 t, HasDerivAt a (g u) u)
    (hg : IntervalIntegrable (fun r ↦ |g r|) volume 0 t)
    (hlocal : ∀ r ∈ Ioc (t / 2) t, |g r| ≤ M) :
    stefanWholeLineLayer a g k t y =
      heatGaussian t y + k * (∫ r in (0 : ℝ)..t, heatGaussian (t - r) y * g r) +
        ((∫ u in (0 : ℝ)..t, stefanPulseForcing a g k t y 0 u) +
          k * ∫ u in (0 : ℝ)..t, ∫ r in (0 : ℝ)..u, stefanPulseForcing a g k t y r u * g r) := by
  let F (r u : ℝ) := stefanPulseForcing a g k t y r u * g r
  let G (q : ℝ × ℝ) := if q.1 < q.2 then F q.1 q.2 else 0
  have hGI : Integrable G ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) :=
    integrable_stefanPulseForcing_layer haM hgM ht hk hM y hg.1 hlocal
  have hg' : IntervalIntegrable g volume 0 t := hg.mono_fun hgM.aestronglyMeasurable
    (Eventually.of_forall fun r ↦ by simp only [Real.norm_eq_abs, abs_abs, le_rfl])
  have hInit := stefanGaussian_pulse_eq_integral_forcing ht ha hDiff hg' k y
  simp only [sub_zero] at hInit
  have hBaseI : IntervalIntegrable (fun r ↦ heatGaussian (t - r) y * g r) volume 0 t := by
    have hi := intervalIntegrable_stefanPulse_source_time (a := id) measurable_id hgM ht
      (k := 0) le_rfl hg hlocal y
    refine hi.congr_uIoo ?_
    rw [uIoo_of_le ht.le]
    intro r _
    have he : y + id t - id r + (0 - 1) * (t - r) = y := by simp only [id_eq]; ring
    change stefanGaussian 0 (t - r) (y + id t - id r) * g r = heatGaussian (t - r) y * g r
    rw [stefanGaussian, he, neg_zero, zero_mul, Real.exp_zero, one_mul]
  have hSumI : IntervalIntegrable (fun r ↦ ∫ u in r..t, F r u) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    refine hGI.integral_prod_left.congr ?_
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro r hr
    change (∫ u in Ioc 0 t, G (r, u)) = ∫ u in r..t, F r u
    have he : (fun u ↦ G (r, u)) = (Ioi r).indicator (F r) := by
      funext u
      rfl
    rw [he, setIntegral_indicator measurableSet_Ioi, intervalIntegral.integral_of_le hr.2]
    congr 1
    have hs : Ioc 0 t ∩ Ioi r = Ioc r t := by
      ext u
      exact ⟨fun hu ↦ ⟨hu.2, hu.1.2⟩, fun hu ↦ ⟨⟨hr.1.trans hu.1, hu.2⟩, hu.1⟩⟩
    rw [hs]
  have hSum : (∫ r in (0 : ℝ)..t, stefanGaussian k (t - r) (y + a t - a r) * g r) =
      (∫ r in (0 : ℝ)..t, heatGaussian (t - r) y * g r) +
        ∫ u in (0 : ℝ)..t, ∫ r in (0 : ℝ)..u, F r u := by
    rw [← intervalIntegral_triangle_swap ht.le hGI, ← intervalIntegral.integral_add hBaseI hSumI]
    apply intervalIntegral.integral_congr_Ioo_of_le ht.le
    intro r hr
    have hsub : Icc r t ⊆ Icc 0 t := Icc_subset_Icc_left hr.1.le
    have hDiff' (u : ℝ) (hu : u ∈ Ioo r t) : HasDerivAt a (g u) u :=
      hDiff u ⟨hr.1.trans hu.1, hu.2⟩
    have hg'' : IntervalIntegrable g volume r t :=
      hg'.mono_set (by rw [uIcc_of_le hr.2.le, uIcc_of_le ht.le]; exact hsub)
    change stefanGaussian k (t - r) (y + a t - a r) * g r =
      heatGaussian (t - r) y * g r + ∫ u in r..t, F r u
    rw [stefanGaussian_pulse_eq_integral_forcing hr.2 (ha.mono hsub) hDiff' hg'' k y]
    simp only [add_mul, F, intervalIntegral.integral_mul_const]
  rw [stefanWholeLineLayer, hInit, hSum]
  ring

noncomputable def heatForcingKernel (k d h y x : ℝ) : ℝ :=
  d * deriv (heatGaussian h) (y - x) - k * heatGaussian h (y - x)

theorem measurable_heatForcingKernel (k d h y : ℝ) :
    Measurable (heatForcingKernel k d h y) := by
  unfold heatForcingKernel
  simp_rw [(hasDerivAt_heatGaussian_space _ _).deriv]
  unfold heatGaussian
  fun_prop

theorem heatGaussian_bound {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ‖heatGaussian h x‖ ≤ (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt h)⁻¹ := by
  rw [Real.norm_of_nonneg (heatGaussian_nonneg _ _)]
  simpa [stefanGaussian] using
    stefanGaussian_le_of_time_le (k := 0) (h := h) (x + h) le_rfl hh le_rfl

theorem norm_heatForcingKernel_le {h : ℝ} (hh : 0 < h) (k d y x : ℝ) :
    ‖heatForcingKernel k d h y x‖ ≤
      |d| * ((Real.sqrt (4 * Real.pi))⁻¹ / h) +
        |k| * ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt h)⁻¹) := by
  unfold heatForcingKernel
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_deriv_heatGaussian_le hh _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le (heatGaussian_bound hh _))
      (abs_nonneg _))

theorem stefanPulseForcing_eq_heatForcingKernel {a g : ℝ → ℝ}
    {k t y r u : ℝ} (hru : r < u) (hut : u < t) :
    stefanPulseForcing a g k t y r u =
      ∫ x : ℝ, heatForcingKernel k (k - 1 + g u) (t - u) y x *
        stefanGaussian k (u - r) (x + a u - a r) := by
  have hl := sub_pos.mpr hru
  have hh := sub_pos.mpr hut
  have hD : Measurable (fun x : ℝ ↦ deriv (heatGaussian (t - u)) (y - x)) := by
    simp_rw [(hasDerivAt_heatGaussian_space _ _).deriv]
    unfold heatGaussian
    fun_prop
  have hG : Measurable (fun x : ℝ ↦ heatGaussian (t - u) (y - x)) := by
    unfold heatGaussian
    fun_prop
  have hiD := integrable_mul_stefanGaussian_shift hD hl
    (fun x ↦ (Real.norm_eq_abs _).trans_le (abs_deriv_heatGaussian_le hh (y - x))) k (a u - a r)
  have hiK := integrable_mul_stefanGaussian_shift hG hl
    (fun x ↦ heatGaussian_bound hh (y - x)) k (a u - a r)
  rw [stefanPulseForcing_eq_convolution hru hut]
  simp only [heatForcingKernel, sub_mul, mul_assoc, add_sub_assoc]
  rw [integral_sub (hiD.const_mul (k - 1 + g u)) (hiK.const_mul k), integral_const_mul,
    integral_const_mul]

set_option maxHeartbeats 2000000 in
/-- The whole-line moving layer satisfies a pure-heat Duhamel formula.
Its initial and moving point sources give the two explicit even terms. -/
theorem stefanWholeLineLayer_eq_heatDuhamel
    {a g : ℝ → ℝ} (haM : Measurable a) (hgM : Measurable g) {k t M : ℝ}
    (ht : 0 < t) (hk : 0 ≤ k) (hM : 0 ≤ M) (y : ℝ)
    (ha : ContinuousOn a (Icc 0 t)) (hDiff : ∀ u ∈ Ioo 0 t, HasDerivAt a (g u) u)
    (hg : IntervalIntegrable (fun r ↦ |g r|) volume 0 t)
    (hlocal : ∀ r ∈ Ioc (t / 2) t, |g r| ≤ M) :
    stefanWholeLineLayer a g k t y =
      heatGaussian t y + k * (∫ r in (0 : ℝ)..t, heatGaussian (t - r) y * g r) +
        ∫ u in (0 : ℝ)..t, ∫ x : ℝ,
          heatForcingKernel k (k - 1 + g u) (t - u) y x * stefanWholeLineLayer a g k u x := by
  let F (r u : ℝ) := stefanPulseForcing a g k t y r u * g r
  let G (q : ℝ × ℝ) := if q.1 < q.2 then F q.1 q.2 else 0
  have hGI : Integrable G ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) :=
    integrable_stefanPulseForcing_layer haM hgM ht hk hM y hg.1 hlocal
  have hg' : IntervalIntegrable g volume 0 t := hg.mono_fun hgM.aestronglyMeasurable
    (Eventually.of_forall fun r ↦ by simp only [Real.norm_eq_abs, abs_abs, le_rfl])
  have hRows : IntervalIntegrable (fun u ↦ ∫ r in (0 : ℝ)..u, F r u) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    refine hGI.integral_prod_right.congr ?_
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro u hu
    change (∫ r in Ioc 0 t, G (r, u)) = ∫ r in (0 : ℝ)..u, F r u
    have he : (fun r ↦ G (r, u)) = (Iio u).indicator (fun r ↦ F r u) := by funext r; rfl
    rw [he, setIntegral_indicator measurableSet_Iio, intervalIntegral.integral_of_le hu.1.le,
      integral_Ioc_eq_integral_Ioo]
    have hs : Ioc 0 t ∩ Iio u = Ioo 0 u := by
      ext r
      exact ⟨fun hr ↦ ⟨hr.1.1, hr.2⟩, fun hr ↦ ⟨⟨hr.1, hr.2.le.trans hu.2⟩, hr.2⟩⟩
    rw [hs]
  have hP₀ : IntervalIntegrable (stefanPulseForcing a g k t y 0) volume 0 t := by
    let E (u : ℝ) := Real.exp (-k * u)
    let Z (u : ℝ) := y + a u - a 0 + (k - 1) * u
    have hE : Continuous E := by unfold E; fun_prop
    have hZ : ContinuousOn Z (Icc 0 t) := by unfold Z; fun_prop
    have hK : Continuous (heatGaussian t) := continuous_iff_continuousAt.mpr
      fun x ↦ (hasDerivAt_heatGaussian_space t x).continuousAt
    have hD : Continuous (deriv (heatGaussian t)) := continuous_iff_continuousAt.mpr
      fun x ↦ (hasDerivAt_heatGaussian_space₂ t x).continuousAt
    have hC : IntervalIntegrable (fun _ : ℝ ↦ k - 1) volume 0 t := intervalIntegrable_const
    have hEKu := (hE.continuousOn.mul (hD.comp_continuousOn hZ) :
      ContinuousOn (fun u ↦ E u * deriv (heatGaussian t) (Z u)) (Icc 0 t))
    have hEGu : IntervalIntegrable (fun u ↦ k * (E u * heatGaussian t (Z u))) volume 0 t :=
      ((hE.continuousOn.mul (hK.comp_continuousOn hZ)).intervalIntegrable_of_Icc ht.le).const_mul k
    have hComp := ((hC.add hg').continuousOn_mul
      (by simpa only [uIcc_of_le ht.le] using hEKu)).sub hEGu
    refine hComp.congr_uIoo ?_
    intro u _
    simp only [stefanPulseForcing, E, Z, sub_zero, Pi.mul_apply]
    ring
  rw [stefanWholeLineLayer_eq_integral_forcing haM hgM ht hk hM y ha hDiff hg hlocal]
  change _ + ((∫ u in (0 : ℝ)..t, stefanPulseForcing a g k t y 0 u) +
    k * ∫ u in (0 : ℝ)..t, ∫ r in (0 : ℝ)..u, F r u) = _
  have hRowsk : (k * ∫ u in (0 : ℝ)..t, ∫ r in (0 : ℝ)..u, F r u) =
      ∫ u in (0 : ℝ)..t, k * ∫ r in (0 : ℝ)..u, F r u := by
    rw [intervalIntegral.integral_const_mul]
  rw [hRowsk, ← intervalIntegral.integral_add hP₀ (hRows.const_mul k)]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le ht.le
  intro u hu
  have htu := sub_pos.mpr hu.2
  let K := heatForcingKernel k (k - 1 + g u) (t - u) y
  let C := |k - 1 + g u| * ((Real.sqrt (4 * Real.pi))⁻¹ / (t - u)) +
    |k| * ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt (t - u))⁻¹)
  have hKM : Measurable K := measurable_heatForcingKernel k (k - 1 + g u) (t - u) y
  have hKh (x : ℝ) : ‖K x‖ ≤ C := norm_heatForcingKernel_le htu k (k - 1 + g u) y x
  have hgu : IntegrableOn (fun r ↦ |g r|) (Ioc 0 u) := hg.1.mono_set (Ioc_subset_Ioc_right hu.2.le)
  have he := integral_mul_stefanWholeLineLayer haM hgM hKM hu.1 hk hKh hgu
  change stefanPulseForcing a g k t y 0 u + k * (∫ r in (0 : ℝ)..u, F r u) =
    ∫ x : ℝ, K x * stefanWholeLineLayer a g k u x
  have hEqRow : (∫ r in (0 : ℝ)..u, F r u) = ∫ r in (0 : ℝ)..u,
      (∫ x : ℝ, K x * stefanGaussian k (u - r) (x + a u - a r)) * g r := by
    apply intervalIntegral.integral_congr_Ioo_of_le hu.1.le
    intro r hr
    simpa only [F, K] using congrArg (· * g r) (stefanPulseForcing_eq_heatForcingKernel hr.2 hu.2
      (a := a) (g := g) (k := k) (y := y))
  rw [he, hEqRow, stefanPulseForcing_eq_heatForcingKernel hu.1 hu.2]
  simp only [sub_zero, K]

/-- At an intermediate time the convolved layer forcing is the sum
of the initial pulse forcing and the earlier boundary pulse forcings. -/
theorem heatForcingKernel_integral_stefanWholeLineLayer
    {a g : ℝ → ℝ} (haM : Measurable a) (hgM : Measurable g) {k t u : ℝ}
    (hu : 0 < u) (hut : u < t) (hk : 0 ≤ k) (y : ℝ)
    (hg : IntegrableOn (fun r ↦ |g r|) (Ioc 0 u)) :
    (∫ x : ℝ, heatForcingKernel k (k - 1 + g u) (t - u) y x * stefanWholeLineLayer a g k u x) =
      stefanPulseForcing a g k t y 0 u +
        k * ∫ r in (0 : ℝ)..u, stefanPulseForcing a g k t y r u * g r := by
  let K := heatForcingKernel k (k - 1 + g u) (t - u) y
  have hKM : Measurable K := measurable_heatForcingKernel k (k - 1 + g u) (t - u) y
  have hKh := norm_heatForcingKernel_le (sub_pos.mpr hut) k (k - 1 + g u) y
  have he := integral_mul_stefanWholeLineLayer haM hgM hKM hu hk hKh hg
  change (∫ x : ℝ, K x * stefanWholeLineLayer a g k u x) = _
  rw [he]
  have hzero := stefanPulseForcing_eq_heatForcingKernel hu hut
    (a := a) (g := g) (k := k) (y := y)
  simp only [sub_zero] at hzero
  rw [← hzero]
  congr 1
  apply congrArg (k * ·)
  apply intervalIntegral.integral_congr_Ioo_of_le hu.le
  intro r hr
  simpa only [K] using congrArg (fun v : ℝ ↦ v * g r)
    (stefanPulseForcing_eq_heatForcingKernel hr.2 hut
      (a := a) (g := g) (k := k) (y := y)).symm

end AmericanPut
