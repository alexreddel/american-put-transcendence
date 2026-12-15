import AmericanPut.Analysis.LogStockStefanRegularity
import AmericanPut.Analysis.GaussianTimeTrace

/-!
# Joint continuity of the inward Stefan derivative

On a fixed short elapsed-time interval, the singular Gaussian part
concentrates at zero uniformly in the current maturity.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

private def inwardSpatialDomain : Set (ℝ × ℝ) := univ ×ˢ Ioi 0

private theorem tendsto_snd_inward (s : ℝ) :
    Tendsto Prod.snd (𝓝[inwardSpatialDomain] (s, 0)) (𝓝[>] 0) :=
  continuous_snd.continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun _ hq ↦ hq.2)

private noncomputable def jointLayerCoeff (k : ℝ) (Q : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (q : ℝ × ℝ) (h : ℝ) : ℝ :=
  Real.exp (-(k * h + h * (Q q.1 h) ^ 2 + q.2 * Q q.1 h)) * g (q.1 - h)

private theorem jointLayerCoeff_near {s δ k B : ℝ} {Q : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hδ : 0 < δ) (hB : 0 ≤ B) (hgC : ContinuousAt g s)
    (hQ : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), ∀ h ∈ Ioo 0 δ, |Q q.1 h| ≤ B) :
    ∀ ε > 0, ∃ r ∈ Ioc 0 δ, ∀ᶠ q in 𝓝[inwardSpatialDomain] (s, 0),
      ∀ h ∈ Ioo 0 r, |jointLayerCoeff k Q g q h - g s| ≤ ε := by
  intro ε hε
  let F := fun q : ℝ × ℝ ↦ Real.exp q.1 * q.2
  have hF : ContinuousAt F ((0 : ℝ), g s) := by dsimp [F]; fun_prop
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hF ε hε
  obtain ⟨r', hr', hball'⟩ := Metric.continuousAt_iff.mp hgC r hr
  let C := |k| + B ^ 2 + B + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let w := r / (4 * C)
  have hw : 0 < w := by dsimp [w]; positivity
  let ρ := min δ (min (r' / 2) w)
  refine ⟨ρ, ⟨lt_min hδ (lt_min (by positivity) hw), min_le_left _ _⟩, ?_⟩
  have htime : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), |q.1 - s| < r' / 2 := by
    have hc : Continuous (fun q : ℝ × ℝ ↦ |q.1 - s|) := by fun_prop
    have h := hc.continuousAt (x := (s, 0)).tendsto
    simp only [sub_self, abs_zero] at h
    exact h (Iio_mem_nhds (show 0 < r' / 2 by positivity))
  have hspace : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), |q.2| < w := by
    have h : Tendsto (fun q : ℝ × ℝ ↦ |q.2|) (𝓝 (s, 0)) (𝓝 0) := by
      simpa only [abs_zero] using continuous_snd.abs.continuousAt (x := (s, (0 : ℝ))).tendsto
    exact h (Iio_mem_nhds hw)
  apply nhdsWithin_le_nhds
  filter_upwards [hQ, htime, hspace] with q hq hqtime hqspace
  intro h hh
  have hhδ : h ∈ Ioo 0 δ := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  have hhr' : h < r' / 2 := hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hhw : h < w := hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hgdist : dist (q.1 - h) s < r' := by
    rw [Real.dist_eq, show q.1 - h - s = (q.1 - s) - h by ring]
    exact (abs_sub _ _).trans_lt (by rw [abs_of_pos hh.1]; linarith)
  have hQ' := hq h hhδ
  have hsq : (Q q.1 h) ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hB])
  let u := -(k * h + h * (Q q.1 h) ^ 2 + q.2 * Q q.1 h)
  have hu : |u| < r := by
    dsimp only [u]
    rw [abs_neg]
    calc
      _ ≤ (|k| + B ^ 2) * h + B * |q.2| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
        · rw [abs_mul, abs_mul, abs_of_pos hh.1, abs_of_nonneg (sq_nonneg (Q q.1 h))]
          nlinarith [mul_le_mul_of_nonneg_left hsq hh.1.le]
        · rw [abs_mul, mul_comm B]
          exact mul_le_mul_of_nonneg_left hQ' (abs_nonneg _)
      _ ≤ C * (h + |q.2|) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hh.1.le)
          (mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [abs_nonneg k, sq_nonneg B]) (abs_nonneg _))
      _ < r := by
        have he : C * (w + w) = r / 2 := by dsimp [w]; field_simp; ring
        linarith [mul_lt_mul_of_pos_left (add_lt_add hhw hqspace) hC]
  have hdist : dist (u, g (q.1 - h)) ((0 : ℝ), g s) < r := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨hu, hball' hgdist⟩
  simpa [F, jointLayerCoeff, u, Real.dist_eq] using (hball hdist).le

private theorem tendsto_jointLayerCoeff {s δ k B M : ℝ} {Q : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hδ : 0 < δ) (hk : 0 ≤ k) (hB : 0 ≤ B) (hgC : ContinuousAt g s)
    (hg : Measurable g) (hQm : ∀ t, Measurable (Q t))
    (hQ : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), ∀ h ∈ Ioo 0 δ, |Q q.1 h| ≤ B)
    (hG : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), ∀ h ∈ Ioo 0 δ, |g (q.1 - h)| ≤ M) :
    Tendsto (fun q : ℝ × ℝ ↦ ∫ h in (0 : ℝ)..δ, gaussianTimeWeight q.2 h * jointLayerCoeff k Q g q h)
      (𝓝[inwardSpatialDomain] (s, 0)) (𝓝 (g s / 2)) := by
  refine tendsto_integral_gaussianTimeWeight_mul_filter hδ (tendsto_snd_inward s)
    (fun q ↦ ?_) (intervalIntegrable_const (c := Real.exp B * M + |g s|)) ?_
    (jointLayerCoeff_near hδ hB hgC hQ)
  · have := hQm q.1
    unfold jointLayerCoeff
    fun_prop
  · have hY : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    filter_upwards [(tendsto_snd_inward s) hY, nhdsWithin_le_nhds hQ, nhdsWithin_le_nhds hG]
      with q hq hQ' hG'
    intro h hh
    have hy : q.2 ∈ Ioo 0 1 := hq
    have he : -(k * h + h * (Q q.1 h) ^ 2 + q.2 * Q q.1 h) ≤ B := by
      have h₁ := mul_le_mul_of_nonneg_left ((neg_le_abs (Q q.1 h)).trans (hQ' h hh)) hy.1.le
      have h₂ := mul_le_mul_of_nonneg_right hy.2.le hB
      nlinarith only [h₁, h₂, mul_nonneg hk hh.1.le, mul_nonneg hh.1.le (sq_nonneg (Q q.1 h))]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    unfold jointLayerCoeff
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul (Real.exp_le_exp.mpr he) (hG' h hh) (abs_nonneg _) (Real.exp_nonneg _)

private noncomputable def jointShift (k : ℝ) (a : ℝ → ℝ) (s h : ℝ) : ℝ :=
  (a s - a (s - h) + (k - 1) * h) / (2 * h)

private noncomputable def jointSource (k : ℝ) (a g : ℝ → ℝ) (q : ℝ × ℝ) (h : ℝ) : ℝ :=
  stefanGaussian k h (q.2 + (a q.1 - a (q.1 - h))) * g (q.1 - h)

private noncomputable def jointSourceDX (k : ℝ) (a g : ℝ → ℝ) (q : ℝ × ℝ) (h : ℝ) : ℝ :=
  -((q.2 + (a q.1 - a (q.1 - h)) + (k - 1) * h) / (2 * h)) * jointSource k a g q h

private theorem jointSourceDX_eq {h : ℝ} (hh : 0 < h) (k : ℝ) (a g : ℝ → ℝ) (q : ℝ × ℝ) :
    jointSourceDX k a g q h = -(jointShift k a q.1 h * jointSource k a g q h +
      gaussianTimeWeight q.2 h * jointLayerCoeff k (jointShift k a) g q h) := by
  have he : heatGaussian h q.2 * jointLayerCoeff k (jointShift k a) g q h = jointSource k a g q h :=
    (stefanSource_eq_heatGaussian_mul_exp (k := k) (y := q.2)
      (d := fun h ↦ a q.1 - a (q.1 - h)) (g := fun h ↦ g (q.1 - h)) hh).symm
  rw [gaussianTimeWeight, mul_assoc, he]
  unfold jointSourceDX jointShift
  ring

private theorem continuousAt_jointSource_near_regular {k t δ B M : ℝ} {a g : ℝ → ℝ}
    (hk : 0 ≤ k) (hδ : 0 < δ) (hδt : δ < t) (hB : 0 ≤ B)
    (ha : Continuous a) (hgm : Measurable g) (hgC : ContinuousOn g (Ioi 0))
    (hQ : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, 0), ∀ h ∈ Ioc 0 δ, |jointShift k a q.1 h| ≤ B)
    (hG : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, 0), ∀ h ∈ Ioc 0 δ, |g (q.1 - h)| ≤ M) :
    ContinuousAt (fun q : ℝ × ℝ ↦ ∫ h in (0 : ℝ)..δ, jointShift k a q.1 h * jointSource k a g q h)
      (t, 0) := by
  let C := B * ((Real.sqrt (4 * Real.pi))⁻¹ * M)
  have hm (q : ℝ × ℝ) : Measurable (fun h ↦ jointShift k a q.1 h * jointSource k a g q h) := by
    have := ha.measurable
    unfold jointShift jointSource stefanGaussian heatGaussian
    fun_prop
  refine intervalIntegral.continuousAt_of_dominated_interval (.of_forall fun q ↦ (hm q).aestronglyMeasurable)
    ?_ ((intervalIntegrable_inv_sqrt_of_nonneg hδ.le).const_mul C) ?_
  · filter_upwards [hQ, hG] with q hq hg
    apply ae_of_all
    intro h hh
    rw [uIoc_of_le hδ.le] at hh
    rw [Real.norm_eq_abs, abs_mul]
    have hsource := norm_stefanSource_le_sqrt (d := fun h ↦ a q.1 - a (q.1 - h))
      (g := fun h ↦ g (q.1 - h)) q.2 hk hh.1 (hg h hh)
    exact (mul_le_mul (hq h hh) hsource (abs_nonneg _) hB).trans_eq (by dsimp [C]; ring)
  · refine ae_of_all _ fun h hh ↦ ?_
    rw [uIoc_of_le hδ.le] at hh
    have hlag : 0 < t - h := sub_pos.mpr (hh.2.trans_lt hδt)
    have hgAt := (hgC (t - h) hlag).continuousAt (Ioi_mem_nhds hlag)
    have hgmap : Continuous (fun q : ℝ × ℝ ↦ q.1 - h) := by fun_prop
    have hC : Continuous (fun q : ℝ × ℝ ↦ jointShift k a q.1 h *
        stefanGaussian k h (q.2 + (a q.1 - a (q.1 - h)))) := by
      unfold jointShift stefanGaussian heatGaussian
      fun_prop
    simpa only [jointSource, Pi.mul_def, Function.comp_apply, mul_assoc] using
      hC.continuousAt.mul (hgAt.comp (x := (t, 0)) hgmap.continuousAt)

set_option maxHeartbeats 800000 in
private theorem continuousAt_jointSourceDX_far {k t δ : ℝ} {a g : ℝ → ℝ}
    (hk : 0 ≤ k) (hδ : 0 < δ) (hδt : δ < t) (ha : Continuous a) (hgm : Measurable g)
    (hgi : IntervalIntegrable (fun r ↦ |g r|) volume 0 (t + δ)) :
    ContinuousAt (fun q : ℝ × ℝ ↦ ∫ h in δ..q.1, jointSourceDX k a g q h) (t, 0) := by
  let T := t + δ
  let F (q : ℝ × ℝ) (r : ℝ) := jointSourceDX k a g q (q.1 - r)
  let G (q : ℝ × ℝ) := (Iic (q.1 - δ)).indicator (F q)
  let C := (Real.sqrt (4 * Real.pi))⁻¹ / δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hFm (q : ℝ × ℝ) : Measurable (F q) := by
    have := ha.measurable
    unfold F jointSourceDX jointSource stefanGaussian heatGaussian
    fun_prop
  have hFbound (q : ℝ × ℝ) (r : ℝ) (hr : r ≤ q.1 - δ) : ‖F q r‖ ≤ C * |g r| := by
    have hw : δ ≤ q.1 - r := by linarith
    have hb := abs_deriv_stefanGaussian_le_of_time_le (q.2 + (a q.1 - a r)) hk hδ hw
    rw [(hasDerivAt_stefanGaussian_space _ _ _).deriv] at hb
    simp only [F, jointSourceDX, jointSource, sub_sub_cancel, Real.norm_eq_abs, ← mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [abs_mul] using hb) (abs_nonneg _)
  have hGC : ContinuousAt (fun q : ℝ × ℝ ↦ ∫ r in Ioc 0 T, G q r) (t, 0) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r ↦ C * |g r|)
      (.of_forall fun q ↦ ((hFm q).indicator measurableSet_Iic).aestronglyMeasurable) ?_
      (hgi.const_mul C).1 ?_
    · refine .of_forall fun q ↦ ae_of_all _ fun r ↦ ?_
      by_cases hr : r ≤ q.1 - δ
      · simpa only [G, indicator_of_mem (show r ∈ Iic (q.1 - δ) from hr)] using hFbound q r hr
      · simp only [G, indicator_of_notMem (show r ∉ Iic (q.1 - δ) from hr), norm_zero]
        exact mul_nonneg hC (abs_nonneg _)
    · filter_upwards [(volume.restrict (Ioc (0 : ℝ) T)).ae_ne (t - δ)] with r hr
      have hCut : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 - δ) (t, 0) := by fun_prop
      rcases lt_or_gt_of_ne hr with hr | hr
      · have hlag : 0 < t - r := by linarith
        have hroot : 0 < Real.sqrt (4 * Real.pi * (t - r)) := Real.sqrt_pos.mpr (by positivity)
        have hcont : ContinuousAt (F · r) (t, 0) := by
          dsimp [F, jointSourceDX, jointSource]
          simp only [sub_sub_cancel]
          unfold stefanGaussian heatGaussian
          fun_prop (disch := positivity)
        simp only [G, indicator_of_mem (show r ∈ Iic (t - δ) from hr.le)]
        exact hcont.tendsto.congr' ((continuousAt_const.eventually_lt hCut hr).mono fun q hq ↦
          (indicator_of_mem (show r ∈ Iic (q.1 - δ) from hq.le) _).symm)
      · simp only [G, indicator_of_notMem (show r ∉ Iic (t - δ) from not_le.mpr hr)]
        exact tendsto_const_nhds.congr' ((hCut.eventually_lt continuousAt_const hr).mono fun q hq ↦
          (indicator_of_notMem (show r ∉ Iic (q.1 - δ) from not_le.mpr hq) _).symm)
  apply hGC.congr
  filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hδt,
    continuous_fst.continuousAt.eventually_lt continuousAt_const (lt_add_of_pos_right t hδ)] with q hqδ hqT
  have hqδ' : 0 ≤ q.1 - δ := sub_nonneg.mpr hqδ.le
  have he : Ioc 0 (q.1 - δ) = Ioc 0 T ∩ Iic (q.1 - δ) := by
    ext r
    exact ⟨fun hr ↦ ⟨⟨hr.1, by dsimp [T]; linarith [hr.2]⟩, hr.2⟩,
      fun hr ↦ ⟨hr.1.1, hr.2⟩⟩
  calc
    (∫ r in Ioc 0 T, G q r) = ∫ r in (0 : ℝ)..q.1 - δ, F q r := by
      simp only [G, intervalIntegral.integral_of_le hqδ', setIntegral_indicator measurableSet_Iic, ← he]
    _ = ∫ h in δ..q.1, jointSourceDX k a g q h := by
      have heq := intervalIntegral.integral_comp_sub_left (a := 0) (b := q.1 - δ)
        (jointSourceDX k a g q) q.1
      rw [sub_sub_cancel, sub_zero] at heq
      exact heq

private theorem jointSource_integralDX {k B M δ : ℝ} {a g : ℝ → ℝ} {q : ℝ × ℝ}
    (hk : 0 ≤ k) (hB : 0 ≤ B) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hδq : δ ≤ q.1) (hy : 0 < q.2)
    (ham : Measurable a) (hgm : Measurable g)
    (hD : ∀ h ∈ Ioc 0 δ, |jointShift k a q.1 h| ≤ B)
    (hG : ∀ h ∈ Ioc 0 δ, |g (q.1 - h)| ≤ M)
    (hgi : IntervalIntegrable (fun h ↦ |g (q.1 - h)|) volume δ q.1) :
    IntervalIntegrable (jointSourceDX k a g q) volume 0 δ ∧
      HasDerivAt (fun y ↦ ∫ h in (0 : ℝ)..q.1, jointSource k a g (q.1, y) h)
        ((∫ h in (0 : ℝ)..δ, jointSourceDX k a g q h) + ∫ h in δ..q.1, jointSourceDX k a g q h) q.2 := by
  let d := fun h ↦ a q.1 - a (q.1 - h)
  let V := fun h ↦ g (q.1 - h)
  have hdm : Measurable d := by unfold d; fun_prop
  have hVm : Measurable V := by unfold V; fun_prop
  have hD' (h : ℝ) (hh : h ∈ Ioc 0 δ) : |d h + (k - 1) * h| ≤ (2 * B) * h := by
    have hb := hD h hh
    unfold jointShift at hb
    rw [abs_div, abs_of_pos (mul_pos (by norm_num) hh.1)] at hb
    exact ((div_le_iff₀ (mul_pos (by norm_num) hh.1)).1 hb).trans_eq (by ring)
  have hN := hasDerivAt_stefanSource_integral_near hk (by positivity) hδ hδ₁ hy hdm hVm hD' hG
  have hF := (hasDerivAt_stefanSource_integral_far (y := q.2) hk hδ hδq hdm hVm hgi).2
  refine ⟨hN.1, (hN.2.add hF).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)⟩
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_stefanSource_near (y := y) hk hδ.le hdm hVm hG)
    (intervalIntegrable_stefanSource_far (y := y) hk hδ hδq hdm hVm hgi)).symm

private theorem jointSourceDX_near_integral_eq {k B M δ : ℝ} {a g : ℝ → ℝ} {q : ℝ × ℝ}
    (hk : 0 ≤ k) (hB : 0 ≤ B) (hδ : 0 < δ) (ham : Measurable a) (hgm : Measurable g)
    (hD : ∀ h ∈ Ioc 0 δ, |jointShift k a q.1 h| ≤ B)
    (hG : ∀ h ∈ Ioc 0 δ, |g (q.1 - h)| ≤ M)
    (hNI : IntervalIntegrable (jointSourceDX k a g q) volume 0 δ) :
    (∫ h in (0 : ℝ)..δ, jointSourceDX k a g q h) =
      -((∫ h in (0 : ℝ)..δ, jointShift k a q.1 h * jointSource k a g q h) +
        ∫ h in (0 : ℝ)..δ, gaussianTimeWeight q.2 h * jointLayerCoeff k (jointShift k a) g q h) := by
  have hR : IntervalIntegrable (fun h ↦ jointShift k a q.1 h * jointSource k a g q h) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le]
    let C := B * ((Real.sqrt (4 * Real.pi))⁻¹ * M)
    have hm : Measurable (fun h ↦ jointShift k a q.1 h * jointSource k a g q h) := by
      unfold jointShift jointSource stefanGaussian heatGaussian
      fun_prop
    refine ((intervalIntegrable_inv_sqrt_of_nonneg hδ.le).const_mul C).1.mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    rw [Real.norm_eq_abs, abs_mul]
    have hsource := norm_stefanSource_le_sqrt (d := fun h ↦ a q.1 - a (q.1 - h))
      (g := fun h ↦ g (q.1 - h)) q.2 hk hh.1 (hG h hh)
    exact (mul_le_mul (hD h hh) hsource (abs_nonneg _) hB).trans_eq (by dsimp [C]; ring)
  have hJ : IntervalIntegrable (fun h ↦ gaussianTimeWeight q.2 h * jointLayerCoeff k (jointShift k a) g q h)
      volume 0 δ := by
    apply (hNI.neg.sub hR).congr_uIoo
    rw [uIoo_of_le hδ.le]
    intro h hh
    change -jointSourceDX k a g q h - jointShift k a q.1 h * jointSource k a g q h = _
    rw [jointSourceDX_eq hh.1]
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le hδ.le (fun h hh ↦ jointSourceDX_eq hh.1 _ _ _ _),
    intervalIntegral.integral_neg, intervalIntegral.integral_add hR hJ]

private noncomputable def jointProfile (k : ℝ) (f : ℝ → ℝ → ℝ) (a g : ℝ → ℝ) (s y : ℝ) : ℝ :=
  f s y + k * ∫ h in (0 : ℝ)..s, jointSource k a g (s, y) h

set_option maxHeartbeats 800000 in
private theorem exists_tendsto_deriv_jointProfile {k t δ B M : ℝ} {a g : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hk : 0 ≤ k) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hδt : δ < t) (hB : 0 ≤ B)
    (ha : Continuous a) (hgm : Measurable g) (hgC : ContinuousOn g (Ioi 0))
    (hf : ∀ s > 0, Differentiable ℝ (f s))
    (hAc : ContinuousAt (fun q : ℝ × ℝ ↦ deriv (f q.1) q.2) (t, 0))
    (hgi : IntervalIntegrable (fun r ↦ |g r|) volume 0 (t + δ))
    (hQ : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, 0), ∀ h ∈ Ioc 0 δ, |jointShift k a q.1 h| ≤ B)
    (hG : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, 0), ∀ h ∈ Ioc 0 δ, |g (q.1 - h)| ≤ M) :
    ∃ L, Tendsto (fun q : ℝ × ℝ ↦ deriv (jointProfile k f a g q.1) q.2)
      (𝓝[inwardSpatialDomain] (t, 0)) (𝓝 L) := by
  have hR := continuousAt_jointSource_near_regular hk hδ hδt hB ha hgm hgC hQ hG
  have hJ := tendsto_jointLayerCoeff hδ hk hB ((hgC t (hδ.trans hδt)).continuousAt
      (Ioi_mem_nhds (hδ.trans hδt))) hgm
    (Q := jointShift k a) (fun t ↦ by have := ha.measurable; unfold jointShift; fun_prop)
    (hQ.mono fun _ hq h hh ↦ hq h ⟨hh.1, hh.2.le⟩)
    (hG.mono fun _ hq h hh ↦ hq h ⟨hh.1, hh.2.le⟩)
  have hF := continuousAt_jointSourceDX_far hk hδ hδt ha hgm hgi
  have hT := (hAc.tendsto.mono_left nhdsWithin_le_nhds).add
    (((hF.tendsto.mono_left nhdsWithin_le_nhds).sub
      ((hR.tendsto.mono_left nhdsWithin_le_nhds).add hJ)).const_mul k)
  refine ⟨_, hT.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := inwardSpatialDomain),
    nhdsWithin_le_nhds hQ, nhdsWithin_le_nhds hG,
    nhdsWithin_le_nhds (continuousAt_const.eventually_lt continuous_fst.continuousAt hδt),
    nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually_lt continuousAt_const
      (lt_add_of_pos_right t hδ))] with q hq hqD hqG hqδ hqT
  have hqδ' : δ ≤ q.1 := hqδ.le
  have hqI : IntervalIntegrable (fun h ↦ |g (q.1 - h)|) volume δ q.1 := by
    have hi : IntervalIntegrable (fun r ↦ |g r|) volume 0 (q.1 - δ) := hgi.mono_set
      (uIcc_subset_uIcc_left (by
        rw [uIcc_of_le (by linarith : 0 ≤ t + δ)]
        exact ⟨sub_nonneg.mpr hqδ', by linarith⟩))
    simpa only [sub_zero, sub_sub_cancel] using (hi.comp_sub_left q.1).symm
  have hInt := jointSource_integralDX hk hB hδ hδ₁ hqδ' hq.2 ha.measurable hgm hqD hqG hqI
  have hAd := (hf q.1 (hδ.trans hqδ) q.2).hasDerivAt
  have hD := (hAd.add (hInt.2.const_mul k)).deriv
  change deriv (jointProfile k f a g q.1) q.2 = _ at hD
  rw [hD, jointSourceDX_near_integral_eq hk hB hδ ha.measurable hgm hqD hqG hInt.1]
  ring

/-- The arbitrary free profile and the moving Gaussian layer have a joint
continuation-side spatial derivative limit at positive wall time. -/
theorem exists_tendsto_deriv_stefanProfileWithFree_joint {t : ℝ} {a g : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} (ht : 0 < t) (ha : Continuous a)
    (hLip : ∀ ε > 0, ∃ A : ℝ≥0, LipschitzOnWith A a (Ici ε))
    (hgm : Measurable g) (hgC : ContinuousOn g (Ioi 0))
    (hgi : ∀ T > 0, IntervalIntegrable (fun r ↦ |g r|) volume 0 T)
    (hf : ∀ s > 0, Differentiable ℝ (f s))
    (hAc : ContinuousAt (fun q : ℝ × ℝ ↦ deriv (f q.1) q.2) (t, 0)) :
    ∃ L, Tendsto (fun q : ℝ × ℝ ↦ deriv (stefanProfileWithFree q.1 (f q.1)
      (fun h ↦ a q.1 - a (q.1 - h)) (fun h ↦ g (q.1 - h))) q.2)
      (𝓝[(univ : Set ℝ) ×ˢ Ioi (0 : ℝ)] (t, 0)) (𝓝 L) := by
  let δ := min (t / 4) 1
  have ht₄ : 0 < t / 4 := by positivity
  have hδ : 0 < δ := lt_min ht₄ zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδt₄ : δ ≤ t / 4 := min_le_left _ _
  have hδt : δ < t := by linarith
  obtain ⟨A, hA⟩ := hLip (t / 4) ht₄
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := t / 4) (b := t + δ)).exists_bound_of_continuousOn
    (hgC.mono fun _ hq ↦ ht₄.trans_le hq.1)
  have hwindow : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, 0), t - δ < q.1 ∧ q.1 < t + δ :=
    (continuousAt_const.eventually_lt continuous_fst.continuousAt (sub_lt_self t hδ)).and
      (continuous_fst.continuousAt.eventually_lt continuousAt_const (lt_add_of_pos_right t hδ))
  have hwindow' (q : ℝ × ℝ) (hq : t - δ < q.1 ∧ q.1 < t + δ) (h : ℝ) (hh : h ∈ Ioc 0 δ) :
      q.1 - h ∈ Icc (t / 4) (t + δ) :=
    ⟨by linarith [hq.1, hh.2], (sub_le_self _ hh.1.le).trans hq.2.le⟩
  have hG : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, 0), ∀ h ∈ Ioc 0 δ, |g (q.1 - h)| ≤ M :=
    hwindow.mono fun q hq h hh ↦ by simpa only [Real.norm_eq_abs] using hM _ (hwindow' q hq h hh)
  have hQ : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, 0), ∀ h ∈ Ioc 0 δ, |jointShift 1 a q.1 h| ≤ (A : ℝ) / 2 := by
    filter_upwards [hwindow] with q hq
    intro h hh
    have hr := (hwindow' q hq h hh).1
    have hq' : q.1 ∈ Ici (t / 4) := hr.trans (sub_le_self _ hh.1.le)
    have hDisp := hA.dist_le_mul q.1 hq' (q.1 - h) hr
    rw [Real.dist_eq, Real.dist_eq, sub_sub_cancel, abs_of_pos hh.1] at hDisp
    have hh₀ := hh.1
    have hd : 0 < 2 * h := by positivity
    rw [jointShift, sub_self, zero_mul, add_zero, abs_div, abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr (hDisp.trans_eq (by ring))
  obtain ⟨L, hL⟩ := exists_tendsto_deriv_jointProfile zero_le_one hδ hδ₁ hδt
    (show 0 ≤ (A : ℝ) / 2 by positivity) ha hgm hgC hf hAc (hgi _ (by positivity)) hQ hG
  have he (s : ℝ) : jointProfile 1 f a g s = stefanProfileWithFree s (f s)
      (fun h ↦ a s - a (s - h)) (fun h ↦ g (s - h)) := by
    funext y
    simp only [jointProfile, jointSource, one_mul, stefanProfileWithFree, stefanSource]
  exact ⟨L, by simpa only [he, inwardSpatialDomain] using hL⟩

/-- As maturity and inward spatial distance approach a point on the moving
exercise boundary, the spatial velocity derivative approaches its Stefan trace. -/
theorem tendsto_logStockStefanProfile_deriv_at_interface {p : Parameters} {b : ℝ → ℝ} {t : ℝ}
    (hb : IsExerciseBoundary p b) (ht : 0 < t) :
    Tendsto (fun q : ℝ × ℝ ↦ deriv (logStockStefanProfile p b (diffusionDiscountRate p) q.1) q.2)
      (𝓝[(univ : Set ℝ) ×ˢ Ioi (0 : ℝ)] (t, 0))
      (𝓝 (-diffusionDiscountRate p * deriv (logStockBoundary p b) t)) := by
  let a := fun s ↦ logStockBoundary p b (max s 0)
  let g := deriv (logStockBoundary p b)
  let k := diffusionDiscountRate p
  let δ := min (t / 4) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδt₄ : δ ≤ t / 4 := min_le_left _ _
  have hδt : δ < t := by linarith
  have hk : 0 ≤ k := (div_pos p.rate_pos (diffusionTimeScale_pos p)).le
  have ha : Continuous a := (continuousOn_logStockBoundary hb).comp_continuous
    (continuous_id.max continuous_const) (fun s ↦ le_max_right s 0)
  obtain ⟨hDiff, hgC⟩ := logStockBoundary_regular_of_isExerciseBoundary hb
  obtain ⟨A, hA, hL⟩ := logStockBoundary_tail_lipschitz_of_isExerciseBoundary hb (t / 4) (by positivity)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := t / 4) (b := t + δ)).exists_bound_of_continuousOn
    (hgC.mono fun _ hs ↦ (show 0 < t / 4 by positivity).trans_le hs.1)
  let B := (A + |k - 1|) / 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hwindow : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, 0), t - δ < q.1 ∧ q.1 < t + δ :=
    (continuousAt_const.eventually_lt continuous_fst.continuousAt (sub_lt_self t hδ)).and
      (continuous_fst.continuousAt.eventually_lt continuousAt_const (lt_add_of_pos_right t hδ))
  have hwindow' (q : ℝ × ℝ) (hq : t - δ < q.1 ∧ q.1 < t + δ) (h : ℝ) (hh : h ∈ Ioc 0 δ) :
      q.1 - h ∈ Icc (t / 4) (t + δ) := by
    exact ⟨by linarith [hq.1, hh.2], (sub_le_self _ hh.1.le).trans hq.2.le⟩
  have hG : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, 0), ∀ h ∈ Ioc 0 δ, |g (q.1 - h)| ≤ M :=
    hwindow.mono fun q hq h hh ↦ by simpa only [g, Real.norm_eq_abs] using hM _ (hwindow' q hq h hh)
  have hQ : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, 0), ∀ h ∈ Ioc 0 δ, |jointShift k a q.1 h| ≤ B := by
    filter_upwards [hwindow] with q hq
    intro h hh
    have hlow := (hwindow' q hq h hh).1
    have hq₀ : 0 ≤ q.1 := by linarith [hq.1]
    have hr₀ : 0 ≤ q.1 - h := by linarith
    have hle := sub_le_self q.1 hh.1.le
    have hDisp : |a q.1 - a (q.1 - h)| ≤ A * h := by
      simp only [a, max_eq_left hq₀, max_eq_left hr₀]
      rw [abs_of_nonpos (sub_nonpos.mpr (antitoneOn_logStockBoundary hb hr₀ hq₀ hle)),
        neg_sub]
      simpa only [sub_sub_cancel] using hL _ hlow q.1 hle
    have hnum : |a q.1 - a (q.1 - h) + (k - 1) * h| ≤ (A + |k - 1|) * h := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hh.1, add_mul]
      exact add_le_add hDisp le_rfl
    unfold jointShift
    rw [abs_div, abs_of_pos (mul_pos (by norm_num) hh.1)]
    exact (div_le_iff₀ (mul_pos (by norm_num) hh.1)).2 (hnum.trans_eq (by dsimp [B]; ring))
  have hgi := (intervalIntegrable_abs_deriv_logStockBoundary hb hDiff (T := t + δ) (by positivity)).1
  let f (s y : ℝ) := stefanGaussian k s (a s + y)
  let D (q : ℝ × ℝ) :=
    -((a q.1 + q.2 + (k - 1) * q.1) / (2 * q.1)) * stefanGaussian k q.1 (a q.1 + q.2)
  have hD (q : ℝ × ℝ) : HasDerivAt (f q.1) (D q) q.2 := by
    simpa only [f, D, Function.comp_def, id_eq, mul_one] using
      (hasDerivAt_stefanGaussian_space k q.1 (a q.1 + q.2)).comp q.2
        ((hasDerivAt_id q.2).const_add (a q.1))
  have hAc : ContinuousAt (fun q : ℝ × ℝ ↦ deriv (f q.1) q.2) (t, 0) := by
    simp only [fun q ↦ (hD q).deriv]
    have hr : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
    unfold D stefanGaussian heatGaussian
    fun_prop (disch := positivity)
  obtain ⟨L, hT⟩ := exists_tendsto_deriv_jointProfile hk hδ hδ₁ hδt hB ha
    (measurable_deriv (logStockBoundary p b)) hgC
    (fun s _ y ↦ (hD (s, y)).differentiableAt) hAc hgi hQ hG
  have he (s : ℝ) (hs : 0 < s) : jointProfile k f a g s = logStockStefanProfile p b k s := by
    funext y
    simp only [jointProfile, jointSource, f, a, g, max_eq_left hs.le, logStockStefanProfile,
      stefanProfile, stefanSource]
  have hJ : Tendsto (fun q : ℝ × ℝ ↦ deriv (logStockStefanProfile p b k q.1) q.2)
      (𝓝[inwardSpatialDomain] (t, 0)) (𝓝 L) := by
    apply hT.congr'
    filter_upwards [nhdsWithin_le_nhds (continuousAt_const.eventually_lt continuous_fst.continuousAt ht)] with q hq
    rw [he q.1 hq]
  have hmap : Continuous (fun y : ℝ ↦ (t, y)) := by fun_prop
  have hmap' : Tendsto (fun y : ℝ ↦ (t, y)) (𝓝[>] 0) (𝓝[inwardSpatialDomain] (t, 0)) :=
    (hmap.continuousAt.continuousWithinAt).tendsto_nhdsWithin
      (fun _ hy ↦ ⟨trivial, hy⟩)
  have hlim : L = -k * g t := tendsto_nhds_unique (hJ.comp hmap')
    (logStockStefanProfile_inward_trace_of_isExerciseBoundary hb ht).2.1
  rwa [hlim] at hJ

/-- The closed-half-line spatial derivative is jointly continuous at the
interface. At zero it is the inward derivative. -/
theorem continuousWithinAt_logStockStefanProfile_derivWithin_at_interface
    {p : Parameters} {b : ℝ → ℝ} {t : ℝ} (hb : IsExerciseBoundary p b) (ht : 0 < t) :
    ContinuousWithinAt (fun q : ℝ × ℝ ↦ derivWithin
      (logStockStefanProfile p b (diffusionDiscountRate p) q.1) (Ici 0) q.2)
      ((univ : Set ℝ) ×ˢ Ici (0 : ℝ)) (t, 0) := by
  let k := diffusionDiscountRate p
  let g := deriv (logStockBoundary p b)
  let f := fun q : ℝ × ℝ ↦ derivWithin (logStockStefanProfile p b k q.1) (Ici 0) q.2
  have htr (s : ℝ) (hs : 0 < s) : f (s, 0) = -k * g s :=
    (logStockStefanProfile_inward_trace_of_isExerciseBoundary hb hs).2.2.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hsets : (univ : Set ℝ) ×ˢ Ici (0 : ℝ) =
      (univ ×ˢ Ioi (0 : ℝ)) ∪ (univ ×ˢ {(0 : ℝ)}) := by
    ext q
    simp only [mem_prod, mem_univ, true_and, mem_Ici, mem_union, mem_Ioi, mem_singleton_iff]
    exact ⟨fun h ↦ h.lt_or_eq.imp_right Eq.symm, fun h ↦ h.elim le_of_lt (fun e ↦ by simp [e])⟩
  change ContinuousWithinAt f _ _
  rw [hsets, continuousWithinAt_union]
  constructor
  · rw [ContinuousWithinAt, htr t ht]
    apply (tendsto_logStockStefanProfile_deriv_at_interface hb ht).congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (derivWithin_of_mem_nhds (Ici_mem_nhds hq.2)).symm
  · rw [ContinuousWithinAt, htr t ht]
    have hgC := (logStockBoundary_regular_of_isExerciseBoundary hb).2
    have hgc : ContinuousAt (fun q : ℝ × ℝ ↦ -k * g q.1) (t, 0) :=
      (((hgC t ht).continuousAt (Ioi_mem_nhds ht)).comp (x := (t, 0)) continuous_fst.continuousAt).const_mul (-k)
    apply (hgc.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (continuousAt_const.eventually_lt continuous_fst.continuousAt ht)] with q hq hq₁
    have hq₂ : q.2 = 0 := hq.2
    exact (htr q.1 hq₁).symm.trans (congrArg f (Prod.ext rfl hq₂.symm))

end AmericanPut
