import AmericanPut.Analysis.QuadrantContinuation

/-! # Holomorphic continuations of finite radius -/

namespace AmericanPut

open Complex Filter Function MeasureTheory Set
open scoped Interval Topology

/-- The open upper-right quadrant intersected with the ball of radius $R$. -/
def truncatedUpperRightQuadrant (R : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ 0 < z.im ∧ ‖z‖ < R}

/-- The truncated quadrant together with its real and imaginary edges. -/
def truncatedUpperRightQuadrantWithTrace (R : ℝ) : Set ℂ :=
  {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ ‖z‖ < R}

theorem isOpen_truncatedUpperRightQuadrant (R : ℝ) :
    IsOpen (truncatedUpperRightQuadrant R) :=
  (Complex.isOpen_re_gt 0).inter
    ((Complex.isOpen_im_gt 0).inter (isOpen_lt continuous_norm continuous_const))

/-- The real trace of a holomorphic function on the quadrant truncated at radius $R$. -/
def HasTruncatedQuadrantContinuation (R : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (truncatedUpperRightQuadrant R) ∧
    ContinuousOn F (truncatedUpperRightQuadrantWithTrace R) ∧
    ∀ x ∈ Ico 0 R, F (x : ℂ) = f x

theorem HasQuadrantContinuation.truncate {f : ℝ → ℂ} (hf : HasQuadrantContinuation f)
    (R : ℝ) : HasTruncatedQuadrantContinuation R f := by
  obtain ⟨F, hFa, hFc, hF⟩ := hf
  exact ⟨F, hFa.mono (fun _ hz ↦ ⟨hz.1, hz.2.1⟩),
    hFc.mono (fun _ hz ↦ ⟨hz.1, hz.2.1⟩), fun x hx ↦ hF x hx.1⟩

namespace HasTruncatedQuadrantContinuation

theorem mono {R r : ℝ} {f : ℝ → ℂ}
    (hf : HasTruncatedQuadrantContinuation R f) (hr : r ≤ R) :
    HasTruncatedQuadrantContinuation r f := by
  obtain ⟨F, hFa, hFc, hF⟩ := hf
  exact ⟨F, hFa.mono (fun _ hz ↦ ⟨hz.1, hz.2.1, hz.2.2.trans_le hr⟩),
    hFc.mono (fun _ hz ↦ ⟨hz.1, hz.2.1, hz.2.2.trans_le hr⟩),
    fun x hx ↦ hF x ⟨hx.1, hx.2.trans_le hr⟩⟩

theorem congr {R : ℝ} {f g : ℝ → ℂ} (hf : HasTruncatedQuadrantContinuation R f)
    (hfg : EqOn f g (Ico 0 R)) : HasTruncatedQuadrantContinuation R g := by
  obtain ⟨F, hFa, hFc, hF⟩ := hf
  exact ⟨F, hFa, hFc, fun x hx ↦ (hF x hx).trans (hfg hx)⟩

protected theorem zero (R : ℝ) : HasTruncatedQuadrantContinuation R (0 : ℝ → ℂ) :=
  HasQuadrantContinuation.zero.truncate R

protected theorem add {R : ℝ} {f g : ℝ → ℂ}
    (hf : HasTruncatedQuadrantContinuation R f) (hg : HasTruncatedQuadrantContinuation R g) :
    HasTruncatedQuadrantContinuation R (f + g) := by
  obtain ⟨F, hFa, hFc, hF⟩ := hf
  obtain ⟨G, hGa, hGc, hG⟩ := hg
  exact ⟨F + G, hFa.add hGa, hFc.add hGc, fun x hx ↦ by simp [hF x hx, hG x hx]⟩

protected theorem sub {R : ℝ} {f g : ℝ → ℂ}
    (hf : HasTruncatedQuadrantContinuation R f) (hg : HasTruncatedQuadrantContinuation R g) :
    HasTruncatedQuadrantContinuation R (f - g) := by
  obtain ⟨F, hFa, hFc, hF⟩ := hf
  obtain ⟨G, hGa, hGc, hG⟩ := hg
  exact ⟨F - G, hFa.sub hGa, hFc.sub hGc, fun x hx ↦ by simp [hF x hx, hG x hx]⟩

protected theorem mul {R : ℝ} {f g : ℝ → ℂ}
    (hf : HasTruncatedQuadrantContinuation R f) (hg : HasTruncatedQuadrantContinuation R g) :
    HasTruncatedQuadrantContinuation R (f * g) := by
  obtain ⟨F, hFa, hFc, hF⟩ := hf
  obtain ⟨G, hGa, hGc, hG⟩ := hg
  exact ⟨F * G, hFa.mul hGa, hFc.mul hGc, fun x hx ↦ by simp [hF x hx, hG x hx]⟩

protected theorem finset_sum {ι : Type*} {R : ℝ} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, HasTruncatedQuadrantContinuation R (f i)) :
    HasTruncatedQuadrantContinuation R (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasTruncatedQuadrantContinuation.zero R
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

end HasTruncatedQuadrantContinuation

private theorem norm_scale_le {r : ℝ} (hr : r ∈ Icc 0 1) (z : ℂ) :
    ‖(r : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hr.2

private theorem continuousOn_segmentIntegrand_on {S : Set ℂ} {F G : ℂ → ℂ}
    (hS : ∀ {r : ℝ} {z}, r ∈ Icc 0 1 → z ∈ S → (r : ℂ) * z ∈ S)
    (hF : ContinuousOn F S) (hG : ContinuousOn G S) :
    ContinuousOn (uncurry (fun (z : ℂ) (t : ℝ) ↦ F ((t : ℂ) * z) * G ((1 - (t : ℂ)) * z)))
      (S ×ˢ [[(0 : ℝ), 1]]) := by
  apply (hF.comp (f := fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1) (by fun_prop) ?_).mul
    (hG.comp (f := fun p : ℂ × ℝ ↦ (1 - (p.2 : ℂ)) * p.1) (by fun_prop) ?_)
  · intro p hp
    exact hS (by simpa using hp.2) hp.1
  · intro p hp
    have ht : p.2 ∈ Icc (0 : ℝ) 1 := by simpa using hp.2
    simpa only [ofReal_sub, ofReal_one] using
      hS (r := 1 - p.2) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩ hp.1

private theorem continuousOn_segmentConvolution_truncated {R : ℝ} {F G : ℂ → ℂ}
    (hF : ContinuousOn F (truncatedUpperRightQuadrantWithTrace R))
    (hG : ContinuousOn G (truncatedUpperRightQuadrantWithTrace R)) :
    ContinuousOn (segmentConvolution F G) (truncatedUpperRightQuadrantWithTrace R) := by
  intro z hz
  let r := (‖z‖ + R) / 2
  have hzr : ‖z‖ < r := by dsimp [r]; linarith only [hz.2.2]
  have hr : r < R := by dsimp [r]; linarith only [hz.2.2]
  let S := closedUpperRightQuadrant ∩ {w : ℂ | ‖w‖ ≤ r}
  have hS : IsClosed S :=
    ((isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_const continuous_im)).inter
      (isClosed_le continuous_norm continuous_const)
  have hsub : S ⊆ truncatedUpperRightQuadrantWithTrace R :=
    fun _ hw ↦ ⟨hw.1.1, hw.1.2, hw.2.trans_lt hr⟩
  have hscale {c : ℝ} {w : ℂ} (hc : c ∈ Icc 0 1) (hw : w ∈ S) : (c : ℂ) * w ∈ S := by
    refine ⟨?_, (norm_scale_le hc w).trans hw.2⟩
    simpa [closedUpperRightQuadrant, mul_re, mul_im] using
      (show 0 ≤ c * w.re ∧ 0 ≤ c * w.im from
        ⟨mul_nonneg hc.1 hw.1.1, mul_nonneg hc.1 hw.1.2⟩)
  have hcont : ContinuousOn (segmentConvolution F G) S :=
    continuous_id.continuousOn.mul
      (continuousOn_intervalIntegral_closed hS
        (continuousOn_segmentIntegrand_on hscale (hF.mono hsub) (hG.mono hsub)))
  refine (hcont z ⟨⟨hz.1, hz.2.1⟩, hzr.le⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_norm (continuous_const (y := r))).mem_nhds hzr)] with w hw hwr
  exact ⟨⟨hw.1, hw.2.1⟩, hwr.le⟩

private theorem analyticOnNhd_segmentConvolution_truncated {R : ℝ} {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (truncatedUpperRightQuadrant R))
    (hG : AnalyticOnNhd ℂ G (truncatedUpperRightQuadrant R))
    (hFc : ContinuousOn F (truncatedUpperRightQuadrantWithTrace R))
    (hGc : ContinuousOn G (truncatedUpperRightQuadrantWithTrace R)) :
    AnalyticOnNhd ℂ (segmentConvolution F G) (truncatedUpperRightQuadrant R) := by
  have hscale_closed {c : ℝ} {z : ℂ} (hc : c ∈ Icc 0 1)
      (hz : z ∈ truncatedUpperRightQuadrantWithTrace R) :
      (c : ℂ) * z ∈ truncatedUpperRightQuadrantWithTrace R := by
    refine ⟨?_, ?_, (norm_scale_le hc z).trans_lt hz.2.2⟩
    · simpa [mul_re] using mul_nonneg hc.1 hz.1
    · simpa [mul_im] using mul_nonneg hc.1 hz.2.1
  have hscale (P : ℂ → ℂ) (hP : AnalyticOnNhd ℂ P (truncatedUpperRightQuadrant R))
      {c : ℝ} (hc : c ∈ Icc 0 1) :
      AnalyticOnNhd ℂ (fun z ↦ P ((c : ℂ) * z)) (truncatedUpperRightQuadrant R) := by
    rcases hc.1.eq_or_lt with rfl | hpos
    · simpa using (analyticOnNhd_const :
        AnalyticOnNhd ℂ (fun _ : ℂ ↦ P 0) (truncatedUpperRightQuadrant R))
    · intro z hz
      have hmem : (c : ℂ) * z ∈ truncatedUpperRightQuadrant R := by
        refine ⟨?_, ?_, (norm_scale_le hc z).trans_lt hz.2.2⟩
        · simpa [mul_re] using mul_pos hpos hz.1
        · simpa [mul_im] using mul_pos hpos hz.2.1
      exact (hP _ hmem).comp (analyticAt_const.mul analyticAt_id)
  refine analyticOnNhd_id.mul (analyticOnNhd_intervalIntegral (isOpen_truncatedUpperRightQuadrant R)
    ((continuousOn_segmentIntegrand_on hscale_closed hFc hGc).mono
      (prod_mono_left (fun _ hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2⟩))) ?_)
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
  simpa only [ofReal_sub, ofReal_one] using
    (hscale F hF ht').mul (hscale G hG ⟨sub_nonneg.mpr ht'.2, sub_le_self _ ht'.1⟩)

/-- Ray convolution only uses trace values between zero and its argument. -/
protected theorem HasTruncatedQuadrantContinuation.rayConvolution {R : ℝ} {f g : ℝ → ℂ}
    (hf : HasTruncatedQuadrantContinuation R f) (hg : HasTruncatedQuadrantContinuation R g) :
    HasTruncatedQuadrantContinuation R (rayConvolution f g) := by
  obtain ⟨F, hFa, hFc, hF⟩ := hf
  obtain ⟨G, hGa, hGc, hG⟩ := hg
  refine ⟨segmentConvolution F G, analyticOnNhd_segmentConvolution_truncated hFa hGa hFc hGc,
    continuousOn_segmentConvolution_truncated hFc hGc, fun x hx ↦ ?_⟩
  rcases hx.1.eq_or_lt with rfl | hx'
  · simp [segmentConvolution]
  rw [segmentConvolution_ofReal hx']
  simp only [rayConvolution, posConvolution, indicator_of_mem (mem_Ioi.mpr hx'),
    ContinuousLinearMap.mul_apply']
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hx'.le] at ht
  change F (t : ℂ) * G ((x - t : ℝ) : ℂ) = f t * g (x - t)
  rw [hF t ⟨ht.1, ht.2.trans_lt hx.2⟩,
    hG (x - t) ⟨sub_nonneg.mpr ht.2, (sub_le_self _ ht.1).trans_lt hx.2⟩]

private noncomputable def quadrantToTruncated (R : ℝ) (z : ℂ) : ℂ :=
  (R : ℂ) * (z / (1 + z))

private theorem quadrantToTruncated_re (R : ℝ) (z : ℂ) :
    (quadrantToTruncated R z).re =
      R * ((z.re * (1 + z.re) + z.im ^ 2) / normSq (1 + z)) := by
  simp only [quadrantToTruncated, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    div_re, add_re, one_re, add_im, one_im, zero_add]
  rw [← add_div, sq]

private theorem quadrantToTruncated_im (R : ℝ) (z : ℂ) :
    (quadrantToTruncated R z).im = R * (z.im / normSq (1 + z)) := by
  simp only [quadrantToTruncated, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
    div_im, add_re, one_re, add_im, one_im, zero_add]
  rw [← sub_div]
  ring

private theorem one_add_ne_zero_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) : 1 + z ≠ 0 := by
  intro he
  have hre := congrArg Complex.re he
  simp only [add_re, one_re, zero_re] at hre
  linarith

private theorem norm_quadrantToTruncated_lt {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖quadrantToTruncated R z‖ < R := by
  have hnormSq : normSq z < normSq (1 + z) := by
    simp only [normSq_apply, add_re, add_im, one_re, one_im, zero_add]
    nlinarith
  have hnorm : ‖z‖ < ‖1 + z‖ := Real.sqrt_lt_sqrt (normSq_nonneg z) hnormSq
  rw [quadrantToTruncated, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
  apply mul_lt_of_lt_one_right hR
  exact (div_lt_one (norm_pos_iff.mpr (one_add_ne_zero_of_re_nonneg hz))).mpr hnorm

private theorem quadrantToTruncated_ofReal (R t : ℝ) :
    quadrantToTruncated R (t : ℂ) = ((R * (t / (1 + t)) : ℝ) : ℂ) := by
  simp [quadrantToTruncated, ofReal_mul, ofReal_div, ofReal_add]

/-- A zero trace on a positive initial interval vanishes throughout the truncated real ray. -/
theorem HasTruncatedQuadrantContinuation.eq_zero_of_zero_interval {R : ℝ} {f : ℝ → ℂ}
    (hf : HasTruncatedQuadrantContinuation R f) {δ : ℝ} (hδ : 0 < δ)
    (hzero : ∀ y ∈ Ioo 0 δ, f y = 0) : ∀ x > 0, x < R → f x = 0 := by
  obtain ⟨F, hFa, hFc, hF⟩ := hf
  intro x hx hxR
  have hR : 0 < R := hx.trans hxR
  let φ := quadrantToTruncated R
  have hmap : MapsTo φ upperRightQuadrant (truncatedUpperRightQuadrant R) := by
    intro z hz
    have hden := normSq_pos.mpr (one_add_ne_zero_of_re_nonneg hz.1.le)
    refine ⟨?_, ?_, norm_quadrantToTruncated_lt hR hz.1.le⟩
    · rw [quadrantToTruncated_re]
      exact mul_pos hR (div_pos
        (add_pos_of_pos_of_nonneg (mul_pos hz.1 (by linarith [hz.1])) (sq_nonneg _)) hden)
    · rw [quadrantToTruncated_im]
      exact mul_pos hR (div_pos hz.2 hden)
  have hmapc : MapsTo φ upperRightQuadrantWithTrace (truncatedUpperRightQuadrantWithTrace R) := by
    intro z hz
    have hden := normSq_nonneg (1 + z)
    refine ⟨?_, ?_, norm_quadrantToTruncated_lt hR hz.1.le⟩
    · rw [quadrantToTruncated_re]
      exact mul_nonneg hR.le (div_nonneg
        (add_nonneg (mul_nonneg hz.1.le (by linarith [hz.1])) (sq_nonneg _)) hden)
    · rw [quadrantToTruncated_im]
      exact mul_nonneg hR.le (div_nonneg hz.2 hden)
  have hΦa : AnalyticOnNhd ℂ φ upperRightQuadrant := by
    intro z hz
    have hv : AnalyticAt ℂ (fun w : ℂ ↦ w) z := analyticAt_id
    have hden : AnalyticAt ℂ (fun w : ℂ ↦ 1 + w) z :=
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) z).add hv
    have hdiv : AnalyticAt ℂ (fun w : ℂ ↦ w / (1 + w)) z :=
      hv.div hden (one_add_ne_zero_of_re_nonneg hz.1.le)
    exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (R : ℂ)) z).mul hdiv
  have hΦc : ContinuousOn φ upperRightQuadrantWithTrace := by
    have hv : Continuous (fun w : ℂ ↦ w) := continuous_id
    have hden : Continuous (fun z : ℂ ↦ 1 + z) := continuous_const.add hv
    have hdiv : ContinuousOn (fun w : ℂ ↦ w / (1 + w)) upperRightQuadrantWithTrace :=
      hv.continuousOn.div hden.continuousOn
        (fun _ hz ↦ one_add_ne_zero_of_re_nonneg hz.1.le)
    exact continuousOn_const.mul hdiv
  have hsmall (t : ℝ) (ht : t ∈ Ioo 0 (δ / R)) : (F ∘ φ) (t : ℂ) = 0 := by
    have hden : 0 < 1 + t := by linarith only [ht.1]
    have ht' : R * (t / (1 + t)) ∈ Ioo 0 R :=
      ⟨mul_pos hR (div_pos ht.1 hden), mul_lt_of_lt_one_right hR
        ((div_lt_one hden).mpr (by linarith))⟩
    change F (quadrantToTruncated R (t : ℂ)) = 0
    rw [quadrantToTruncated_ofReal, hF _ ⟨ht'.1.le, ht'.2⟩]
    refine hzero _ ⟨ht'.1, ?_⟩
    have hquot : t / (1 + t) ≤ t := (div_le_iff₀ hden).mpr (by nlinarith [sq_nonneg t])
    exact (mul_le_mul_of_nonneg_left hquot hR.le).trans_lt
      (by simpa [mul_comm R t] using (lt_div_iff₀ hR).mp ht.2)
  have hall := trace_eq_zero_of_zero_interval (hFa.comp hΦa hmap)
    (hFc.comp hΦc hmapc) (div_pos hδ hR) hsmall
  let t := x / (R - x)
  have ht : 0 < t := div_pos hx (sub_pos.mpr hxR)
  have hreal : R * (t / (1 + t)) = x := by
    have hden : 1 + t ≠ 0 := (by positivity : 0 < 1 + t).ne'
    dsimp only [t] at hden ⊢
    field_simp [(sub_pos.mpr hxR).ne', hden]
    ring
  have h := hall t ht
  change F (quadrantToTruncated R (t : ℂ)) = 0 at h
  simpa only [quadrantToTruncated_ofReal, hreal, hF x ⟨hx.le, hxR⟩] using h

end AmericanPut
