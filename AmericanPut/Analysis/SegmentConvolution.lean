import AmericanPut.Analysis.ShiftConvolution
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Forward convolution of analytic functions

Integration of a jointly continuous family of holomorphic functions over a compact real
interval preserves holomorphy. This follows from Morera's theorem and Fubini's theorem.
The segment formula then gives the analytic continuation of the forward convolution.
-/

open Complex Filter Function MeasureTheory Metric Set
open scoped Interval Topology

namespace AmericanPut

section ParameterIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem continuousOn_intervalIntegral_compact {X : Type*} [MetricSpace X]
    {a b : ℝ} {K : Set X} {F : X → ℝ → E} (hK : IsCompact K)
    (hF : ContinuousOn (uncurry F) (K ×ˢ [[a, b]])) :
    ContinuousOn (fun z ↦ ∫ t in a..b, F z t) K := by
  intro z hz
  obtain ⟨C, hC⟩ := (hK.prod isCompact_uIcc).exists_bound_of_continuousOn hF
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact ((hF.uncurry_left w hw).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact Eventually.of_forall fun t ht ↦ hC (w, t) ⟨hw, uIoc_subset_uIcc ht⟩
  · exact Eventually.of_forall fun t ht ↦ hF.uncurry_right t (uIoc_subset_uIcc ht) z hz

omit [CompleteSpace E] in
/-- A compact interval integral of a jointly continuous function on a closed parameter set
is continuous in the parameter. -/
theorem continuousOn_intervalIntegral_closed {X : Type*} [MetricSpace X] [ProperSpace X]
    {a b : ℝ} {K : Set X} {F : X → ℝ → E} (hK : IsClosed K)
    (hF : ContinuousOn (uncurry F) (K ×ˢ [[a, b]])) :
    ContinuousOn (fun z ↦ ∫ t in a..b, F z t) K := by
  intro z hz
  let s := K ∩ closedBall z 1
  have hs : IsCompact s := (isCompact_closedBall z 1).of_isClosed_subset
    (hK.inter isClosed_closedBall) inter_subset_right
  have hcont := continuousOn_intervalIntegral_compact hs (hF.mono (prod_mono_left inter_subset_left))
  refine (hcont z ⟨hz, mem_closedBall_self zero_le_one⟩).mono_of_mem_nhdsWithin ?_
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ zero_lt_one))

omit [CompleteSpace E] in
private theorem intervalIntegral_swap_and_integrable {a b c d : ℝ} {F : ℝ → ℝ → E}
    (hF : ContinuousOn (uncurry F) ([[a, b]] ×ˢ [[c, d]])) :
    (∫ x in a..b, ∫ t in c..d, F x t) = (∫ t in c..d, ∫ x in a..b, F x t) ∧
      IntervalIntegrable (fun t ↦ ∫ x in a..b, F x t) volume c d := by
  refine ⟨intervalIntegral_intervalIntegral_swap
    ((hF.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)), ?_⟩
  have hswap : ContinuousOn (uncurry (fun t x ↦ F x t)) ([[c, d]] ×ˢ [[a, b]]) :=
    hF.comp continuous_swap.continuousOn (fun _ h ↦ ⟨h.2, h.1⟩)
  exact (continuousOn_intervalIntegral_compact isCompact_uIcc hswap).intervalIntegrable

omit [CompleteSpace E] in
private theorem isConservativeOn_intervalIntegral {a b : ℝ} {U : Set ℂ} {F : ℂ → ℝ → E}
    (hF : ContinuousOn (uncurry F) (U ×ˢ [[a, b]]))
    (hFan : ∀ t ∈ [[a, b]], IsConservativeOn (fun z ↦ F z t) U) :
    IsConservativeOn (fun z ↦ ∫ t in a..b, F z t) U := by
  intro z w hrect
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  have hedge {c d : ℝ} (edge : ℝ → ℂ) (hcont : Continuous edge) (hmap : MapsTo edge [[c, d]] U) :=
    intervalIntegral_swap_and_integrable (F := fun x t ↦ F (edge x) t)
      (hF.comp (hcont.continuousOn.prodMap continuous_id.continuousOn)
        (fun p hp ↦ ⟨hmap hp.1, hp.2⟩))
  obtain ⟨hhz, ihz⟩ := hedge (c := z.re) (d := w.re) (fun x ↦ x + z.im * I) (by fun_prop)
    (fun x hx ↦ hrect <| mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩)
  obtain ⟨hhw, ihw⟩ := hedge (c := z.re) (d := w.re) (fun x ↦ x + w.im * I) (by fun_prop)
    (fun x hx ↦ hrect <| mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩)
  obtain ⟨hvw, ivw⟩ := hedge (c := z.im) (d := w.im) (fun x ↦ w.re + x * I) (by fun_prop)
    (fun x hx ↦ hrect <| mem_reProdIm.mpr ⟨by simp, by simpa using hx⟩)
  obtain ⟨hvz, ivz⟩ := hedge (c := z.im) (d := w.im) (fun x ↦ z.re + x * I) (by fun_prop)
    (fun x hx ↦ hrect <| mem_reProdIm.mpr ⟨by simp, by simpa using hx⟩)
  have ivwI : IntervalIntegrable (fun t ↦ I • ∫ x in z.im..w.im, F (w.re + x * I) t)
      volume a b := ivw.smul I
  have ivzI : IntervalIntegrable (fun t ↦ I • ∫ x in z.im..w.im, F (z.re + x * I) t)
      volume a b := ivz.smul I
  rw [hhz, hhw, hvw, hvz, ← intervalIntegral.integral_sub ihz ihw,
    ← intervalIntegral.integral_smul, ← intervalIntegral.integral_add (ihz.sub ihw) ivwI,
    ← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub
      ((ihz.sub ihw).add ivwI) ivzI]
  calc
    _ = ∫ t in a..b, (0 : E) := intervalIntegral.integral_congr (fun t ht ↦ by
      rw [← wedgeIntegral_add_wedgeIntegral_eq z w (fun u ↦ F u t)]
      exact add_eq_zero_iff_eq_neg.mpr (hFan t ht z w hrect))
    _ = 0 := by simp

/-- Holomorphy of a parameter integral over a compact real interval. -/
theorem analyticOnNhd_intervalIntegral {a b : ℝ} {U : Set ℂ} {F : ℂ → ℝ → E}
    (hU : IsOpen U) (hF : ContinuousOn (uncurry F) (U ×ˢ [[a, b]]))
    (hFan : ∀ t ∈ [[a, b]], AnalyticOnNhd ℂ (fun z ↦ F z t) U) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ t in a..b, F z t) U := by
  have hcoef := isConservativeOn_intervalIntegral hF (fun t ht ↦
    (hFan t ht).differentiableOn.isConservativeOn)
  have hcont : ContinuousOn (fun z ↦ ∫ t in a..b, F z t) U := by
    intro z hz
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU z hz
    have hclosed : closedBall z (r / 2) ⊆ U := fun _ hz' ↦
      hrU (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz') (by linarith)))
    have hloc := continuousOn_intervalIntegral_compact (isCompact_closedBall z (r / 2))
      (hF.mono (prod_mono_left hclosed))
    have hr2 : 0 < r / 2 := by positivity
    exact (hloc z (mem_closedBall_self hr2.le)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr2))
  exact ((isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
    ⟨hcoef, hcont⟩).analyticOnNhd hU

end ParameterIntegral

/-- The closed upper right quadrant, including the origin. -/
def closedUpperRightQuadrant : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im}

private theorem isClosed_closedUpperRightQuadrant : IsClosed closedUpperRightQuadrant :=
  (isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_const continuous_im)

/-- Convolution along the complex segment from `0` to `z`. -/
noncomputable def segmentConvolution (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * ∫ t : ℝ in 0..1, f ((t : ℂ) * z) * g ((1 - (t : ℂ)) * z)

private theorem continuousOn_segmentIntegrand {f g : ℂ → ℂ}
    (hf : ContinuousOn f closedUpperRightQuadrant) (hg : ContinuousOn g closedUpperRightQuadrant) :
    ContinuousOn (uncurry (fun (z : ℂ) (t : ℝ) ↦ f ((t : ℂ) * z) * g ((1 - (t : ℂ)) * z)))
      (closedUpperRightQuadrant ×ˢ [[(0 : ℝ), 1]]) := by
  have hmap {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : z ∈ closedUpperRightQuadrant) :
      (r : ℂ) * z ∈ closedUpperRightQuadrant := by
    simpa [closedUpperRightQuadrant, mul_re, mul_im] using
      (show 0 ≤ r * z.re ∧ 0 ≤ r * z.im from ⟨mul_nonneg hr hz.1, mul_nonneg hr hz.2⟩)
  apply (hf.comp (f := fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1) (by fun_prop) ?_).mul
    (hg.comp (f := fun p : ℂ × ℝ ↦ (1 - (p.2 : ℂ)) * p.1) (by fun_prop) ?_)
  · intro p hp
    have ht : p.2 ∈ Icc (0 : ℝ) 1 := by simpa using hp.2
    exact hmap ht.1 hp.1
  · intro p hp
    have ht : p.2 ∈ Icc (0 : ℝ) 1 := by simpa using hp.2
    simpa only [ofReal_sub, ofReal_one] using hmap (sub_nonneg.mpr ht.2) hp.1

/-- Segment convolution has a continuous trace when both factors extend continuously to the
closed quadrant. -/
theorem continuousOn_segmentConvolution {f g : ℂ → ℂ}
    (hf : ContinuousOn f closedUpperRightQuadrant) (hg : ContinuousOn g closedUpperRightQuadrant) :
    ContinuousOn (segmentConvolution f g) closedUpperRightQuadrant :=
  continuous_id.continuousOn.mul
    (continuousOn_intervalIntegral_closed isClosed_closedUpperRightQuadrant
      (continuousOn_segmentIntegrand hf hg))

/-- Segment convolution preserves holomorphy on the upper right quadrant. -/
theorem analyticOnNhd_segmentConvolution {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f upperRightQuadrant) (hg : AnalyticOnNhd ℂ g upperRightQuadrant)
    (hfc : ContinuousOn f closedUpperRightQuadrant) (hgc : ContinuousOn g closedUpperRightQuadrant) :
    AnalyticOnNhd ℂ (segmentConvolution f g) upperRightQuadrant := by
  have hscale (u : ℂ → ℂ) (hu : AnalyticOnNhd ℂ u upperRightQuadrant)
      {c : ℝ} (hc : 0 ≤ c) : AnalyticOnNhd ℂ (fun z ↦ u ((c : ℂ) * z)) upperRightQuadrant := by
    rcases hc.eq_or_lt with rfl | hpos
    · simpa using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ ↦ u 0) upperRightQuadrant)
    · intro z hz
      have hmem : (c : ℂ) * z ∈ upperRightQuadrant := by
        simpa [upperRightQuadrant, mul_re, mul_im] using
          (show 0 < c * z.re ∧ 0 < c * z.im from ⟨mul_pos hpos hz.1, mul_pos hpos hz.2⟩)
      exact (hu _ hmem).comp (analyticAt_const.mul analyticAt_id)
  refine analyticOnNhd_id.mul (analyticOnNhd_intervalIntegral isOpen_upperRightQuadrant
    ((continuousOn_segmentIntegrand hfc hgc).mono (prod_mono_left fun _ hz ↦
      ⟨hz.1.le, hz.2.le⟩)) ?_)
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
  simpa only [ofReal_sub, ofReal_one] using
    (hscale f hf ht'.1).mul (hscale g hg (sub_nonneg.mpr ht'.2))

/-- At a positive real argument, segment convolution is forward convolution of the traces. -/
theorem segmentConvolution_ofReal {f g : ℂ → ℂ} {x : ℝ} (hx : 0 < x) :
    segmentConvolution f g (x : ℂ) =
      posConvolution (fun y : ℝ ↦ f (y : ℂ)) (fun y : ℝ ↦ g (y : ℂ))
        (ContinuousLinearMap.mul ℝ ℂ) volume x := by
  rw [segmentConvolution, posConvolution, indicator_of_mem (mem_Ioi.mpr hx)]
  have hchange := intervalIntegral.integral_comp_mul_right
    (a := (0 : ℝ)) (b := (1 : ℝ)) (fun t : ℝ ↦ f (t : ℂ) * g ((x - t : ℝ) : ℂ)) hx.ne'
  simp only [zero_mul, one_mul] at hchange
  have HEq : (fun t : ℝ ↦ f ((t : ℂ) * (x : ℂ)) * g ((1 - (t : ℂ)) * (x : ℂ))) =
      (fun t : ℝ ↦ f (↑(t * x)) * g (↑(x - t * x))) := by
    ext t
    simp only [ofReal_mul, ofReal_sub]
    rw [sub_mul, one_mul]
  simp_rw [ContinuousLinearMap.mul_apply']
  rw [HEq, hchange, ← Complex.real_smul, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]

end AmericanPut
