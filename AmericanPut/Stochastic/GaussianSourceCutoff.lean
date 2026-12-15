import AmericanPut.Analysis.SpatialCutoff
import AmericanPut.Stochastic.GaussianSource

/-! # Removing the spatial cutoff from the adjoint source integral -/

namespace AmericanPut.Stochastic

open Analysis Filter MeasureTheory Set
open scoped Interval Topology

/-- The cutoff adjoint pairing against the exercise-region source. -/
noncomputable def cutoffSource (boundary : ℝ → ℝ) (k x T R t : ℝ) : ℝ :=
  ∫ y : ℝ, spatialCutoff R y *
    (if y ≤ boundary t then k * adjointPutKernel k x T y t else 0)

theorem cutoffSource_measurable {boundary : ℝ → ℝ} (hboundary : Measurable boundary)
    (k x T R : ℝ) :
    Measurable (cutoffSource boundary k x T R) := by
  have hs : MeasurableSet {z : ℝ × ℝ | z.2 ≤ boundary z.1} :=
    measurableSet_le measurable_snd (hboundary.comp measurable_fst)
  have hH : Measurable (fun z : ℝ × ℝ ↦ adjointPutKernel k x T z.2 z.1) := by
    unfold adjointPutKernel heatGaussian
    fun_prop
  have hg : Measurable (fun z : ℝ × ℝ ↦ spatialCutoff R z.2 *
      (if z.2 ≤ boundary z.1 then k * adjointPutKernel k x T z.2 z.1 else 0)) :=
    ((spatialCutoff_contDiff R).continuous.measurable.comp measurable_snd).mul
      ((measurable_const.mul hH).ite hs measurable_const)
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

theorem cutoffSource_integrable_space (boundary : ℝ → ℝ) (k x T R : ℝ) {t : ℝ} (ht : t < T) :
    Integrable (fun y ↦ spatialCutoff R y *
      (if y ≤ boundary t then k * adjointPutKernel k x T y t else 0)) := by
  let s := Iic (boundary t)
  let q := s.indicator (fun y : ℝ ↦ k * adjointPutKernel k x T y t)
  have hq : Integrable q :=
    ((adjointPutKernel_integrable k x T ht).const_mul k).indicator measurableSet_Iic
  change Integrable (fun y ↦ spatialCutoff R y * q y)
  refine hq.mono ((spatialCutoff_contDiff R).continuous.aestronglyMeasurable.mul
    hq.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (spatialCutoff_nonneg R y)]
  exact mul_le_of_le_one_left (norm_nonneg (q y)) (spatialCutoff_le_one R y)

theorem cutoffSource_norm_le (boundary : ℝ → ℝ) {k : ℝ} (hk : 0 ≤ k) (x T R : ℝ) {t : ℝ} (ht : t < T) :
    ‖cutoffSource boundary k x T R t‖ ≤ k := by
  have hnonneg (y : ℝ) : 0 ≤ spatialCutoff R y *
      (if y ≤ boundary t then k * adjointPutKernel k x T y t else 0) := by
    apply mul_nonneg (spatialCutoff_nonneg _ _)
    split_ifs
    · exact mul_nonneg hk (adjointPutKernel_nonneg ..)
    · exact le_rfl
  rw [cutoffSource, Real.norm_of_nonneg (integral_nonneg hnonneg)]
  calc
    _ ≤ ∫ y : ℝ, k * adjointPutKernel k x T y t := by
      refine integral_mono_of_nonneg (Eventually.of_forall hnonneg)
        ((adjointPutKernel_integrable k x T ht).const_mul k) (Eventually.of_forall fun y ↦ ?_)
      change spatialCutoff R y * (if y ≤ boundary t then
        k * adjointPutKernel k x T y t else 0) ≤ k * adjointPutKernel k x T y t
      split_ifs
      · exact mul_le_of_le_one_left (mul_nonneg hk (adjointPutKernel_nonneg ..))
          (spatialCutoff_le_one _ _)
      · rw [mul_zero]
        exact mul_nonneg hk (adjointPutKernel_nonneg ..)
    _ ≤ k := by
      rw [integral_const_mul, adjointPutKernel_mass k x T ht]
      exact mul_le_of_le_one_right hk (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (sub_nonneg.mpr ht.le)))

theorem tendsto_cutoffSource {boundary : ℝ → ℝ} {k x T a b : ℝ}
    (hboundary : Measurable boundary) (hk : 0 < k) (hab : a ≤ b) (hb : b < T) :
    Tendsto (fun R : ℝ ↦ ∫ t in a..b, cutoffSource boundary k x T R t) atTop
      (𝓝 (∫ t in a..b, k * (∫ y in Iic (boundary t),
        adjointPutKernel k x T y t))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ k) ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun R ↦ (cutoffSource_measurable hboundary k x T R).aestronglyMeasurable
  · apply Eventually.of_forall
    intro R
    filter_upwards [] with t ht
    rw [uIoc_of_le hab] at ht
    exact cutoffSource_norm_le boundary hk.le x T R (ht.2.trans_lt hb)
  · filter_upwards [] with t ht
    rw [uIoc_of_le hab] at ht
    let s := Iic (boundary t)
    let q := s.indicator (fun y : ℝ ↦ k * adjointPutKernel k x T y t)
    have hq : Integrable q :=
      ((adjointPutKernel_integrable k x T (ht.2.trans_lt hb)).const_mul k).indicator measurableSet_Iic
    have hc (R : ℝ) : cutoffSource boundary k x T R t = ∫ y : ℝ, spatialCutoff R y * q y := by
      simp only [cutoffSource, q, s, Set.indicator, mem_Iic]
    simp_rw [hc]
    rw [← integral_const_mul, ← integral_indicator measurableSet_Iic]
    exact tendsto_spatialCutoff_integral hq

end AmericanPut.Stochastic
