import AmericanPut.Stochastic.GaussianAdjoint
import AmericanPut.Stochastic.GaussianPricing

/-! # The exercise-region source of the adjoint pricing equation -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Interval

/-- At interior times the source pairing is a discounted Gaussian probability. -/
theorem adjointExerciseSource_eq_cdf (k x T c : ℝ) {t : ℝ} (ht : t < T) :
    (∫ y in Iic c, adjointPutKernel k x T y t) =
      Real.exp (-k * (T - t)) *
        normalCDF ((c - (x + (k - 1) * (T - t))) / Real.sqrt (2 * (T - t))) := by
  simp only [adjointPutKernel, integral_const_mul,
    integral_heatGaussian_Iic (sub_pos.mpr ht)]

/-- On a finite maturity interval the source pairing for a measurable boundary is integrable. -/
theorem adjointExerciseSource_intervalIntegrable {boundary : ℝ → ℝ} {k x T : ℝ}
    (hboundary : Measurable boundary) (hk : 0 < k) (hT : 0 < T) : IntervalIntegrable
      (fun t ↦ k * (∫ y in Iic (boundary t), adjointPutKernel k x T y t))
      volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
  let F (t : ℝ) := k * (Real.exp (-k * (T - t)) * normalCDF
    ((boundary t - (x + (k - 1) * (T - t))) / Real.sqrt (2 * (T - t))))
  have hcoordinate : Measurable (fun t : ℝ ↦
      (boundary t - (x + (k - 1) * (T - t))) / Real.sqrt (2 * (T - t))) := by fun_prop
  have hnormal : Measurable normalCDF := (monotone_cdf _).measurable
  have hdiscount : Measurable (fun t : ℝ ↦ Real.exp (-k * (T - t))) := by fun_prop
  have hmeasurable : Measurable F :=
    measurable_const.mul (hdiscount.mul (hnormal.comp hcoordinate))
  refine IntegrableOn.congr_fun (f := F) ?_ ?_ measurableSet_Ioo
  · refine IntegrableOn.of_bound (μ := volume) (by simp [Real.volume_Ioo])
      hmeasurable.aestronglyMeasurable k ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hexp : 0 ≤ Real.exp (-k * (T - t)) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-k * (T - t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le)
        (sub_nonneg.mpr ht.2.le))
    let z := (boundary t - (x + (k - 1) * (T - t))) /
      Real.sqrt (2 * (T - t))
    have hz : 0 ≤ normalCDF z := cdf_nonneg _ _
    have hz_le : normalCDF z ≤ 1 := cdf_le_one _ _
    change ‖k * (Real.exp (-k * (T - t)) * normalCDF z)‖ ≤ k
    rw [Real.norm_of_nonneg (mul_nonneg hk.le (mul_nonneg hexp hz))]
    exact mul_le_of_le_one_right hk.le
      ((mul_le_of_le_one_right hexp hz_le).trans hexp_le)
  · intro t ht
    simp only [F, adjointExerciseSource_eq_cdf k x T _ ht.2]

/-- Reversing elapsed and remaining time gives the exercise-premium integral. -/
theorem integral_adjointExerciseSource_eq (k x T : ℝ) (boundary : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..T, k * (∫ y in Iic (boundary t), adjointPutKernel k x T y t)) =
      k * (∫ s in (0 : ℝ)..T, Real.exp (-k * s) *
        (∫ y in Iic (boundary (T - s)), heatGaussian s (y - (x + (k - 1) * s)))) := by
  let g (s : ℝ) := Real.exp (-k * s) *
    (∫ y in Iic (boundary (T - s)), heatGaussian s (y - (x + (k - 1) * s)))
  rw [intervalIntegral.integral_const_mul]
  apply congrArg (fun z : ℝ ↦ k * z)
  have heq (t : ℝ) : (∫ y in Iic (boundary t), adjointPutKernel k x T y t) = g (T - t) := by
    simp only [adjointPutKernel, integral_const_mul, g, sub_sub_cancel]
  calc
    _ = ∫ t in (0 : ℝ)..T, g (T - t) := intervalIntegral.integral_congr fun t _ ↦ heq t
    _ = _ := by
      simpa only [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left g
        (a := (0 : ℝ)) (b := T) T

end AmericanPut.Stochastic
