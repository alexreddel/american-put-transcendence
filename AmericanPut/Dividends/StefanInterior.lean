import AmericanPut.Analysis.StefanProfileDerivativeContinuity
import AmericanPut.Dividends.StefanVelocity

/-!
# Interior differentiation of the dividend velocity
-/

namespace AmericanPut.Dividends

open Filter MeasureTheory Set
open scoped Interval

private theorem abs_density_integrableOn (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r ↦ |dividendStefanDensity p b r|) (Ioo 0 t) := by
  have h := (intervalIntegrable_dividendStefanDensity p hb 0 t).norm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le] at h
  exact (h.mono_set Ioo_subset_Ioc_self).congr (Eventually.of_forall fun r ↦ Real.norm_eq_abs _)

/-- The source contribution to the interior spatial derivative. -/
noncomputable def dividendStefanSourceDx (p : Parameters) (b : ℝ → ℝ) (t y : ℝ) : ℝ :=
  let a := normalizedBoundaryGap p b
  ∫ r in Ioo 0 t, deriv (stefanGaussian 1 (t - r)) (y + a t - a r) * dividendStefanDensity p b r

set_option maxHeartbeats 750000 in
/-- The velocity has a spatial derivative in the continuation region,
given by the derivatives of the free and weighted-source terms. -/
theorem hasDerivAt_dividendStefanProfile_interior (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    HasDerivAt (dividendStefanProfile p b t)
      (dividendStefanFreeDx p b t (normalizedBoundaryGap p b t + y) + dividendStefanSourceDx p b t y) y := by
  let a := normalizedBoundaryGap p b
  let f := dividendStefanDensity p b
  have hfree : HasDerivAt (fun x ↦ dividendStefanFree p b t (a t + x))
      (dividendStefanFreeDx p b t (a t + y)) y := by
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_dividendStefanFree p b ht (a t + y)).comp y ((hasDerivAt_id y).const_add (a t))
  have hsource := (stefanSource_spatial_integral (continuous_normalizedGap p hb)
    (measurable_dividendStefanDensity p hb) (k := 1) zero_le_one ht hy
    (abs_density_integrableOn p hb ht)).1
  have hrep x :
      dividendStefanProfile p b t x = dividendStefanFree p b t (a t + x) +
        ∫ r in Ioo (0 : ℝ) t, stefanGaussian 1 (t - r) (x + a t - a r) * f r := by
    rw [dividendStefanProfile_eq_calendar, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.le]
    apply congrArg (dividendStefanFree p b t (a t + x) + ·)
    apply intervalIntegral.integral_congr
    intro r _
    simp only [stefanGaussian, sub_self, zero_mul, add_zero, neg_one_mul]
    rw [add_comm (a t) x]
  exact (hfree.add hsource).congr_of_eventuallyEq (Eventually.of_forall hrep)

set_option maxHeartbeats 1500000 in
/-- The spatial derivative is jointly continuous at positive time and positive
distance from the exercise wall. -/
theorem continuousAt_deriv_dividendStefanProfile_interior (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    ContinuousAt (fun q : ℝ × ℝ ↦ deriv (dividendStefanProfile p b q.1) q.2) (t, y) := by
  let a := normalizedBoundaryGap p b
  let M := fun q : ℝ × ℝ ↦ (q.1, a q.1 + q.2)
  have ha : Continuous a := continuous_normalizedGap p hb
  have hM : Continuous M := by unfold M; fun_prop
  have hfree : ContinuousAt (fun q : ℝ × ℝ ↦ dividendStefanFreeDx p b q.1 (a q.1 + q.2)) (t, y) := by
    change ContinuousAt ((fun q : ℝ × ℝ ↦ dividendStefanFreeDx p b q.1 q.2) ∘ M) (t, y)
    exact (continuousAt_dividendStefanFreeDx p b ht (a t + y)).comp_of_eq hM.continuousAt rfl
  have hsource : ContinuousAt (fun q : ℝ × ℝ ↦ dividendStefanSourceDx p b q.1 q.2) (t, y) :=
    continuousAt_stefanSource_spatialDeriv ha (measurable_dividendStefanDensity p hb)
      (fun v hv ↦ abs_density_integrableOn p hb hv) zero_le_one ht hy
  apply (hfree.add hsource).congr
  filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt ht,
    continuousAt_const.eventually_lt continuous_snd.continuousAt hy] with q hqt hqy
  exact (hasDerivAt_dividendStefanProfile_interior p hb hqt hqy).deriv.symm

end AmericanPut.Dividends
