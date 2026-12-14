import AmericanPut.Stochastic.Premium.PriceRegularity
import AmericanPut.Stochastic.Premium.WeakSlices
import MathFin.Models.BlackScholes.American.Stopping.Regularity.ContinuationSlice
import MathFin.Models.BlackScholes.American.Stopping.Regularity.ContinuousContract

/-! # Absolute continuity of the canonical price and its spatial gradient -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory Set
open MathFin.BlackScholes.AmericanPut.Boundary MathFin.BlackScholes.AmericanPut.Stopping
open scoped Topology ContDiff

set_option maxHeartbeats 400000

/-- The canonical time slice is constant while the spot lies in the exercise
region, and smooth on the continuation part. -/
theorem canonicalPrice_time_absolutelyContinuous {k a b : ℝ}
    (hk : 0 < k) (ha : 0 ≤ a) (hab : a ≤ b) (x : ℝ) :
    AbsolutelyContinuousOnInterval (canonicalPrice k 0 x) a b := by
  have hp := canonicalPrice_continuousBoundaryPutSolution hk (h := 0) le_rfl hk.le
  have hC : Continuous (canonicalPrice k 0 x) := by
    simpa only [Function.comp_def] using (canonicalPrice_continuous (h := 0) hk.le).comp
      (show Continuous (fun t : ℝ ↦ (x, t)) by fun_prop)
  refine absolutelyContinuousOnInterval_of_monotoneOn_of_initial_plateau hab hC.continuousOn
    ((canonicalPrice_monotone_time (h := 0) hk.le x).monotoneOn _) ?_
  intro t ht hvalue
  have ht' : 0 < t := ha.trans_lt ht.1
  have hcont : canonicalLogBoundary k 0 t < x := by
    by_contra! h
    rw [(hp.contact_iff ht').2 h] at hvalue
    exact (not_lt_of_ge (hp.dominates x a ha)) hvalue
  exact ((hp.price_contDiffAt ht' hcont).comp t
    (show ContDiffAt ℝ ∞ (fun s : ℝ ↦ (x, s)) t by fun_prop)).differentiableAt (by simp)

private theorem canonicalPrice_spatial_exercise_eventuallyEq {k t x : ℝ}
    (hk : 0 < k) (ht : 0 < t) (hx : x < canonicalLogBoundary k 0 t) :
    (fun y ↦ canonicalPrice k 0 y t) =ᶠ[𝓝 x] fun y ↦ 1 - Real.exp y := by
  have hp := canonicalPrice_continuousBoundaryPutSolution hk (h := 0) le_rfl hk.le
  filter_upwards [Iio_mem_nhds hx] with y hy using hp.exercise y t ht hy.le

/-- Smooth fit and convexity in the stock coordinate give an absolutely
continuous spatial gradient on any bounded log-stock interval. -/
theorem canonicalPrice_spatial_absolutelyContinuous {k t a b : ℝ}
    (hk : 0 < k) (ht : 0 < t) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun x ↦ canonicalPrice k 0 x t) a b ∧
      AbsolutelyContinuousOnInterval (deriv fun x ↦ canonicalPrice k 0 x t) a b := by
  let F := fun x ↦ canonicalPrice k 0 x t
  let G := fun x ↦ Real.exp (-x) * deriv F x
  let c := canonicalLogBoundary k 0 t
  have hp := canonicalPrice_continuousBoundaryPutSolution hk (h := 0) le_rfl hk.le
  have hF : Continuous F := by
    simpa only [F, Function.comp_def] using (canonicalPrice_continuous (h := 0) hk.le).comp
      (show Continuous (fun x : ℝ ↦ (x, t)) by fun_prop)
  have hF' : Continuous (deriv F) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    simpa only [F, Function.comp_def] using
      (canonicalPrice_gradient_continuousAt (x := x) hk (h := 0) le_rfl hk.le ht).comp
        (f := fun y : ℝ ↦ (y, t))
        (show ContinuousAt (fun y : ℝ ↦ (y, t)) x by fun_prop)
  have hFdiff : Differentiable ℝ F :=
    canonicalPrice_differentiableAt_spatial hk le_rfl hk.le ht
  have hG : Continuous G := (Real.continuous_exp.comp continuous_id.neg).mul hF'
  have hGdiff (x : ℝ) (hx : x ≠ c) : DifferentiableAt ℝ G x := by
    have hgrad : DifferentiableAt ℝ (deriv F) x := by
      rcases lt_or_gt_of_ne hx with h | h
      · have hd : DifferentiableAt ℝ (fun y : ℝ ↦ -Real.exp y) x := by fun_prop
        exact hd.congr_of_eventuallyEq
          ((canonicalPrice_spatial_exercise_eventuallyEq hk ht h).deriv.trans
            (Filter.Eventually.of_forall fun y ↦ by simp [Real.deriv_exp]))
      · have hs := (hp.price_contDiffAt ht h).comp x
          (show ContDiffAt ℝ ∞ (fun y : ℝ ↦ (y, t)) x by fun_prop)
        have hs' : ContDiffAt ℝ 1 (deriv F) x := hs.derivWithin (by simp)
        exact hs'.differentiableAt (by norm_num)
    exact ((Real.differentiable_exp.comp differentiable_neg).differentiableAt).mul hgrad
  have hGac : AbsolutelyContinuousOnInterval G a b :=
    absolutelyContinuousOnInterval_of_monotoneOn_of_differentiable_off_point hab hG.continuousOn
      ((canonicalPrice_scaled_spatial_deriv_monotone hk ht).monotoneOn _)
      (fun x _ hx ↦ hGdiff x hx)
  have hExpac : AbsolutelyContinuousOnInterval Real.exp a b := by
    apply absolutelyContinuousOnInterval_of_differentiable_off_point (c := a) hab
      Real.continuous_exp.continuousOn (fun _ _ _ ↦ Real.differentiable_exp.differentiableAt)
    simpa only [Real.deriv_exp] using Real.continuous_exp.intervalIntegrable a b
  refine ⟨absolutelyContinuousOnInterval_of_differentiable_off_point (c := c) hab
    hF.continuousOn (fun x _ _ ↦ hFdiff x) (hF'.intervalIntegrable a b), ?_⟩
  refine (hExpac.mul hGac).congr (fun x _ ↦ ?_)
  change Real.exp x * (Real.exp (-x) * deriv F x) = deriv F x
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- The positive-time pricing equation in the exercise and continuation
interiors. The exercise region contributes the constant source `k`. -/
theorem canonicalPrice_pde_off_boundary {k t x : ℝ} (hk : 0 < k) (ht : 0 < t)
    (hx : x ≠ canonicalLogBoundary k 0 t) :
    deriv (canonicalPrice k 0 x) t =
      deriv (deriv fun y ↦ canonicalPrice k 0 y t) x +
      (k - 1) * deriv (fun y ↦ canonicalPrice k 0 y t) x - k * canonicalPrice k 0 x t +
      (if x ≤ canonicalLogBoundary k 0 t then k else 0) := by
  have hp := canonicalPrice_continuousBoundaryPutSolution hk (h := 0) le_rfl hk.le
  rcases lt_or_gt_of_ne hx with h | h
  · have hcont : ContinuousAt (canonicalLogBoundary k 0) t :=
      hp.boundary_continuous.continuousAt (Ici_mem_nhds ht)
    have hT : canonicalPrice k 0 x =ᶠ[𝓝 t] fun _ ↦ 1 - Real.exp x := by
      filter_upwards [Ioi_mem_nhds ht, continuousAt_const.eventually_lt hcont h] with s hs hsx
      exact hp.exercise x s hs hsx.le
    have hX := canonicalPrice_spatial_exercise_eventuallyEq hk ht h
    rw [hT.deriv_eq, hX.deriv_eq, hX.deriv.deriv_eq, hp.exercise x t ht h.le, ite_eq_left h.le]
    simp [Real.deriv_exp]
    ring
  · simpa [dividendSpatialOperator, not_le.mpr h] using hp.equation x t ht h

end AmericanPut.Stochastic
