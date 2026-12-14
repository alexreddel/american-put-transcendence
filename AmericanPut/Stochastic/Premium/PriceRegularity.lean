import MathFin.Models.BlackScholes.American.Stopping.Regularity.SpatialRegularity
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Bounds on the log-spot derivative of the stopping price -/

namespace AmericanPut.Stochastic

open MeasureTheory ProbabilityTheory Set
open MathFin.BlackScholes.AmericanPut.Boundary
open MathFin.BlackScholes.AmericanPut.Stopping
open scoped NNReal

/-- Dividing the log-spot derivative by spot recovers the stock derivative. -/
theorem canonicalPrice_scaled_spatial_deriv_eq {k t : ℝ} (hk : 0 < k) (ht : 0 < t)
    (x : ℝ) :
    Real.exp (-x) * deriv (fun y ↦ canonicalPrice k 0 y t) x =
      deriv (fun S ↦ canonicalStockPrice k 0 S t) (Real.exp x) := by
  rw [canonicalPrice_spatial_deriv_eq_stock hk le_rfl hk.le ht, ← mul_assoc,
    mul_comm (Real.exp (-x)), mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private theorem canonicalStockPrice_deriv_monotoneOn {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    MonotoneOn (deriv (fun S ↦ canonicalStockPrice k 0 S t)) (Ioi 0) :=
  ((canonicalStockPrice_convexOn hk.le t).subset Ioi_subset_Ici_self (convex_Ioi 0)).monotoneOn_deriv
    (fun _ hS ↦ canonicalStockPrice_differentiableAt_spatial hk le_rfl hk.le ht hS)

/-- In log coordinates, the stock derivative is increasing in log spot. -/
theorem canonicalPrice_scaled_spatial_deriv_monotone {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    Monotone (fun x ↦ Real.exp (-x) * deriv (fun y ↦ canonicalPrice k 0 y t) x) := by
  intro x y hxy
  simp only [canonicalPrice_scaled_spatial_deriv_eq hk ht]
  exact canonicalStockPrice_deriv_monotoneOn hk ht (Real.exp_pos x) (Real.exp_pos y)
    (Real.exp_le_exp.mpr hxy)

/-- The stock derivative lies between the immediate exercise slope and zero.
In log coordinates, its negative is bounded above by the normalized spot. -/
theorem canonicalPrice_neg_spatial_deriv_bounds {k t : ℝ} (hk : 0 < k) (ht : 0 < t)
    (x : ℝ) :
    0 ≤ -deriv (fun y ↦ canonicalPrice k 0 y t) x ∧
      -deriv (fun y ↦ canonicalPrice k 0 y t) x ≤ Real.exp x := by
  have hanti : AntitoneOn (fun S ↦ canonicalStockPrice k 0 S t) (Ici 0) := by
    unfold canonicalStockPrice brownianUsualAmericanPut
    let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
    exact value_antitone_spot brownian_completed_measurable zero_le_one hk.le
  have hnonpos : deriv (fun S ↦ canonicalStockPrice k 0 S t) (Real.exp x) ≤ 0 := by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (Real.exp_pos x))]
    exact hanti.derivWithin_nonpos
  constructor
  · rw [neg_nonneg, canonicalPrice_spatial_deriv_eq_stock hk le_rfl hk.le ht]
    exact mul_nonpos_of_nonpos_of_nonneg hnonpos (Real.exp_pos x).le
  · rcases le_or_gt x (canonicalLogBoundary k 0 t) with hx | hx
    · rw [(canonicalPrice_hasDerivAt_exercise hk le_rfl hk.le ht hx).deriv, neg_neg]
    · have horder := canonicalPrice_scaled_spatial_deriv_monotone hk ht hx.le
      dsimp only at horder
      rw [(canonicalPrice_hasDerivAt_boundary hk le_rfl hk.le ht).deriv, mul_neg,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero] at horder
      rw [Real.exp_neg, inv_mul_eq_div] at horder
      linarith [(le_div_iff₀ (Real.exp_pos x)).mp horder]

end AmericanPut.Stochastic
