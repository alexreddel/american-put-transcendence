import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Spatial cutoffs for whole-line heat balances -/

namespace AmericanPut.Analysis

open Filter MeasureTheory Set
open scoped Topology ContDiff

private noncomputable def spatialBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 3 / 2, by norm_num, by norm_num⟩

/-- For positive `R`, this smooth cutoff is one on `[-R,R]` and supported inside `[-2R,2R]`. -/
noncomputable def spatialCutoff (R x : ℝ) : ℝ := spatialBump (R⁻¹ * x)

theorem spatialCutoff_contDiff (R : ℝ) : ContDiff ℝ ∞ (spatialCutoff R) :=
  spatialBump.contDiff.comp (contDiff_const.mul contDiff_id)

theorem spatialCutoff_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (spatialCutoff R) := by
  change HasCompactSupport (fun x : ℝ ↦ spatialBump (R⁻¹ • x))
  exact spatialBump.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')

theorem spatialCutoff_nonneg (R x : ℝ) : 0 ≤ spatialCutoff R x := spatialBump.nonneg

theorem spatialCutoff_le_one (R x : ℝ) : spatialCutoff R x ≤ 1 := spatialBump.le_one

theorem spatialCutoff_eq_one {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) :
    spatialCutoff R x = 1 := by
  apply spatialBump.one_of_mem_closedBall
  change dist (R⁻¹ * x) 0 ≤ 1
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hR)]
  exact (inv_mul_le_one₀ hR).2 hx

private theorem spatialCutoff_eq_zero_of_scaled {R x : ℝ} (hR : 0 < R)
    (hx : 3 / 2 * R ≤ |x|) : spatialCutoff R x = 0 := by
  apply spatialBump.zero_of_le_dist
  change 3 / 2 ≤ dist (R⁻¹ * x) 0
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hR)]
  calc
    3 / 2 = R⁻¹ * (3 / 2 * R) := by rw [mul_left_comm, inv_mul_cancel₀ hR.ne', mul_one]
    _ ≤ R⁻¹ * |x| := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hR.le)

theorem spatialCutoff_eq_zero {R x : ℝ} (hR : 0 < R) (hx : 2 * R ≤ |x|) :
    spatialCutoff R x = 0 :=
  spatialCutoff_eq_zero_of_scaled hR ((mul_le_mul_of_nonneg_right (by norm_num) hR.le).trans hx)

private theorem spatialCutoff_eventuallyEq_zero {R x : ℝ} (hR : 0 < R) (hx : 2 * R ≤ |x|) :
    spatialCutoff R =ᶠ[𝓝 x] 0 := by
  have hlt : 3 / 2 * R < |x| := (mul_lt_mul_of_pos_right (by norm_num) hR).trans_le hx
  filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hlt)] with y hy
  exact spatialCutoff_eq_zero_of_scaled hR (le_of_lt hy)

theorem deriv_spatialCutoff_eq_zero {R x : ℝ} (hR : 0 < R) (hx : 2 * R ≤ |x|) :
    deriv (spatialCutoff R) x = 0 := by
  simpa using (spatialCutoff_eventuallyEq_zero hR hx).deriv_eq

theorem deriv2_spatialCutoff_eq_zero {R x : ℝ} (hR : 0 < R) (hx : 2 * R ≤ |x|) :
    deriv (deriv (spatialCutoff R)) x = 0 := by
  simpa using (spatialCutoff_eventuallyEq_zero hR hx).deriv.deriv_eq

private theorem deriv_spatialCutoff (R : ℝ) :
    deriv (spatialCutoff R) = fun x ↦ R⁻¹ * deriv spatialBump (R⁻¹ * x) := by
  funext x
  exact deriv_comp_mul_left R⁻¹ spatialBump x

/-- One constant controls both derivative bounds for all cutoffs of radius at least one. -/
theorem exists_spatialCutoff_deriv_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R ≥ 1, ∀ x : ℝ,
      ‖deriv (spatialCutoff R) x‖ ≤ C * R⁻¹ ∧
      ‖deriv (deriv (spatialCutoff R)) x‖ ≤ C * R⁻¹ := by
  have hc : ContDiff ℝ ∞ (deriv spatialBump) :=
    (contDiff_infty_iff_deriv.mp spatialBump.contDiff).2
  obtain ⟨C₁, hC₁⟩ := spatialBump.hasCompactSupport.deriv.exists_bound_of_continuous hc.continuous
  obtain ⟨C₂, hC₂⟩ := spatialBump.hasCompactSupport.deriv.deriv.exists_bound_of_continuous
    (hc.continuous_deriv (by simp))
  let C := max C₁ C₂
  refine ⟨C, (norm_nonneg _).trans ((hC₂ 0).trans (le_max_right _ _)), ?_⟩
  intro R hR x
  have hRi : 0 ≤ R⁻¹ := inv_nonneg.mpr (zero_le_one.trans hR)
  have hRi₁ : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  constructor
  · rw [deriv_spatialCutoff, norm_mul, Real.norm_of_nonneg hRi, mul_comm C]
    exact mul_le_mul_of_nonneg_left ((hC₁ _).trans (le_max_left _ _)) hRi
  · rw [deriv_spatialCutoff, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul,
      norm_mul, norm_mul, Real.norm_of_nonneg hRi, mul_comm C]
    apply mul_le_mul_of_nonneg_left _ hRi
    exact (mul_le_mul_of_nonneg_right hRi₁ (norm_nonneg _)).trans
      (by
        rw [one_mul]
        exact (hC₂ (R⁻¹ * x)).trans (le_max_right C₁ C₂))

theorem tendsto_spatialCutoff_integral {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun R : ℝ ↦ ∫ x : ℝ, spatialCutoff R x * f x) atTop (𝓝 (∫ x : ℝ, f x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
  · exact Eventually.of_forall fun R ↦
      (spatialCutoff_contDiff R).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · exact Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (spatialCutoff_nonneg R x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (spatialCutoff_le_one R x)
  · exact hf.norm
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max 1 |x|)] with R hR
    rw [spatialCutoff_eq_one (zero_lt_one.trans_le ((le_max_left _ _).trans hR))
      ((le_max_right _ _).trans hR), one_mul]

/-- The backward adjoint applied to the product of a spatial cutoff and an adjoint
solution leaves only terms with spatial derivatives of the cutoff. -/
theorem pricingAdjoint_mul_spatialCutoff {H : ℝ → ℝ → ℝ} (k R y t : ℝ)
    (hy : ContDiff ℝ 2 (fun v ↦ H v t))
    (hH : deriv (H y) t + deriv (deriv (fun v ↦ H v t)) y -
      (k - 1) * deriv (fun v ↦ H v t) y - k * H y t = 0) :
    deriv (fun u ↦ spatialCutoff R y * H y u) t +
      deriv (deriv (fun v ↦ spatialCutoff R v * H v t)) y -
      (k - 1) * deriv (fun v ↦ spatialCutoff R v * H v t) y -
      k * (spatialCutoff R y * H y t) =
    (deriv (deriv (spatialCutoff R)) y - (k - 1) * deriv (spatialCutoff R) y) * H y t +
      2 * deriv (spatialCutoff R) y * deriv (fun v ↦ H v t) y := by
  have hχ := spatialCutoff_contDiff R
  have hc := hχ.differentiable (by simp)
  have hd := hy.differentiable (by norm_num)
  have hdc := (contDiff_infty_iff_deriv.mp hχ).2.differentiable (by simp)
  have hdd := hy.differentiable_deriv_two
  have hfirst : deriv (fun v ↦ spatialCutoff R v * H v t) =
      fun v ↦ deriv (spatialCutoff R) v * H v t + spatialCutoff R v * deriv (fun w ↦ H w t) v := by
    funext v
    exact deriv_fun_mul (hc v) (hd v)
  have h₁ : DifferentiableAt ℝ (fun v ↦ deriv (spatialCutoff R) v * H v t) y :=
    (hdc y).mul (hd y)
  have h₂ : DifferentiableAt ℝ (fun v ↦ spatialCutoff R v * deriv (fun w ↦ H w t) v) y :=
    (hc y).mul (hdd y)
  rw [deriv_const_mul_field, hfirst, deriv_fun_add h₁ h₂,
    deriv_fun_mul (hdc y) (hd y), deriv_fun_mul (hc y) (hdd y)]
  linear_combination spatialCutoff R y * hH

end AmericanPut.Analysis
