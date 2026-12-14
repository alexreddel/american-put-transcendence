import AmericanPut.Analysis.DirichletHeatInitial

/-!
# Initial limits for real Dirichlet heat evolution

Rescaling to a fixed Gaussian permits dominated convergence for bounded
continuous initial data.
-/

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology

theorem heatGaussian_scale_sqrt {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Real.sqrt t * heatGaussian t (Real.sqrt t * y) = heatGaussian 1 y := by
  unfold heatGaussian
  rw [mul_one, Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi)]
  have hS : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have he : -((Real.sqrt t * y) ^ 2) / (4 * t) = -(y ^ 2) / 4 := by
    rw [mul_pow, Real.sq_sqrt ht.le]
    field_simp [ht.ne']
  rw [he]
  field_simp [hS, (Real.sqrt_pos.2 (by positivity : 0 < 4 * Real.pi)).ne']

private theorem realHeat_initial_identity (f : ℝ →ᵇ ℂ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ y : ℝ, (heatGaussian t y : ℂ) * f (x - y)) =
      ∫ y : ℝ, (heatGaussian 1 y : ℂ) * f (x - Real.sqrt t * y) := by
  let F (y : ℝ) := (heatGaussian t y : ℂ) * f (x - y)
  have hS := Real.sqrt_pos.2 ht
  calc
    (∫ y : ℝ, F y) = Real.sqrt t • ∫ y : ℝ, F (Real.sqrt t * y) := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hS), smul_smul,
        mul_inv_cancel₀ hS.ne', one_smul]
    _ = _ := by
      rw [← integral_smul]
      apply integral_congr_ae
      exact Eventually.of_forall fun y ↦ by
        change (((Real.sqrt t : ℝ) : ℂ) * ((heatGaussian t (Real.sqrt t * y) : ℂ) *
          f (x - Real.sqrt t * y))) = _
        rw [← mul_assoc, ← ofReal_mul, heatGaussian_scale_sqrt ht]

set_option maxHeartbeats 600000 in
/-- The normalized Gaussian converges to the identity at each spatial point. -/
theorem tendsto_realHeat_initial (f : ℝ →ᵇ ℂ) (x : ℝ) :
    Tendsto (fun t ↦ ∫ y : ℝ, (heatGaussian t y : ℂ) * f (x - y)) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  refine Tendsto.congr'
    (f₁ := fun t : ℝ ↦ ∫ y : ℝ, (heatGaussian 1 y : ℂ) * f (x - Real.sqrt t * y)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    exact (realHeat_initial_identity f x ht).symm
  · have hI : Integrable (heatGaussian 1) := by
      have he : heatGaussian 1 = ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (2 * 1)) := by
        funext y
        simpa only [sub_zero] using
          heatGaussian_eq_gaussianPDFReal (by norm_num : (0 : ℝ) ≤ 1) 0 y
      rw [he]
      exact ProbabilityTheory.integrable_gaussianPDFReal _ _
    have h₁ : (∫ y : ℝ, (heatGaussian 1 y : ℂ) * f x) = f x := by
      rw [integral_mul_const, integral_complex_ofReal,
        show (∫ y : ℝ, heatGaussian 1 y) = 1 by
          simpa only [sub_zero] using integral_heatGaussian (by norm_num : (0 : ℝ) < 1) 0,
        ofReal_one, one_mul]
    rw [← h₁]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ heatGaussian 1 y * ‖f‖) ?_ ?_ (hI.mul_const _) ?_
    · exact Eventually.of_forall fun t ↦ by
        unfold heatGaussian
        fun_prop
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun y ↦ by
        rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (heatGaussian_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (heatGaussian_nonneg _ _)
    · exact Eventually.of_forall fun y ↦ by
        have h : ContinuousAt (fun t : ℝ ↦ (heatGaussian 1 y : ℂ) * f (x - Real.sqrt t * y)) 0 := by
          fun_prop
        simpa only [Real.sqrt_zero, zero_mul, sub_zero] using h.continuousWithinAt.tendsto

/-- Pointwise initial convergence of the Dirichlet value and its derivative. -/
theorem tendsto_dirichletHeat_initial (w : DirichletProfile) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ (dirichletHeat (t : ℂ) (dirichletValue w)).val.1 x)
        (𝓝[>] (0 : ℝ)) (𝓝 (w.val.1 x)) ∧
      Tendsto (fun t : ℝ ↦ (dirichletHeat (t : ℂ) (dirichletValue w)).val.2 x)
        (𝓝[>] (0 : ℝ)) (𝓝 (w.val.2 x)) := by
  have hz (t : ℝ) (ht : 0 < t) : (t : ℂ) ∈ timeSector (t + 1) :=
    ⟨by simpa using ht, by simp [norm_real, Real.norm_eq_abs, abs_of_pos ht]⟩
  constructor
  · refine (tendsto_realHeat_initial w.val.1 x).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    simp only [dirichletHeat_initial_value (hz t ht), complexHeatGaussian_ofReal ht]
  · refine (tendsto_realHeat_initial w.val.2 x).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    simp only [dirichletHeat_initial_derivative (hz t ht), complexHeatGaussian_ofReal ht]

end AmericanPut.Analysis
