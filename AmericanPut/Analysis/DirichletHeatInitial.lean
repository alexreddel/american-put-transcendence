import AmericanPut.Analysis.DirichletHeatOperator
import AmericanPut.Analysis.HeatGaussian

/-!
# Evolution of bounded Dirichlet initial data

For odd initial data, reflection agrees with whole-line convolution.
Differentiating the initial profile under that integral gives a uniform
bound on the free orbit in the value-and-derivative norm.
-/

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology

/-- The positive real-time slice of the complex Gaussian. -/
theorem complexHeatGaussian_ofReal {t : ℝ} (ht : 0 < t) (x : ℝ) :
    complexHeatGaussian (t : ℂ) x = (heatGaussian t x : ℂ) := by
  unfold complexHeatGaussian heatGaussian
  have hpower : (t : ℂ) ^ (-(↑(1 : ℝ) / 2) : ℂ) = (Real.sqrt t)⁻¹ := by
    rw [show (-(↑(1 : ℝ) / 2) : ℂ) = ((-((1 : ℝ) / 2) : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow ht.le, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, ofReal_inv]
  rw [hpower, Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi)]
  push_cast
  rw [mul_inv]

private theorem integrable_mul_bounded {K : ℝ → ℂ} (hK : Integrable K) (f : ℝ →ᵇ ℂ) (x : ℝ) :
    Integrable (fun y ↦ K y * f (x - y)) := by
  refine (hK.norm.mul_const ‖f‖).mono' (hK.aestronglyMeasurable.mul
    (f.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun y ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

private theorem reflected_initial_eq_integral {K : ℝ → ℂ} (hK : Integrable K)
    (w : DirichletProfile) (x : ℝ) :
    reflectedConvolution K (dirichletValue w) x = ∫ y : ℝ, K y * w.val.1 (x - y) := by
  have hs : Integrable (fun y ↦ K (x - y) * w.val.1 y) := by
    simpa only [sub_sub_cancel] using (integrable_mul_bounded hK w.val.1 x).comp_sub_left x
  have hm : (∫ y : ℝ, K y * w.val.1 (x - y)) = ∫ y : ℝ, K (x - y) * w.val.1 y := by
    simpa only [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun y ↦ K y * w.val.1 (x - y)) volume x).symm
  rw [hm, ← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hs, compl_Ioi]
  have he : (∫ y in Iic (0 : ℝ), K (x - y) * w.val.1 y) =
      ∫ y in Ioi (0 : ℝ), -(K (x + y) * w.val.1 y) := by
    simpa only [neg_zero, sub_neg_eq_add, w.property.1, mul_neg] using
      (integral_comp_neg_Ioi 0 (fun y ↦ K (x - y) * w.val.1 y)).symm
  have hJ : Integrable (fun y ↦ K (x + y) * w.val.1 y) := by
    refine ((hK.comp_add_left x).norm.mul_const ‖w.val.1‖).mono'
      ((hK.comp_add_left x).aestronglyMeasurable.mul w.val.1.continuous.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (w.val.1.norm_coe_le_norm _) (norm_nonneg _)
  have hn : Integrable (fun y ↦ -(K (x + y) * w.val.1 y)) := hJ.neg
  rw [he, ← integral_add hs.integrableOn hn.integrableOn]
  unfold reflectedConvolution
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy0 : 0 ≤ y := (show 0 < y from hy).le
  change (K (x - y) - K (x + y)) * w.val.1 (max y 0) =
    K (x - y) * w.val.1 y + -(K (x + y) * w.val.1 y)
  rw [max_eq_left hy0]
  ring

private theorem hasDerivAt_initial_integral {K : ℝ → ℂ} (hK : Integrable K)
    (w : DirichletProfile) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ y : ℝ, K y * w.val.1 (x - y))
      (∫ y : ℝ, K y * w.val.2 (x - y)) x := by
  let F (x y : ℝ) := K y * w.val.1 (x - y)
  let F' (x y : ℝ) := K y * w.val.2 (x - y)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := univ) (bound := fun y ↦ ‖K y‖ * ‖w.val.2‖) univ_mem
    ?_ (integrable_mul_bounded hK w.val.1 x) ?_ ?_ (hK.norm.mul_const _) ?_).2
  · exact Eventually.of_forall fun t ↦ (integrable_mul_bounded hK w.val.1 t).aestronglyMeasurable
  · exact (integrable_mul_bounded hK w.val.2 x).aestronglyMeasurable
  · exact Eventually.of_forall fun y t _ ↦ by
      change ‖K y * w.val.2 (t - y)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (w.val.2.norm_coe_le_norm _) (norm_nonneg _)
  · exact Eventually.of_forall fun y t _ ↦ by
      have hsub : HasDerivAt (fun s : ℝ ↦ s - y) 1 t := (hasDerivAt_id t).sub_const y
      have hd := (w.property.2 (t - y)).scomp t hsub
      have hh := hd.const_smul (K y)
      change HasDerivAt (fun x ↦ K y * w.val.1 (x - y))
        (K y * ((1 : ℝ) • w.val.2 (t - y))) t at hh
      simpa only [F, F', one_smul] using hh

/-- Evolution of an odd initial profile is full-line Gaussian convolution. -/
theorem dirichletHeat_initial_value {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ)
    (w : DirichletProfile) (x : ℝ) :
    (dirichletHeat z (dirichletValue w)).val.1 x =
      ∫ y : ℝ, complexHeatGaussian z y * w.val.1 (x - y) :=
  (dirichletHeat_value hz _ _).trans (reflected_initial_eq_integral (integrable_complexHeatGaussian hz) w x)

/-- The derivative of the free orbit is the Gaussian evolution of the
reflected initial derivative. -/
theorem dirichletHeat_initial_derivative {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ)
    (w : DirichletProfile) (x : ℝ) :
    (dirichletHeat z (dirichletValue w)).val.2 x =
      ∫ y : ℝ, complexHeatGaussian z y * w.val.2 (x - y) :=
  ((dirichletHeat z (dirichletValue w)).property.2 x).unique
    (funext (dirichletHeat_initial_value hz w) ▸
      hasDerivAt_initial_integral (integrable_complexHeatGaussian hz) w x)

theorem norm_dirichletHeat_initial_le {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ)
    (w : DirichletProfile) :
    ‖dirichletHeat z (dirichletValue w)‖ ≤
      ((Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt (8 * Real.pi)) * ‖w‖ := by
  let K := complexHeatGaussian z
  have hK := integrable_complexHeatGaussian hz
  let g := dirichletHeat z (dirichletValue w)
  have hf (x : ℝ) : g.val.1 x = ∫ y : ℝ, K y * w.val.1 (x - y) :=
    dirichletHeat_initial_value hz w x
  have hd (x : ℝ) : g.val.2 x = ∫ y : ℝ, K y * w.val.2 (x - y) :=
    dirichletHeat_initial_derivative hz w x
  let C := (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt (8 * Real.pi)
  have hC : 0 ≤ C := by unfold C; positivity
  have hb (f : ℝ →ᵇ ℂ) (x : ℝ) (hf : ‖f‖ ≤ ‖w‖) :
      ‖∫ y : ℝ, K y * f (x - y)‖ ≤ C * ‖w‖ := by
    refine (norm_integral_le_of_norm_le (hK.norm.mul_const ‖w‖) ?_).trans ?_
    · exact Eventually.of_forall fun y ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((f.norm_coe_le_norm _).trans hf) (norm_nonneg _)
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (integral_norm_complexHeatGaussian_le hz) (norm_nonneg _)
  change max ‖g.val.1‖ ‖g.val.2‖ ≤ C * ‖w‖
  have hbound (a : ℝ →ᵇ ℂ) :=
    BoundedContinuousFunction.norm_le (f := a) (mul_nonneg hC (norm_nonneg w))
  exact max_le ((hbound g.val.1).2 fun x ↦ (hf x) ▸ hb w.val.1 x (norm_fst_le _))
    ((hbound g.val.2).2 fun x ↦ (hd x) ▸ hb w.val.2 x (norm_snd_le _))

end AmericanPut.Analysis
