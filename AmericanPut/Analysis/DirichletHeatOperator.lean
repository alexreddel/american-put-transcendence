import AmericanPut.Analysis.HeatKernelDomination
import AmericanPut.Analysis.ReflectedConvolution
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The complex-time Dirichlet heat operator

Reflection at the spatial origin gives a bounded operator from half-line
forcing to the Banach space of odd continuously differentiable profiles.
-/

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction Topology

private theorem exists_spatial_neighborhood_majorant {z : ℂ} {δ : ℝ} (hz : z ∈ timeSector δ)
    (x₀ : ℝ) : ∃ g : ℝ → ℝ, Integrable g ∧ (∀ y, g (-y) = g y) ∧
      ∀ x ∈ ball x₀ 1, ∀ y : ℝ,
        ‖complexHeatGaussian z (x - y)‖ ≤ g y ∧
          ‖complexHeatGaussianDx z (x - y)‖ ≤ g y := by
  have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr (timeSector_ne_zero hz)
  have hδ : 0 < δ := hz_norm.trans hz.2
  obtain ⟨g, hg, _, hge, hgK⟩ := exists_shifted_heatKernel_majorant hδ hz_norm
    (A := |x₀| + 1) (by positivity)
  refine ⟨g, hg, hge, fun x hx y ↦ hgK z hz le_rfl x ?_ y⟩
  have hh : |x - x₀| < 1 := by simpa [Real.dist_eq] using mem_ball.mp hx
  have htriangle : |x| ≤ |x - x₀| + |x₀| := by simpa using abs_add_le (x - x₀) x₀
  linarith

private theorem norm_reflectedIntegrand_le {K : ℝ → ℂ} {g : ℝ → ℝ} {x : ℝ}
    (hK : ∀ y, ‖K (x - y)‖ ≤ g y) (hg : ∀ y, g (-y) = g y)
    (f : HalfLineForcing) (y : ℝ) :
    ‖(K (x - y) - K (x + y)) * halfLineExtension f y‖ ≤ 2 * ‖f‖ * g y := by
  have hleft := hK y
  have hright : ‖K (x + y)‖ ≤ g y := by simpa only [sub_neg_eq_add, hg] using hK (-y)
  have hg0 := (norm_nonneg _).trans hleft
  rw [norm_mul]
  exact (mul_le_mul ((norm_sub_le _ _).trans (add_le_add hleft hright))
    (norm_halfLineExtension_le f y) (norm_nonneg _) (add_nonneg hg0 hg0)).trans_eq (by ring)

private theorem continuous_reflectedConvolution_of_local_bound {K : ℝ → ℂ} (hK : Continuous K)
    (hlocal : ∀ x₀ : ℝ, ∃ g : ℝ → ℝ, Integrable g ∧ (∀ y, g (-y) = g y) ∧
      ∀ x ∈ ball x₀ 1, ∀ y, ‖K (x - y)‖ ≤ g y)
    (f : HalfLineForcing) : Continuous (reflectedConvolution K f) := by
  apply continuous_iff_continuousAt.mpr
  intro x₀
  obtain ⟨g, hg, hge, hb⟩ := hlocal x₀
  unfold reflectedConvolution
  refine continuousAt_of_dominated (bound := fun y ↦ (2 * ‖f‖) * g y)
    ?_ ?_ (hg.const_mul _).integrableOn ?_
  · exact Eventually.of_forall fun x ↦
      (((hK.comp (continuous_const.sub continuous_id)).sub
        (hK.comp (continuous_const.add continuous_id))).mul
        (continuous_halfLineExtension f)).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1)] with x hx
    exact Eventually.of_forall (norm_reflectedIntegrand_le (hb x hx) hge f)
  · exact Eventually.of_forall fun y ↦
      (((hK.comp (continuous_id.sub continuous_const)).sub
        (hK.comp (continuous_id.add continuous_const))).mul continuous_const).continuousAt

private theorem continuous_complexHeatGaussianDx (z : ℂ) : Continuous (complexHeatGaussianDx z) := by
  unfold complexHeatGaussianDx complexHeatGaussian
  fun_prop

private theorem continuous_reflected_heatDx {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ)
    (f : HalfLineForcing) : Continuous (reflectedConvolution (complexHeatGaussianDx z) f) := by
  apply continuous_reflectedConvolution_of_local_bound (continuous_complexHeatGaussianDx z) _ f
  intro x₀
  obtain ⟨g, hg, he, hb⟩ := exists_spatial_neighborhood_majorant hz x₀
  exact ⟨g, hg, he, fun x hx y ↦ (hb x hx y).2⟩

private theorem hasDerivAt_reflected_heat {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ)
    (f : HalfLineForcing) (x₀ : ℝ) :
    HasDerivAt (reflectedConvolution (complexHeatGaussian z) f)
      (reflectedConvolution (complexHeatGaussianDx z) f x₀) x₀ := by
  obtain ⟨g, hg, he, hb⟩ := exists_spatial_neighborhood_majorant hz x₀
  let F (x y : ℝ) := (complexHeatGaussian z (x - y) - complexHeatGaussian z (x + y)) *
    halfLineExtension f y
  let F' (x y : ℝ) := (complexHeatGaussianDx z (x - y) - complexHeatGaussianDx z (x + y)) *
    halfLineExtension f y
  have hcont : Continuous (complexHeatGaussian z) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_complexHeatGaussian z x).continuousAt
  have hcont' := continuous_complexHeatGaussianDx z
  have hd (x y : ℝ) : HasDerivAt (fun t ↦ F t y) (F' x y) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - y) 1 x := (hasDerivAt_id x).sub_const y
    have hadd : HasDerivAt (fun t : ℝ ↦ t + y) 1 x := (hasDerivAt_id x).add_const y
    have h₁ := (hasDerivAt_complexHeatGaussian z (x - y)).scomp x hsub
    have h₂ := (hasDerivAt_complexHeatGaussian z (x + y)).scomp x hadd
    have hsub' : HasDerivAt (fun t ↦ complexHeatGaussian z (t - y) - complexHeatGaussian z (t + y))
        (complexHeatGaussianDx z (x - y) - complexHeatGaussianDx z (x + y)) x := by
      have hh := h₁.sub h₂
      change HasDerivAt (fun t ↦ complexHeatGaussian z (t - y) - complexHeatGaussian z (t + y))
        ((1 : ℝ) • complexHeatGaussianDx z (x - y) -
          (1 : ℝ) • complexHeatGaussianDx z (x + y)) x at hh
      simpa only [one_smul] using hh
    have hh := hsub'.const_smul (halfLineExtension f y)
    change HasDerivAt (fun t ↦ halfLineExtension f y *
      (complexHeatGaussian z (t - y) - complexHeatGaussian z (t + y)))
        (halfLineExtension f y * (complexHeatGaussianDx z (x - y) -
          complexHeatGaussianDx z (x + y))) x at hh
    simpa only [F, F', mul_comm _ (halfLineExtension f y)] using hh
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun y ↦ (2 * ‖f‖) * g y)
    (μ := volume.restrict (Ioi (0 : ℝ))) (ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1))
    ?_ (integrable_reflectedConvolution_integrand (integrable_complexHeatGaussian hz) f x₀)
    ?_ ?_ (hg.const_mul _).integrableOn (Eventually.of_forall fun y x _ ↦ hd x y)).2
  · exact Eventually.of_forall fun x ↦
      (((hcont.comp (continuous_const.sub continuous_id)).sub
        (hcont.comp (continuous_const.add continuous_id))).mul
        (continuous_halfLineExtension f)).aestronglyMeasurable
  · exact (((hcont'.comp (continuous_const.sub continuous_id)).sub
      (hcont'.comp (continuous_const.add continuous_id))).mul
      (continuous_halfLineExtension f)).aestronglyMeasurable
  · exact Eventually.of_forall fun y x hx ↦
      norm_reflectedIntegrand_le (fun w ↦ (hb x hx w).2) he f y

private noncomputable def reflectedBounded {K : ℝ → ℂ} (hK : Integrable K) (f : HalfLineForcing)
    (hcont : Continuous (reflectedConvolution K f)) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (reflectedConvolution K f) hcont
    ((2 * ∫ y : ℝ, ‖K y‖) * ‖f‖) (norm_reflectedConvolution_le hK f)

private noncomputable def heatOperatorNorm (z : ℂ) : ℝ :=
  max (2 * ∫ y : ℝ, ‖complexHeatGaussian z y‖) (2 * ∫ y : ℝ, ‖complexHeatGaussianDx z y‖)

private theorem heatOperatorNorm_nonneg (z : ℂ) : 0 ≤ heatOperatorNorm z :=
  (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ norm_nonneg _)).trans (le_max_left _ _)

private noncomputable def heatProfile {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ) (f : HalfLineForcing) :
    DirichletProfile :=
  ⟨⟨reflectedBounded (integrable_complexHeatGaussian hz) f
      (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_reflected_heat hz f x).continuousAt),
    reflectedBounded (integrable_complexHeatGaussianDx hz) f (continuous_reflected_heatDx hz f)⟩,
    reflectedConvolution_neg (complexHeatGaussian_neg z) f, hasDerivAt_reflected_heat hz f⟩

private theorem norm_heatProfile_le {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ) (f : HalfLineForcing) :
    ‖heatProfile hz f‖ ≤ heatOperatorNorm z * ‖f‖ := by
  have h : 0 ≤ heatOperatorNorm z * ‖f‖ :=
    mul_nonneg (heatOperatorNorm_nonneg z) (norm_nonneg f)
  change max ‖(heatProfile hz f).val.1‖ ‖(heatProfile hz f).val.2‖ ≤ _
  apply max_le
  · exact (BoundedContinuousFunction.norm_le h).2 fun x ↦
      (norm_reflectedConvolution_le (integrable_complexHeatGaussian hz) f x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f))
  · exact (BoundedContinuousFunction.norm_le h).2 fun x ↦
      (norm_reflectedConvolution_le (integrable_complexHeatGaussianDx hz) f x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg f))

private noncomputable def heatLinear {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ) :
    HalfLineForcing →ₗ[ℂ] DirichletProfile where
  toFun := heatProfile hz
  map_add' f g := by
    apply Subtype.ext
    apply Prod.ext
    · ext x
      exact reflectedConvolution_add (integrable_complexHeatGaussian hz) f g x
    · ext x
      exact reflectedConvolution_add (integrable_complexHeatGaussianDx hz) f g x
  map_smul' c f := by
    apply Subtype.ext
    apply Prod.ext
    · ext x
      exact reflectedConvolution_smul (complexHeatGaussian z) c f x
    · ext x
      exact reflectedConvolution_smul (complexHeatGaussianDx z) c f x

private noncomputable def heatCLM {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ) :
    HalfLineForcing →L[ℂ] DirichletProfile :=
  (heatLinear hz).mkContinuous (heatOperatorNorm z) (norm_heatProfile_le hz)

/-- The Dirichlet heat operator on the sector with opening angle π/2. -/
noncomputable def dirichletHeat (z : ℂ) : HalfLineForcing →L[ℂ] DirichletProfile :=
  if h : |z.im| < z.re then
    heatCLM (δ := ‖z‖ + 1) ⟨h, by linarith⟩
  else 0

private theorem dirichletHeat_eq_heatCLM {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ) :
    dirichletHeat z = heatCLM hz := by
  unfold dirichletHeat
  rw [dite_eq_left hz.1]
  rfl

theorem dirichletHeat_value {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ)
    (f : HalfLineForcing) (x : ℝ) :
    (dirichletHeat z f).val.1 x = reflectedConvolution (complexHeatGaussian z) f x := by
  rw [dirichletHeat_eq_heatCLM hz]
  rfl

theorem dirichletHeat_spatialDerivative {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ)
    (f : HalfLineForcing) (x : ℝ) :
    (dirichletHeat z f).val.2 x = reflectedConvolution (complexHeatGaussianDx z) f x := by
  rw [dirichletHeat_eq_heatCLM hz]
  rfl

/-- The operator bound used in the short-sector Duhamel argument. -/
theorem norm_dirichletHeat_mul_sqrt_le {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ) :
    ‖dirichletHeat z‖ * Real.sqrt ‖z‖ ≤
      max (2 * (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt (8 * Real.pi) * Real.sqrt δ)
        (8 * (Real.sqrt (4 * Real.pi))⁻¹) := by
  have hnorm := (heatLinear hz).mkContinuous_norm_le (heatOperatorNorm_nonneg z)
    (norm_heatProfile_le hz)
  rw [dirichletHeat_eq_heatCLM hz]
  refine (mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _)).trans ?_
  rw [heatOperatorNorm, max_mul_of_nonneg _ _ (Real.sqrt_nonneg _)]
  apply max_le_max
  · have h := integral_norm_complexHeatGaussian_le hz
    have h' := mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
      (Real.sqrt_le_sqrt hz.2.le) (Real.sqrt_nonneg _) (by positivity)
    simpa only [mul_assoc] using h'
  · have he := integral_norm_complexHeatGaussianDx_le hz
    have hn : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.2 (norm_pos_iff.mpr (timeSector_ne_zero hz))
    calc
      _ ≤ (2 * (4 * (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt ‖z‖)⁻¹)) * Real.sqrt ‖z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hn.le
      _ = _ := by field_simp [hn.ne']; ring

end AmericanPut.Analysis
