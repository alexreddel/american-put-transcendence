import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

/-!
# Vertical jump of a Cauchy density transform

The difference between the two off-axis transforms is a Poisson average.
Rescaling the Poisson kernel reduces its boundary limit to dominated convergence.
-/

open Complex Filter MeasureTheory Set
open scoped Topology

namespace AmericanPut

/-- Cauchy transform with denominator `s + t`, for a density on the real axis. -/
noncomputable def cauchyDensityTransform (D : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t : ℝ, D t / (s + (t : ℂ))

/-- The Cauchy density integrand is integrable at every nonreal argument. -/
theorem integrable_cauchyDensityIntegrand {D : ℝ → ℂ} (hD : Integrable D)
    {s : ℂ} (hs : s.im ≠ 0) : Integrable (fun t : ℝ ↦ D t / (s + (t : ℂ))) := by
  have hbound : Integrable (fun t : ℝ ↦ ‖D t‖ * |s.im|⁻¹) := hD.norm.mul_const _
  refine hbound.mono' ?_ ?_
  · have hm : Measurable (fun t : ℝ ↦ (s + (t : ℂ))⁻¹) := by fun_prop
    simp only [div_eq_mul_inv]
    exact hD.aestronglyMeasurable.mul hm.aestronglyMeasurable
  · filter_upwards with t
    rw [norm_div, div_eq_mul_inv]
    have hnorm : |s.im| ≤ ‖s + (t : ℂ)‖ := by
      simpa using abs_im_le_norm (s + (t : ℂ))
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (abs_pos.mpr hs) hnorm) (norm_nonneg _)

/-- Uniform decay in the imaginary coordinate away from the real axis. -/
theorem norm_cauchyDensityTransform_le {D : ℝ → ℂ} (hD : Integrable D) {s : ℂ}
    (hs : s.im ≠ 0) : ‖cauchyDensityTransform D s‖ ≤ (∫ t : ℝ, ‖D t‖) * |s.im|⁻¹ := by
  unfold cauchyDensityTransform
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hD.norm.mul_const _)
  filter_upwards with t
  rw [norm_div, div_eq_mul_inv]
  have hnorm : |s.im| ≤ ‖s + (t : ℂ)‖ := by simpa using abs_im_le_norm (s + (t : ℂ))
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (abs_pos.mpr hs) hnorm) (norm_nonneg _)

private noncomputable def normalizedPoisson (v : ℝ) : ℝ := (1 + v ^ 2)⁻¹ / Real.pi

private theorem continuous_normalizedPoisson : Continuous normalizedPoisson := by
  unfold normalizedPoisson
  have hpoly : Continuous (fun v : ℝ ↦ 1 + v ^ 2) := by fun_prop
  exact (hpoly.inv₀ (fun v ↦ ne_of_gt (by positivity))).div_const _

private theorem normalizedPoisson_nonneg (v : ℝ) : 0 ≤ normalizedPoisson v := by
  unfold normalizedPoisson
  positivity

private theorem integrable_normalizedPoisson : Integrable normalizedPoisson :=
  integrable_inv_one_add_sq.div_const _

private theorem integral_normalizedPoisson : ∫ v : ℝ, normalizedPoisson v = 1 := by
  unfold normalizedPoisson
  rw [integral_div, integral_univ_inv_one_add_sq, div_self Real.pi_ne_zero]

private theorem cauchyDensityJump_integrand (x y t : ℝ) (hy : 0 < y) (a : ℂ) :
    (a / (-(x : ℂ) - I * (y : ℂ) + (t : ℂ)) -
      a / (-(x : ℂ) + I * (y : ℂ) + (t : ℂ))) / (2 * (Real.pi : ℂ) * I) =
    (y / (Real.pi * ((t - x) ^ 2 + y ^ 2)) : ℝ) • a := by
  have hminus : -(x : ℂ) - I * (y : ℂ) + (t : ℂ) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [mul_im, hy.ne'] at hi
  have hplus : -(x : ℂ) + I * (y : ℂ) + (t : ℂ) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [mul_im, hy.ne'] at hi
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq : (↑((t - x) ^ 2 + y ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [real_smul, ofReal_div, ofReal_mul]
  field_simp [hminus, hplus, hpi, I_ne_zero, hq]
  push_cast
  ring_nf
  have hI : I ^ 3 = -I := by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, I_sq, neg_one_mul]
  rw [hI]
  ring

private theorem cauchyDensityJump_eq_normalizedPoisson {D : ℝ → ℂ} (hD : Integrable D)
    (x y : ℝ) (hy : 0 < y) :
    (cauchyDensityTransform D (-(x : ℂ) - I * (y : ℂ)) -
      cauchyDensityTransform D (-(x : ℂ) + I * (y : ℂ))) / (2 * (Real.pi : ℂ) * I) =
    ∫ v : ℝ, normalizedPoisson v • D (x + y * v) := by
  have hminus := integrable_cauchyDensityIntegrand hD
    (s := -(x : ℂ) - I * (y : ℂ)) (by simp [mul_im, hy.ne'])
  have hplus := integrable_cauchyDensityIntegrand hD
    (s := -(x : ℂ) + I * (y : ℂ)) (by simp [mul_im, hy.ne'])
  simp only [cauchyDensityTransform]
  rw [← integral_sub hminus hplus, ← integral_div]
  simp_rw [cauchyDensityJump_integrand x y _ hy]
  let g : ℝ → ℂ := fun t ↦ (y / (Real.pi * ((t - x) ^ 2 + y ^ 2)) : ℝ) • D t
  change (∫ t : ℝ, g t) = _
  have hchange := Measure.integral_comp_mul_left (fun t : ℝ ↦ g (x + t)) y
  rw [integral_add_left_eq_self, abs_of_pos (inv_pos.mpr hy)] at hchange
  have hchange' := congrArg (fun z : ℂ ↦ y • z) hchange
  simp only [smul_smul, mul_inv_cancel₀ hy.ne', one_smul] at hchange'
  rw [← hchange', ← integral_smul]
  apply integral_congr_ae
  filter_upwards with v
  unfold g normalizedPoisson
  rw [smul_smul]
  congr 1
  have hy0 := hy.ne'
  have hh : (1 : ℝ) + v ^ 2 ≠ 0 := by positivity
  field_simp [hy0, Real.pi_ne_zero, hh]
  ring

/-- The normalized difference of the two vertical approaches to the cut tends to the density
at every point where it is continuous. -/
theorem tendsto_cauchyDensityJump {D : ℝ → ℂ} (hD : Integrable D) {x : ℝ}
    (hcont : ContinuousAt D x) (M : ℝ) (hM : ∀ t, ‖D t‖ ≤ M) :
    Tendsto (fun y : ℝ ↦ (cauchyDensityTransform D (-(x : ℂ) - I * (y : ℂ)) -
      cauchyDensityTransform D (-(x : ℂ) + I * (y : ℂ))) / (2 * (Real.pi : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (D x)) := by
  have hmass : (∫ v : ℝ, normalizedPoisson v • D x) = D x := by
    simp only [real_smul, integral_mul_const, integral_complex_ofReal,
      integral_normalizedPoisson, ofReal_one, one_mul]
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[>] (0 : ℝ)) (F := fun y v : ℝ ↦ normalizedPoisson v • D (x + y * v))
    (f := fun v : ℝ ↦ normalizedPoisson v • D x) (fun v ↦ normalizedPoisson v * M)
    ?_ ?_ (integrable_normalizedPoisson.mul_const M) ?_
  · rw [hmass] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (cauchyDensityJump_eq_normalizedPoisson hD x y hy).symm
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := (mem_Ioi.mp hy).ne'
    have hAffineAE : QuasiMeasurePreserving (fun v : ℝ ↦ x + y * v) volume volume :=
      (measurePreserving_add_left volume x).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hy0)
    exact continuous_normalizedPoisson.aestronglyMeasurable.smul
      (hD.aestronglyMeasurable.comp_quasiMeasurePreserving hAffineAE)
  · exact Eventually.of_forall fun y ↦ Eventually.of_forall fun v ↦ by
      rw [norm_smul, Real.norm_of_nonneg (normalizedPoisson_nonneg v)]
      exact mul_le_mul_of_nonneg_left (hM _) (normalizedPoisson_nonneg v)
  · apply Eventually.of_forall
    intro v
    have harg : Tendsto (fun y : ℝ ↦ x + y * v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have hc : Continuous (fun y : ℝ ↦ x + y * v) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact (hcont.tendsto.comp harg).const_smul _

end AmericanPut
