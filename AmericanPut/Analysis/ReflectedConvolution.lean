import AmericanPut.Analysis.DirichletNonlinearity
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Reflected convolution on the half-line

The difference of the two reflected translates acts on bounded forcing.
The full-line L¹ norm controls the resulting spatial supremum norm.
-/

namespace AmericanPut.Analysis

open Complex MeasureTheory Set
open scoped BoundedContinuousFunction

/-- Extend half-line forcing continuously to the left by its value at zero. -/
noncomputable def halfLineExtension (f : HalfLineForcing) (y : ℝ) : ℂ :=
  f ⟨max y 0, le_max_right y 0⟩

theorem continuous_halfLineExtension (f : HalfLineForcing) :
    Continuous (halfLineExtension f) :=
  f.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)

theorem norm_halfLineExtension_le (f : HalfLineForcing) (y : ℝ) :
    ‖halfLineExtension f y‖ ≤ ‖f‖ := f.norm_coe_le_norm _

@[simp] theorem halfLineExtension_add (f g : HalfLineForcing) (y : ℝ) :
    halfLineExtension (f + g) y = halfLineExtension f y + halfLineExtension g y := rfl

@[simp] theorem halfLineExtension_smul (c : ℂ) (f : HalfLineForcing) (y : ℝ) :
    halfLineExtension (c • f) y = c * halfLineExtension f y := rfl

/-- Convolution with the odd reflection of half-line forcing. -/
noncomputable def reflectedConvolution (K : ℝ → ℂ) (f : HalfLineForcing) (x : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), (K (x - y) - K (x + y)) * halfLineExtension f y

theorem integrable_reflectedConvolution_integrand {K : ℝ → ℂ} (hK : Integrable K)
    (f : HalfLineForcing) (x : ℝ) :
    IntegrableOn (fun y ↦ (K (x - y) - K (x + y)) * halfLineExtension f y) (Ioi (0 : ℝ)) := by
  have hk := (hK.comp_sub_left x).sub (hK.comp_add_left x)
  refine ((hk.norm.mul_const ‖f‖).integrableOn).mono' ?_ ?_
  · exact (hk.aestronglyMeasurable.mul (continuous_halfLineExtension f).aestronglyMeasurable).restrict
  · exact Filter.Eventually.of_forall fun y ↦ by
      simp only [norm_mul, Pi.sub_apply]
      exact mul_le_mul_of_nonneg_left (norm_halfLineExtension_le f y) (norm_nonneg _)

theorem norm_reflectedConvolution_le {K : ℝ → ℂ} (hK : Integrable K)
    (f : HalfLineForcing) (x : ℝ) :
    ‖reflectedConvolution K f x‖ ≤ (2 * ∫ y : ℝ, ‖K y‖) * ‖f‖ := by
  have hK₁ : Integrable (fun y ↦ ‖K (x - y)‖) := (hK.comp_sub_left x).norm
  have hK₂ : Integrable (fun y ↦ ‖K (x + y)‖) := (hK.comp_add_left x).norm
  unfold reflectedConvolution
  refine (norm_integral_le_of_norm_le
    ((hK₁.add hK₂).mul_const ‖f‖).integrableOn ?_).trans ?_
  · exact Filter.Eventually.of_forall fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul (norm_sub_le _ _) (norm_halfLineExtension_le f y) (norm_nonneg _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [integral_mul_const, integral_add' hK₁.integrableOn hK₂.integrableOn, two_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
  have h₁ := setIntegral_le_integral (s := Ioi (0 : ℝ)) hK₁
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
  have h₂ := setIntegral_le_integral (s := Ioi (0 : ℝ)) hK₂
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
  rw [integral_sub_left_eq_self (fun y ↦ ‖K y‖) volume x] at h₁
  rw [integral_add_left_eq_self (μ := volume) (fun y ↦ ‖K y‖) x] at h₂
  exact add_le_add h₁ h₂

theorem reflectedConvolution_sub_kernel {K J : ℝ → ℂ} (hK : Integrable K) (hJ : Integrable J)
    (f : HalfLineForcing) (x : ℝ) :
    reflectedConvolution K f x - reflectedConvolution J f x = reflectedConvolution (K - J) f x := by
  unfold reflectedConvolution
  rw [← integral_sub (integrable_reflectedConvolution_integrand hK f x)
    (integrable_reflectedConvolution_integrand hJ f x)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)

theorem reflectedConvolution_add {K : ℝ → ℂ} (hK : Integrable K)
    (f g : HalfLineForcing) (x : ℝ) :
    reflectedConvolution K (f + g) x = reflectedConvolution K f x + reflectedConvolution K g x := by
  unfold reflectedConvolution
  simp only [halfLineExtension_add, mul_add]
  exact integral_add (integrable_reflectedConvolution_integrand hK f x)
    (integrable_reflectedConvolution_integrand hK g x)

theorem reflectedConvolution_smul (K : ℝ → ℂ) (c : ℂ) (f : HalfLineForcing) (x : ℝ) :
    reflectedConvolution K (c • f) x = c * reflectedConvolution K f x := by
  unfold reflectedConvolution
  simp only [halfLineExtension_smul, mul_left_comm _ c, integral_const_mul]

theorem reflectedConvolution_neg {K : ℝ → ℂ} (hK : Function.Even K)
    (f : HalfLineForcing) (x : ℝ) :
    reflectedConvolution K f (-x) = -reflectedConvolution K f x := by
  unfold reflectedConvolution
  rw [← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y ↦ by
    change (K (-x - y) - K (-x + y)) * halfLineExtension f y =
      -((K (x - y) - K (x + y)) * halfLineExtension f y)
    rw [show -x - y = -(x + y) by ring, show -x + y = -(x - y) by ring, hK, hK]
    ring

end AmericanPut.Analysis
