import AmericanPut.Analysis.ContourShift
import AmericanPut.Analysis.SmoothedDerivatives

/-!
# From the Fourier parametrization to a shifted vertical integral

The factor (2πi) comes from the Fourier parametrization of the vertical
line. The jump is the lower bank minus the upper bank.
-/

namespace AmericanPut

open Complex Filter MeasureTheory Set
open scoped Topology Interval

/-- Join two half-line contours at a point away from the cut. -/
theorem bankVertical_eq_integral {upper reflectedLower : ℂ → ℂ} {c : ℝ}
    {g : ℝ → ℂ} (hg : Integrable g)
    (hu : ∀ y : ℝ, 0 < y → upper (c + y * I) = g y)
    (hl : ∀ y : ℝ, 0 < y → reflectedLower (-c + y * I) = g (-y)) :
    bankVertical upper reflectedLower c = I * ∫ y : ℝ, g y := by
  have hup : (∫ y in Ioi (0 : ℝ), upper (c + y * I)) = ∫ y in Ioi (0 : ℝ), g y := by
    apply setIntegral_congr_fun measurableSet_Ioi
    exact hu
  have hlo : (∫ y in Ioi (0 : ℝ), reflectedLower (-c + y * I)) =
      ∫ y in Ioi (0 : ℝ), g (-y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    exact hl
  rw [bankVertical, hup, hlo, integral_comp_neg_Ioi, neg_zero]
  have hsum := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hg
  rw [compl_Ioi] at hsum
  rw [hsum]

/-- Rescaling the Fourier parameter gives the vertical normalization. -/
theorem integral_fourierParam_eq_bankVertical {upper reflectedLower : ℂ → ℂ} {c : ℝ}
    {g : ℝ → ℂ} (hg : Integrable g)
    (hu : ∀ y : ℝ, 0 < y → upper (c + y * I) = g y)
    (hl : ∀ y : ℝ, 0 < y → reflectedLower (-c + y * I) = g (-y)) :
    (∫ ξ : ℝ, g ((2 * Real.pi) * ξ)) =
      bankVertical upper reflectedLower c / (2 * (Real.pi : ℂ) * I) := by
  rw [bankVertical_eq_integral hg hu hl]
  rw [Measure.integral_comp_mul_left]
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [abs_of_pos (inv_pos.mpr hπ), Complex.real_smul]
  push_cast
  field_simp [Complex.I_ne_zero, (ofReal_ne_zero.mpr Real.pi_pos.ne' : (↑Real.pi : ℂ) ≠ 0)]

/-- Conversion from the fixed-height smoothing identity for the `m`th
derivative to the vertical contour normalization. -/
theorem smoothed_laplace_bankVertical {f : ℝ → ℂ} (q m : ℕ) (c h t : ℝ)
    (hh : 0 < h) (ht : h < t) (hf : Integrable (dampedPositive f c))
    (hreg : ∀ n x, 0 < x → DifferentiableAt ℝ (iteratedDeriv n f) x)
    {upper reflectedLower : ℂ → ℂ} (g : ℝ → ℂ)
    (hg : Integrable g)
    (hu : ∀ y : ℝ, 0 < y → upper (c + y * I) = g y)
    (hl : ∀ y : ℝ, 0 < y → reflectedLower (-c + y * I) = g (-y))
    (hgF : ∀ y : ℝ, g y = exp (((c : ℂ) + y * I) * t) *
      (((c : ℂ) + y * I) ^ m * (oneSidedLaplace f ((c : ℂ) + y * I) *
        smoothingMultiplier (momentKernel q) ((h : ℂ) * ((c : ℂ) + y * I))))) :
    (∫ v : ℝ, (momentKernel q v : ℂ) * iteratedDeriv m f (t + h * v)) =
      bankVertical upper reflectedLower c / (2 * (Real.pi : ℂ) * I) := by
  rw [smoothed_laplace_fourier_iteratedDeriv q m c h t hh ht hf hreg]
  have he : ∀ ξ : ℝ, exp (laplaceFrequency c ξ * t) * smoothedSpectralWeight f q m c h ξ =
      g ((2 * Real.pi) * ξ) := fun ξ ↦ (hgF ((2 * Real.pi) * ξ)).symm
  simp_rw [smoothedSpectralIntegral, he]
  exact integral_fourierParam_eq_bankVertical hg hu hl

end AmericanPut
