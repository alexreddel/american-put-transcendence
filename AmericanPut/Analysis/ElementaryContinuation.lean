import AmericanPut.Analysis.Laplace
import AmericanPut.Analysis.Normalization
import AmericanPut.Analysis.SegmentConvolution
import Mathlib.Analysis.Calculus.DSlope

/-!
# The elementary term of the transformed equation

The numerator at `z = 1` vanishes for the Black–Scholes normalization.
The divided slope provides the analytic extension through that point.
-/

namespace AmericanPut

open Complex Set
open scoped Interval

private noncomputable def elementaryNumerator (ρ : ℂ) (μ : ℝ) (z : ℂ) : ℂ :=
  (∫ v in (0 : ℝ)..μ, Complex.exp (-(ρ + z) * v)) -
    Complex.exp (-(ρ + z) * μ) / (1 - ρ)

private theorem analyticAt_elementaryNumerator {ρ z : ℂ} {μ : ℝ} :
    AnalyticAt ℂ (elementaryNumerator ρ μ) z := by
  have h : AnalyticOnNhd ℂ (fun z ↦ ∫ v in (0 : ℝ)..μ, Complex.exp (-(ρ + z) * v)) univ :=
    analyticOnNhd_intervalIntegral isOpen_univ (by fun_prop) (fun _ _ _ _ ↦ by fun_prop)
  exact (h z (mem_univ _)).sub (by fun_prop)

private theorem elementaryNumerator_at_one (p : Parameters) :
    elementaryNumerator (rho p) (mu p) 1 = 0 := by
  have h₁ : (1 : ℂ) + (rho p : ℂ) ≠ 0 := by
    exact_mod_cast (one_add_rho_pos p).ne'
  have h₂ : (1 : ℂ) - (rho p : ℂ) ≠ 0 := by
    exact_mod_cast (one_sub_rho_pos p).ne'
  have ha : ((rho p : ℂ) + 1) ≠ 0 := by simpa [add_comm] using h₁
  have hExp : Complex.exp (-((rho p : ℂ) + 1) * mu p) = (1 - (rho p : ℂ)) / 2 := by
    exact_mod_cast (by rw [add_comm (rho p) 1]; exact exp_log_scale p)
  unfold elementaryNumerator
  rw [integral_exp_mul_complex (neg_ne_zero.mpr ha)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hExp]
  field_simp
  ring

/-- The continued elementary term in (5), analytic away from `z = -1`. -/
noncomputable def continuedElementaryTransform (p : Parameters) (z : ℂ) : ℂ :=
  dslope (elementaryNumerator (rho p) (mu p)) 1 z / (z + 1)

theorem analyticOnNhd_continuedElementaryTransform (p : Parameters) :
    AnalyticOnNhd ℂ (continuedElementaryTransform p) {z | z ≠ -1} := by
  intro z hz
  have h : z + 1 ≠ 0 := by
    intro he
    exact hz (eq_neg_of_add_eq_zero_left he)
  unfold continuedElementaryTransform
  exact (analyticAt_elementaryNumerator.dslope 1).div (by fun_prop) h

theorem continuedElementaryTransform_eq (p : Parameters) {z : ℂ} (hz : z ≠ 1) :
    continuedElementaryTransform p z = elementaryTransform (rho p) (mu p) z := by
  simp only [continuedElementaryTransform, dslope_of_ne _ hz, slope_def_field,
    elementaryNumerator_at_one, sub_zero]
  change elementaryNumerator (rho p) (mu p) z / (z - 1) / (z + 1) =
    elementaryNumerator (rho p) (mu p) z / (z ^ 2 - 1)
  rw [div_div, show (z - 1) * (z + 1) = z ^ 2 - 1 by ring]

/-- The elementary term is bounded at large imaginary height on the
closed principal-root side. -/
theorem norm_continuedElementaryTransform_le (p : Parameters) {z : ℂ} (hz : 0 ≤ z.re)
    (hi : 1 ≤ |(z ^ (2 : ℕ)).im|) :
    ‖continuedElementaryTransform p z‖ ≤
      (mu p + (1 - rho p)⁻¹) * Real.exp (|rho p| * mu p) := by
  have hμ := (mu_pos p).le
  have hρ := one_sub_rho_pos p
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hi
    norm_num at hi
  have hExp (x : ℝ) (hx : x ∈ Icc 0 (mu p)) :
      ‖Complex.exp (-((rho p : ℂ) + z) * (x : ℂ))‖ ≤ Real.exp (|rho p| * mu p) := by
    rw [norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [mul_re, neg_re, add_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    apply mul_le_mul (by linarith [neg_le_abs (rho p)]) hx.2 hx.1 (abs_nonneg _)
  have hInt : ‖∫ v in (0 : ℝ)..mu p, Complex.exp (-((rho p : ℂ) + z) * v)‖ ≤
      Real.exp (|rho p| * mu p) * mu p := by
    simpa only [sub_zero, abs_of_nonneg hμ] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := mu p)
        (C := Real.exp (|rho p| * mu p)) (fun x hx ↦ hExp x (by
          rw [uIoc_of_le hμ] at hx
          exact Ioc_subset_Icc_self hx))
  have hIm : (z ^ (2 : ℕ) - 1).im = (z ^ (2 : ℕ)).im := by simp
  have hDen : 1 ≤ ‖z ^ (2 : ℕ) - 1‖ := by
    rw [← hIm] at hi
    exact hi.trans (abs_im_le_norm _)
  have hNum : ‖Complex.exp (-((rho p : ℂ) + z) * (mu p : ℂ)) / (1 - (rho p : ℂ))‖ ≤
      Real.exp (|rho p| * mu p) / (1 - rho p) := by
    rw [norm_div, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact div_le_div_of_nonneg_right (hExp _ ⟨hμ, le_rfl⟩) hρ.le
  rw [continuedElementaryTransform_eq p hz1, elementaryTransform, norm_div, div_le_iff₀ (zero_lt_one.trans_le hDen)]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ Real.exp (|rho p| * mu p) * mu p + Real.exp (|rho p| * mu p) / (1 - rho p) := add_le_add hInt hNum
    _ = (mu p + (1 - rho p)⁻¹) * Real.exp (|rho p| * mu p) := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hDen

end AmericanPut
