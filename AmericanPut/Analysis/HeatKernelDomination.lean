import AmericanPut.Analysis.ComplexHeatGaussian

/-!
# Local domination for translated heat kernels

The same Gaussian majorant works for bounded spatial translations and
complex times in a bounded sector separated from zero.
-/

namespace AmericanPut.Analysis

open Complex MeasureTheory Set

/-- Both kernels are locally bounded in complex time by a polynomial
times a real Gaussian. -/
theorem exists_heatKernel_envelope {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) :
    ∃ (C b : ℝ), 0 ≤ C ∧ 0 < b ∧ ∀ z ∈ timeSector δ, m ≤ ‖z‖ → ∀ x : ℝ,
      ‖complexHeatGaussian z x‖ ≤ C * ((1 + |x|) * Real.exp (-b * x ^ 2)) ∧
      ‖complexHeatGaussianDx z x‖ ≤ C * ((1 + |x|) * Real.exp (-b * x ^ 2)) := by
  let A := (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt m)⁻¹
  let C := max A (A / (2 * m))
  let b := 1 / (8 * δ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨C, b, hC, hb, fun z hz hzm x ↦ ?_⟩
  have hzp : 0 < ‖z‖ := hm.trans_le hzm
  have hp : 0 ≤ (Real.sqrt (4 * Real.pi))⁻¹ := by positivity
  have hAs : (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt ‖z‖)⁻¹ ≤ A := by
    apply mul_le_mul_of_nonneg_left _ hp
    exact inv_anti₀ (Real.sqrt_pos.2 hm) (Real.sqrt_le_sqrt hzm)
  have hD : ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt ‖z‖)⁻¹) / (2 * ‖z‖) ≤ A / (2 * m) :=
    div_le_div₀ hA hAs (by positivity) (by linarith)
  have he : Real.exp (-(1 / (8 * ‖z‖)) * x ^ 2) ≤ Real.exp (-b * x ^ 2) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
    exact neg_le_neg (one_div_le_one_div_of_le (by positivity) (by linarith [hz.2]))
  constructor
  · refine (norm_complexHeatGaussian_le hz x).trans ?_
    calc
      _ ≤ A * Real.exp (-b * x ^ 2) := mul_le_mul hAs he (Real.exp_pos _).le hA
      _ ≤ C * ((1 + |x|) * Real.exp (-b * x ^ 2)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
          (le_mul_of_one_le_right hC (by linarith [abs_nonneg x]))) (Real.exp_pos _).le
  · refine (norm_complexHeatGaussianDx_le hz x).trans ?_
    exact mul_le_mul (hD.trans (le_max_right _ _))
      (mul_le_mul (by linarith) he (Real.exp_pos _).le (by positivity))
      (by positivity) hC

/-- An integrable common majorant for each of the two reflected translations
of the heat kernel and its spatial derivative. -/
theorem exists_shifted_heatKernel_majorant {δ m A : ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hA : 0 ≤ A) :
    ∃ g : ℝ → ℝ, Integrable g ∧ (∀ y, 0 ≤ g y) ∧ (∀ y, g (-y) = g y) ∧
      ∀ z ∈ timeSector δ, m ≤ ‖z‖ → ∀ x : ℝ, |x| ≤ A → ∀ y : ℝ,
        ‖complexHeatGaussian z (x - y)‖ ≤ g y ∧
          ‖complexHeatGaussianDx z (x - y)‖ ≤ g y := by
  obtain ⟨C, b, hC, hb, hK⟩ := exists_heatKernel_envelope hδ hm
  let g (y : ℝ) := (C * (1 + A) * Real.exp (b * A ^ 2)) *
    ((1 + |y|) * Real.exp (-(b / 2) * y ^ 2))
  have hbi : 0 < b / 2 := by positivity
  have hInt : Integrable (fun y : ℝ ↦ (1 + |y|) * Real.exp (-(b / 2) * y ^ 2)) := by
    have h₀ := integrable_exp_neg_mul_sq hbi
    have h₁ : Integrable (fun y : ℝ ↦ |y| * Real.exp (-(b / 2) * y ^ 2)) := by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using
        (integrable_mul_exp_neg_mul_sq hbi).norm
    convert h₀.add h₁ using 1
    funext y
    simp [add_mul]
  refine ⟨g, hInt.const_mul _, fun _ ↦ by unfold g; positivity, fun _ ↦ by simp [g], ?_⟩
  intro z hz hzm x hx y
  have hxy : |x - y| ≤ A + |y| := (abs_sub _ _).trans (add_le_add_left hx _)
  have hpoly : 1 + |x - y| ≤ (1 + A) * (1 + |y|) := by
    nlinarith [mul_nonneg hA (abs_nonneg y)]
  have hsq : y ^ 2 / 2 - A ^ 2 ≤ (x - y) ^ 2 := by
    have hx2 : x ^ 2 ≤ A ^ 2 := by nlinarith [sq_abs x, mul_self_le_mul_self (abs_nonneg x) hx]
    nlinarith [sq_nonneg (2 * x - y)]
  have he : Real.exp (-b * (x - y) ^ 2) ≤
      Real.exp (b * A ^ 2) * Real.exp (-(b / 2) * y ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hsq hb.le])
  have hg : C * ((1 + |x - y|) * Real.exp (-b * (x - y) ^ 2)) ≤ g y := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul hpoly he (Real.exp_pos _).le (by positivity)) hC).trans_eq ?_
    unfold g
    ring
  exact ⟨(hK z hz hzm (x - y)).1.trans hg, (hK z hz hzm (x - y)).2.trans hg⟩

theorem continuousOn_uncurry_complexHeatGaussian (δ : ℝ) :
    ContinuousOn (Function.uncurry complexHeatGaussian) (timeSector δ ×ˢ univ) := by
  have hz : ∀ p ∈ timeSector δ ×ˢ (univ : Set ℝ), p.1 ≠ 0 :=
    fun _ hp ↦ timeSector_ne_zero hp.1
  have hp : ContinuousOn (fun p : ℂ × ℝ ↦ p.1 ^ ((-((1 : ℝ) / 2)) : ℂ))
      (timeSector δ ×ˢ univ) := by
    intro p h
    have hc : ContinuousAt (fun w : ℂ ↦ w ^ ((-((1 : ℝ) / 2)) : ℂ)) p.1 :=
      (Complex.hasStrictDerivAt_cpow_const (Or.inl (timeSector_re_pos h.1))).hasDerivAt.continuousAt
    exact (hc.comp continuous_fst.continuousAt).continuousWithinAt
  have hden : Continuous (fun p : ℂ × ℝ ↦ (4 : ℂ) * p.1) := by fun_prop
  have hnum : Continuous (fun p : ℂ × ℝ ↦ -((p.2 : ℂ) ^ 2)) := by fun_prop
  exact (continuousOn_const.mul hp).mul
    (continuous_exp.comp_continuousOn
      (hnum.continuousOn.div hden.continuousOn (fun p h ↦ mul_ne_zero (by norm_num) (hz p h))))

theorem continuousOn_uncurry_complexHeatGaussianDx (δ : ℝ) :
    ContinuousOn (Function.uncurry complexHeatGaussianDx) (timeSector δ ×ˢ univ) := by
  have hden : Continuous (fun p : ℂ × ℝ ↦ (2 : ℂ) * p.1) := by fun_prop
  have hnum : Continuous (fun p : ℂ × ℝ ↦ -(p.2 : ℂ)) := by fun_prop
  have hz : ∀ p ∈ timeSector δ ×ˢ (univ : Set ℝ), 2 * p.1 ≠ 0 :=
    fun _ hp ↦ mul_ne_zero (by norm_num) (timeSector_ne_zero hp.1)
  exact (hnum.continuousOn.div hden.continuousOn hz).mul
      (continuousOn_uncurry_complexHeatGaussian δ)

end AmericanPut.Analysis
