import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Gaussian escape estimates for a shrinking exercise step -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

/-- Exponential moment restricted to Brownian increments above a fixed exit distance. -/
noncomputable def gaussianEscape (c a : ℝ) (δ : ℝ≥0) : ℝ :=
  ∫ z in Ioi a, Real.exp (c * z) ∂gaussianReal 0 δ

theorem gaussianEscape_nonneg (c a : ℝ) (δ : ℝ≥0) : 0 ≤ gaussianEscape c a δ :=
  integral_nonneg fun _ ↦ Real.exp_nonneg _

/-- Exponential tilting gives a uniform Gaussian escape bound for small step lengths. -/
theorem gaussianEscape_le (c : ℝ) {a : ℝ} (ha : 0 < a) {δ : ℝ≥0}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    gaussianEscape c a δ ≤ Real.exp (c ^ 2 / 2 + c * a / 2) *
      Real.exp (-(3 * a ^ 2 / 8) * ((δ : ℝ)⁻¹)) := by
  let k := a / (2 * (δ : ℝ))
  have hδ' : (0 : ℝ) < δ := hδ
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hf : Integrable (fun z ↦ Real.exp (-k * a) * Real.exp ((c + k) * z))
      (gaussianReal 0 δ) :=
    (integrable_exp_mul_gaussianReal (c + k)).const_mul _
  have hpoint (z : ℝ) : (Ioi a).indicator (fun y ↦ Real.exp (c * y)) z ≤
      Real.exp (-k * a) * Real.exp ((c + k) * z) := by
    by_cases hz : z ∈ Ioi a
    · rw [indicator_of_mem hz, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hza : a ≤ z := (show a < z from hz).le
      nlinarith only [mul_le_mul_of_nonneg_left hza hk]
    · rw [indicator_of_notMem hz]
      exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have heq : -k * a + (δ : ℝ) * (c + k) ^ 2 / 2 =
      (δ : ℝ) * c ^ 2 / 2 + c * a / 2 - (3 * a ^ 2 / 8) * ((δ : ℝ)⁻¹) := by
    dsimp [k]
    field_simp [hδ'.ne']
    ring
  rw [← Real.exp_add]
  calc
    gaussianEscape c a δ ≤ ∫ z, Real.exp (-k * a) * Real.exp ((c + k) * z) ∂gaussianReal 0 δ := by
      rw [gaussianEscape, ← integral_indicator measurableSet_Ioi]
      exact integral_mono ((integrable_exp_mul_gaussianReal c).indicator measurableSet_Ioi) hf hpoint
    _ = Real.exp (-k * a + (δ : ℝ) * (c + k) ^ 2 / 2) := by
      rw [integral_const_mul]
      change Real.exp (-k * a) * mgf (fun z : ℝ ↦ z) (gaussianReal 0 δ) (c + k) = _
      simp only [mgf_fun_id_gaussianReal, zero_mul, zero_add, ← Real.exp_add]
    _ ≤ _ := by
      rw [heq]
      apply Real.exp_le_exp.mpr
      have hl := mul_le_mul_of_nonneg_right (show (δ : ℝ) ≤ 1 from hδ₁) (sq_nonneg c)
      linarith only [hl]

/-- After division by the step length, the tilted Gaussian escape still vanishes. -/
theorem tendsto_gaussianEscape_div (c : ℝ) {a : ℝ} (ha : 0 < a)
    {δ : ℕ → ℝ≥0} (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ gaussianEscape c a (δ n) / (δ n : ℝ)) atTop (𝓝 0) := by
  let b : ℝ := 3 * a ^ 2 / 8
  have hb : 0 < b := by dsimp [b]; positivity
  have hlim' : Tendsto (fun n ↦ (δ n : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.mpr hlim
  have hinv : Tendsto (fun n ↦ ((δ n : ℝ)⁻¹)) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hlim', Eventually.of_forall fun n ↦ (show (0 : ℝ) < δ n from hδ n)⟩)
  have hscaled : Tendsto (fun n ↦ b * ((δ n : ℝ)⁻¹)) atTop atTop :=
    (tendsto_id.const_mul_atTop hb).comp hinv
  have hdecay := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscaled).const_mul
    (Real.exp (c ^ 2 / 2 + c * a / 2) / b)
  have hboundlim : Tendsto (fun n ↦ Real.exp (c ^ 2 / 2 + c * a / 2) *
      Real.exp (-b * ((δ n : ℝ)⁻¹)) / (δ n : ℝ)) atTop (𝓝 0) := by
    rw [mul_zero] at hdecay
    refine hdecay.congr fun n ↦ ?_
    simp only [Function.comp_apply, pow_one, neg_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, mul_assoc (Real.exp _),
      inv_mul_cancel₀ hb.ne', mul_one]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hboundlim ?_ ?_
  · exact Eventually.of_forall fun n ↦ div_nonneg (gaussianEscape_nonneg c a _) (hδ n).le
  · filter_upwards [(tendsto_order.mp hlim).2 1 zero_lt_one] with n hn
    exact div_le_div_of_nonneg_right (gaussianEscape_le c ha (hδ n) hn.le) (hδ n).le

end AmericanPut.Stochastic
