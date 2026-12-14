import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp

/-!
# Finite expansion of a nonlinear Laplace identity

The Taylor remainder is kept inside the integral for separate holomorphy estimates.
-/

namespace AmericanPut

open MeasureTheory Set

/-- The time weight in the transform after the change of variable `s = z²`. -/
noncomputable def laplaceWeight (s : ℂ) (t : ℝ) : ℂ := Complex.exp (-(s - 1) * t)

/-- The transform of the `j`th power of the normalized gap. -/
noncomputable def gapTransform (u : ℝ → ℝ) (j : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), laplaceWeight s t * (u t : ℂ) ^ j

/-- The elementary term in (5). Its numerator avoids a division by `ρ+z`. -/
noncomputable def elementaryTransform (ρ : ℂ) (μ : ℝ) (z : ℂ) : ℂ :=
  ((∫ v in (0 : ℝ)..μ, Complex.exp (-(ρ + z) * v)) -
    Complex.exp (-(ρ + z) * μ) / (1 - ρ)) / (z ^ 2 - 1)

/-- The coefficient of `F_j` in (5). -/
noncomputable def gapTaylorWeight (a : ℂ) (j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * a ^ (j - 1) / (j.factorial : ℂ)

/-- The integrated exponential remainder in (5), for a nonzero `a = ρ+z`. -/
noncomputable def gapTaylorRemainder (u : ℝ → ℝ) (J : ℕ) (s a : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), laplaceWeight s t *
    (Complex.exp (-a * u t) - 1 + a * u t -
      a * ∑ j ∈ Finset.Icc 2 J, gapTaylorWeight a j * (u t : ℂ) ^ j) / a

private theorem integrableOn_weight_mul_of_bound {s : ℂ} (hs : 1 < s.re) {f : ℝ → ℂ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ t > 0, ‖f t‖ ≤ C) :
    IntegrableOn (fun t ↦ laplaceWeight s t * f t) (Ioi (0 : ℝ)) := by
  have hneg : (-(s - 1)).re < 0 := by simpa [Complex.sub_re, sub_neg] using hs
  have hw : IntegrableOn (laplaceWeight s) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_complex_Ioi hneg 0
  apply (hw.norm.mul_const C).mono'
  · exact ((by unfold laplaceWeight; fun_prop : Measurable (laplaceWeight s)).mul hf).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)

theorem integrableOn_gapTransform {s : ℂ} (hs : 1 < s.re) {u : ℝ → ℝ}
    (hu : Measurable u) (M : ℝ) (hM : ∀ t > 0, |u t| ≤ M) (j : ℕ) :
    IntegrableOn (fun t ↦ laplaceWeight s t * (u t : ℂ) ^ j) (Ioi (0 : ℝ)) := by
  refine integrableOn_weight_mul_of_bound hs (by fun_prop) (M ^ j) ?_
  intro t ht
  simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs] using
    pow_le_pow_left₀ (abs_nonneg (u t)) (hM t ht) j

theorem integral_laplaceWeight {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi (0 : ℝ), laplaceWeight s t = 1 / (s - 1) := by
  have hneg : (-(s - 1)).re < 0 := by simpa [Complex.sub_re, sub_neg] using hs
  unfold laplaceWeight
  rw [integral_exp_mul_complex_Ioi hneg]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]

theorem elementaryTransform_eq {ρ z : ℂ} {μ : ℝ} (ha : ρ + z ≠ 0)
    (hρ : 1 - ρ ≠ 0) (hz : z ^ 2 - 1 ≠ 0) :
    elementaryTransform ρ μ z =
      (1 / (z ^ 2 - 1) -
        (1 + z) * Complex.exp (-(ρ + z) * μ) / ((1 - ρ) * (z ^ 2 - 1))) / (ρ + z) := by
  unfold elementaryTransform
  rw [integral_exp_mul_complex (neg_ne_zero.mpr ha)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring

/-- The finite identity (5) in the initial region. The input identity is the
normalized nonlinear Laplace equation (4). -/
theorem gapTransform_eq_finite_expansion {ρ z : ℂ} {μ : ℝ} {u : ℝ → ℝ}
    (hu : Measurable u) (M : ℝ) (hM : ∀ t > 0, |u t| ≤ M)
    (hs : 1 < (z ^ 2).re) (ha : ρ + z ≠ 0) (hρ : 1 - ρ ≠ 0) (J : ℕ)
    (hEq : (∫ t in Ioi (0 : ℝ), laplaceWeight (z ^ 2) t * Complex.exp (-(ρ + z) * u t)) =
      (1 + z) * Complex.exp (-(ρ + z) * μ) / ((1 - ρ) * (z ^ 2 - 1))) :
    gapTransform u 1 (z ^ 2) =
      elementaryTransform ρ μ z +
        (∑ j ∈ Finset.Icc 2 J, gapTaylorWeight (ρ + z) j * gapTransform u j (z ^ 2)) +
        gapTaylorRemainder u J (z ^ 2) (ρ + z) := by
  let a := ρ + z
  let s := z ^ 2
  let w := laplaceWeight s
  let g := fun t : ℝ ↦ Complex.exp (-a * u t)
  let T := Finset.Icc 2 J
  let f := fun j (t : ℝ) ↦ w t * (u t : ℂ) ^ j
  let ν := volume.restrict (Ioi (0 : ℝ))
  have hz : s - 1 ≠ 0 := by
    intro he
    have he' : s = 1 := sub_eq_zero.mp he
    change 1 < s.re at hs
    simp [he'] at hs
  have hw : Integrable w ν := by
    change IntegrableOn (laplaceWeight (z ^ 2)) (Ioi (0 : ℝ))
    simpa using integrableOn_gapTransform hs hu M hM 0
  have hg : Integrable (fun t ↦ w t * g t) ν := by
    apply integrableOn_weight_mul_of_bound hs (by dsimp [g]; fun_prop) (Real.exp (‖a‖ * M))
    intro t ht
    rw [show ‖g t‖ = Real.exp ((-a) * (u t : ℂ)).re by simp [g, Complex.norm_exp]]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ ‖(-a) * (u t : ℂ)‖ := Complex.re_le_norm _
      _ = ‖a‖ * |u t| := by simp [Real.norm_eq_abs]
      _ ≤ ‖a‖ * M := mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _)
  have hf (j : ℕ) : Integrable (f j) ν := integrableOn_gapTransform hs hu M hM j
  have hsum (j : ℕ) : Integrable (fun t ↦ (a * gapTaylorWeight a j) * f j t) ν :=
    (hf j).const_mul _
  have hr : gapTaylorRemainder u J s a =
      ((∫ t, w t * g t ∂ν) - (∫ t, w t ∂ν) + a * gapTransform u 1 s -
        a * ∑ j ∈ T, gapTaylorWeight a j * gapTransform u j s) / a := by
    have hid (t : ℝ) : w t * (g t - 1 + a * u t -
        a * ∑ j ∈ T, gapTaylorWeight a j * (u t : ℂ) ^ j) =
        (w t * g t - w t + a * f 1 t) - ∑ j ∈ T, (a * gapTaylorWeight a j) * f j t := by
      have hT : w t * (a * ∑ j ∈ T, gapTaylorWeight a j * (u t : ℂ) ^ j) =
          ∑ j ∈ T, (a * gapTaylorWeight a j) * f j t := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [f]
        ring
      rw [mul_sub, hT]
      simp only [f, pow_one]
      ring
    unfold gapTaylorRemainder
    change (∫ t, (w t * (g t - 1 + a * u t -
      a * ∑ j ∈ T, gapTaylorWeight a j * (u t : ℂ) ^ j)) / a ∂ν) = _
    simp_rw [hid]
    rw [integral_div]
    have hfirst : Integrable (fun t ↦ w t * g t - w t + a * f 1 t) ν :=
      (hg.sub hw).add ((hf 1).const_mul _)
    have hsecond : Integrable (fun t ↦ ∑ j ∈ T, (a * gapTaylorWeight a j) * f j t) ν :=
      integrable_finsetSum _ (fun j _ ↦ hsum j)
    have hgsub : Integrable (fun t ↦ w t * g t - w t) ν := hg.sub hw
    have hf1 : Integrable (fun t ↦ a * f 1 t) ν := (hf 1).const_mul _
    rw [integral_sub hfirst hsecond, integral_add hgsub hf1, integral_sub hg hw,
      integral_const_mul, integral_finsetSum T (fun j _ ↦ hsum j), Finset.mul_sum]
    simp only [integral_const_mul, mul_assoc]
    rfl
  have hE : (∫ t, w t * g t ∂ν) =
      (1 + z) * Complex.exp (-a * μ) / ((1 - ρ) * (s - 1)) := hEq
  have hW : (∫ t, w t ∂ν) = 1 / (s - 1) := integral_laplaceWeight hs
  have ha' : a ≠ 0 := ha
  have hR : elementaryTransform ρ μ z =
      (1 / (s - 1) - (1 + z) * Complex.exp (-a * μ) / ((1 - ρ) * (s - 1))) / a :=
    elementaryTransform_eq ha hρ hz
  rw [hr, hR, hE, hW]
  field_simp [ha']
  ring

end AmericanPut
