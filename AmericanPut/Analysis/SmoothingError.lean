import AmericanPut.Analysis.MomentKernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Taylor

/-!
# Error from replacing a function by its smoothed value

The moments reproduce the polynomial part of a Taylor approximation.
-/

namespace AmericanPut

open Complex Function MeasureTheory Metric Set

private theorem integrable_momentKernel_monomial (q j : ℕ) :
    Integrable (fun v : ℝ ↦ (momentKernel q v : ℂ) * (v : ℂ) ^ j) := by
  have hc : Continuous (fun v : ℝ ↦ (momentKernel q v : ℂ) * (v : ℂ) ^ j) :=
    (continuous_ofReal.comp (contDiff_momentKernel q (n := ⊤)).continuous).mul
      (continuous_ofReal.pow j)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (1 / 2))
  intro v hv
  by_contra hn
  have hz : momentKernel q v = 0 :=
    notMem_support.mp (fun hv' ↦ hn (momentKernel_support q hv'))
  exact (mem_support.mp hv) (by simp [hz])

private theorem integral_momentKernel_monomial (q j : ℕ) :
    (∫ v : ℝ, (momentKernel q v : ℂ) * (v : ℂ) ^ j) =
      (kernelMoment (momentKernel q) j : ℂ) := by
  unfold kernelMoment
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with v
  simp [mul_comm]

/-- The signed kernel integrates a polynomial of degree at most `q`
to its constant coefficient. -/
theorem integral_momentKernel_polynomial (q : ℕ) (c : ℕ → ℂ) :
    (∫ v : ℝ, (momentKernel q v : ℂ) * ∑ j ∈ Finset.range (q + 1), c j * (v : ℂ) ^ j) = c 0 := by
  have he (v : ℝ) : (momentKernel q v : ℂ) * ∑ j ∈ Finset.range (q + 1), c j * (v : ℂ) ^ j =
      ∑ j ∈ Finset.range (q + 1), c j * ((momentKernel q v : ℂ) * (v : ℂ) ^ j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_momentKernel_monomial]
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro j hj hne
      rw [kernelMoment_momentKernel_pos (Nat.pos_of_ne_zero hne)
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), ofReal_zero, mul_zero]
  · intro j _
    exact (integrable_momentKernel_monomial q j).const_mul (c j)

/-- An error bound on the support gives the corresponding smoothed bound. -/
theorem norm_integral_momentKernel_sub_le (q : ℕ) (c : ℕ → ℂ) {f : ℝ → ℂ}
    (hf : Measurable f) {K : ℝ}
    (hbound : ∀ v ∈ closedBall (0 : ℝ) (1 / 2),
      ‖f v - ∑ j ∈ Finset.range (q + 1), c j * (v : ℂ) ^ j‖ ≤ K) :
    ‖(∫ v : ℝ, (momentKernel q v : ℂ) * f v) - c 0‖ ≤
      (∫ v : ℝ, |momentKernel q v|) * K := by
  let P := fun v : ℝ ↦ ∑ j ∈ Finset.range (q + 1), c j * (v : ℂ) ^ j
  let η := momentKernel q
  have hη : Integrable η :=
    (contDiff_momentKernel q (n := ⊤)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_momentKernel q)
  have hP : Integrable (fun v : ℝ ↦ (η v : ℂ) * P v) := by
    have he (v : ℝ) : (η v : ℂ) * P v = ∑ j ∈ Finset.range (q + 1),
        c j * ((η v : ℂ) * (v : ℂ) ^ j) := by
      dsimp only [P]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [he]
    exact integrable_finsetSum _ (fun j _ ↦ (integrable_momentKernel_monomial q j).const_mul _)
  have hpt (v : ℝ) : ‖(η v : ℂ) * (f v - P v)‖ ≤ |η v| * K := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    by_cases hv : v ∈ closedBall (0 : ℝ) (1 / 2)
    · exact mul_le_mul_of_nonneg_left (hbound v hv) (abs_nonneg _)
    · have hz : η v = 0 := notMem_support.mp (fun hv' ↦ hv (momentKernel_support q hv'))
      simp [hz]
  have hD : Integrable (fun v : ℝ ↦ (η v : ℂ) * (f v - P v)) := by
    apply (hη.norm.mul_const K).mono'
    · have hPm : Measurable P := by dsimp [P]; fun_prop
      exact ((continuous_ofReal.comp (contDiff_momentKernel q (n := ⊤)).continuous).measurable.mul
        (hf.sub hPm)).aestronglyMeasurable
    · simpa [Real.norm_eq_abs] using Filter.Eventually.of_forall hpt
  have hF : Integrable (fun v : ℝ ↦ (η v : ℂ) * f v) := by
    convert hD.add hP using 1
    funext v
    change _ = (η v : ℂ) * (f v - P v) + (η v : ℂ) * P v
    ring
  rw [← integral_momentKernel_polynomial q c, ← integral_sub hF hP]
  simp_rw [← mul_sub]
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hη.abs.mul_const K) (Filter.Eventually.of_forall hpt)

end AmericanPut
