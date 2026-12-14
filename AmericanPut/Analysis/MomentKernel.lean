import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp

/-!
# Signed smoothing kernels with vanishing moments

Compressing a normalized bump by a factor of two multiplies its `k`th moment by `2⁻ᵏ`.
A linear combination with the original bump cancels the next moment while preserving
mass, prior cancellations, smoothness and the support bound.
-/

open Function MeasureTheory Metric Set

namespace AmericanPut

private noncomputable def smoothingBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The `k`th moment of a real-valued kernel. -/
noncomputable def kernelMoment (η : ℝ → ℝ) (k : ℕ) : ℝ := ∫ x : ℝ, x ^ k * η x

/-- Dilation that compresses the real axis by a factor of two and preserves mass. -/
private noncomputable def compressKernel (η : ℝ → ℝ) (x : ℝ) : ℝ := 2 * η (2 * x)

/-- Smooth signed kernel with its first `q` positive moments zero. -/
noncomputable def momentKernel : ℕ → ℝ → ℝ
  | 0 => smoothingBump.normed volume
  | q + 1 => fun x ↦ ((2 : ℝ) ^ (q + 1) * compressKernel (momentKernel q) x -
      momentKernel q x) / ((2 : ℝ) ^ (q + 1) - 1)

/-- All the kernels have support in the same compact subset of `(-1, 1)`. -/
theorem momentKernel_support (q : ℕ) : support (momentKernel q) ⊆ closedBall 0 (1 / 2) := by
  induction q with
  | zero =>
    change support (smoothingBump.normed volume) ⊆ _
    rw [smoothingBump.support_normed_eq]
    exact ball_subset_closedBall
  | succ q ih =>
    refine fun x hx ↦ by_contra fun hx' ↦ ?_
    have hnorm : 1 / 2 < |x| := by
      simpa only [mem_closedBall, Real.dist_eq, sub_zero, not_le] using hx'
    have hnorm2 : 1 / 2 < |2 * x| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hz : momentKernel q x = 0 := notMem_support.mp (fun hz ↦ hx' (ih hz))
    have hz2 : momentKernel q (2 * x) = 0 := notMem_support.mp (fun hz ↦
      (not_le.mpr hnorm2) (by simpa only [mem_closedBall, Real.dist_eq, sub_zero] using ih hz))
    exact hx (by simp [momentKernel, compressKernel, hz, hz2])

theorem hasCompactSupport_momentKernel (q : ℕ) : HasCompactSupport (momentKernel q) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (momentKernel_support q)

/-- The kernel is smooth to every order. -/
theorem contDiff_momentKernel (q : ℕ) {n : ℕ∞} : ContDiff ℝ n (momentKernel q) := by
  induction q with
  | zero => exact smoothingBump.contDiff_normed
  | succ q ih =>
    have hscale : ContDiff ℝ n (fun x : ℝ ↦ 2 * x) := contDiff_const.mul contDiff_id
    have hcomp : ContDiff ℝ n (compressKernel (momentKernel q)) :=
      contDiff_const.mul (ih.comp hscale)
    exact ((contDiff_const.mul hcomp).sub ih).div_const _

private theorem kernelMoment_compress (η : ℝ → ℝ) (k : ℕ) :
    kernelMoment (compressKernel η) k = ((2 : ℝ) ^ k)⁻¹ * kernelMoment η k := by
  have hchange := Measure.integral_comp_mul_left (fun x : ℝ ↦ x ^ k * η x) 2
  have hh : |(2 : ℝ)⁻¹| = (2 : ℝ)⁻¹ := abs_of_nonneg (by norm_num)
  rw [hh, smul_eq_mul] at hchange
  have hinv : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    kernelMoment (compressKernel η) k =
        ∫ x : ℝ, (((2 : ℝ) ^ k)⁻¹ * 2) * ((2 * x) ^ k * η (2 * x)) := by
      unfold kernelMoment compressKernel
      apply integral_congr_ae
      filter_upwards with x
      field_simp
      rw [mul_pow]
      ring
    _ = ((2 : ℝ) ^ k)⁻¹ * kernelMoment η k := by
      rw [integral_const_mul]
      change _ * (∫ x, (fun y : ℝ ↦ y ^ k * η y) (2 * x)) = _
      rw [hchange, kernelMoment]
      ring

private theorem kernelMoment_momentKernel_succ (q k : ℕ) :
    kernelMoment (momentKernel (q + 1)) k =
      (((2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ k)⁻¹ - 1) / ((2 : ℝ) ^ (q + 1) - 1)) *
        kernelMoment (momentKernel q) k := by
  have hi : Integrable (fun x : ℝ ↦ x ^ k * momentKernel q x) := by
    apply ((continuous_id.pow k).mul (contDiff_momentKernel q (n := 0)).continuous).integrable_of_hasCompactSupport
    exact (hasCompactSupport_momentKernel q).mul_left
  have hic : Integrable (fun x : ℝ ↦ x ^ k * compressKernel (momentKernel q) x) := by
    have h₀ := hi.comp_mul_left' (show (2 : ℝ) ≠ 0 by norm_num)
    have hp : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    refine (h₀.const_mul (((2 : ℝ) ^ k)⁻¹ * 2)).congr ?_
    filter_upwards with x
    unfold compressKernel
    field_simp
    rw [mul_pow]
    ring
  have hiscaled : Integrable (fun x : ℝ ↦ (2 : ℝ) ^ (q + 1) *
      (x ^ k * compressKernel (momentKernel q) x)) := hic.const_mul _
  calc
    kernelMoment (momentKernel (q + 1)) k =
        ∫ x : ℝ, ((2 : ℝ) ^ (q + 1) * (x ^ k * compressKernel (momentKernel q) x) -
          x ^ k * momentKernel q x) / ((2 : ℝ) ^ (q + 1) - 1) := by
      unfold kernelMoment
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [momentKernel]
      rw [← mul_div_assoc]
      congr 1
      ring
    _ = _ := by
      rw [integral_div, integral_sub hiscaled hi, integral_const_mul]
      change (_ * kernelMoment (compressKernel (momentKernel q)) k -
        kernelMoment (momentKernel q) k) / _ = _
      rw [kernelMoment_compress]
      ring

@[simp] theorem kernelMoment_momentKernel_zero (q : ℕ) : kernelMoment (momentKernel q) 0 = 1 := by
  induction q with
  | zero =>
    simp only [kernelMoment, momentKernel, pow_zero, one_mul]
    exact smoothingBump.integral_normed
  | succ q ih =>
    rw [kernelMoment_momentKernel_succ, ih]
    simp only [pow_zero, inv_one, mul_one]
    apply div_self
    have hpow : (1 : ℝ) < (2 : ℝ) ^ (q + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
    exact sub_ne_zero.mpr hpow.ne'

/-- Every moment from `1` through `q` vanishes. -/
theorem kernelMoment_momentKernel_pos {q k : ℕ} (hk : 0 < k) (hkq : k ≤ q) :
    kernelMoment (momentKernel q) k = 0 := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [kernelMoment_momentKernel_succ]
    by_cases hk' : k ≤ q
    · rw [ih hk', mul_zero]
    · have hkeq : k = q + 1 := by omega
      subst k
      simp [pow_ne_zero _ (show (2 : ℝ) ≠ 0 by norm_num)]

end AmericanPut
