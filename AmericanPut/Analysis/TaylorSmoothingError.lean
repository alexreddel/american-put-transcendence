import AmericanPut.Analysis.SmoothingError

/-!
# Taylor estimate for removing the smoothing

Taylor's integral remainder works on either side of the center. The same bound
therefore holds on the full symmetric support of the signed kernel.
-/

open Complex MeasureTheory Metric Set
open scoped BigOperators Interval

namespace AmericanPut

private theorem norm_taylor_shift_remainder {f : ℝ → ℂ} {q : ℕ} {t h B v : ℝ}
    (hh : 0 < h) (hv : |v| ≤ 1)
    (hf : ∀ x ∈ Icc (t - h) (t + h), ContDiffAt ℝ (q + 1 : ℕ) f x)
    (hB : ∀ x ∈ Icc (t - h) (t + h), ‖iteratedDeriv (q + 1) f x‖ ≤ B) :
    ‖f (t + h * v) - ∑ k ∈ Finset.range (q + 1),
      (((h : ℂ) ^ k / (k.factorial : ℂ)) * iteratedDeriv k f t) * (v : ℂ) ^ k‖ ≤
      B * h ^ (q + 1) / (q.factorial : ℝ) := by
  let T := Icc (t - h) (t + h)
  have htT : t ∈ T := ⟨by linarith, by linarith⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t htT)
  by_cases hv0 : v = 0
  · subst v
    have hz : (∑ k ∈ Finset.range (q + 1),
        (((h : ℂ) ^ k / (k.factorial : ℂ)) * iteratedDeriv k f t) * (0 : ℂ) ^ k) = f t := by
      rw [Finset.sum_eq_single_of_mem 0 (by simp)]
      · simp
      · intro k _ hk
        simp [zero_pow hk]
    simpa [hz] using (show 0 ≤ B * h ^ (q + 1) / (q.factorial : ℝ) from by positivity)
  let x := t + h * v
  have hxT : x ∈ T := by
    have hv' := abs_le.mp hv
    have hlo := mul_le_mul_of_nonneg_left hv'.1 hh.le
    have hhi := mul_le_mul_of_nonneg_left hv'.2 hh.le
    exact ⟨by dsimp [T, x]; linarith, by dsimp [T, x]; linarith⟩
  have htx : t ≠ x := by
    intro heq
    dsimp [x] at heq
    have hz : h * v = 0 := by linarith
    exact hv0 ((mul_eq_zero.mp hz).resolve_left hh.ne')
  have hsub : uIcc t x ⊆ T := by
    have heq : uIcc (t - h) (t + h) = T := uIcc_of_le (by linarith)
    rw [← heq] at htT hxT ⊢
    exact uIcc_subset_uIcc htT hxT
  have hsu : UniqueDiffOn ℝ (uIcc t x) := uniqueDiffOn_uIcc htx
  have hTaylor : taylorWithinEval f q (uIcc t x) t x =
      ∑ k ∈ Finset.range (q + 1),
        (((h : ℂ) ^ k / (k.factorial : ℂ)) * iteratedDeriv k f t) * (v : ℂ) ^ k := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : (k : WithTop ℕ∞) ≤ (q + 1 : ℕ) := by exact_mod_cast (Finset.mem_range.mp hk).le
    rw [iteratedDerivWithin_eq_iteratedDeriv hsu ((hf t htT).of_le hk') left_mem_uIcc, real_smul]
    have he : x - t = h * v := by dsimp [x]; ring
    rw [he, ofReal_mul, ofReal_inv, ofReal_pow, ofReal_natCast, ofReal_mul, mul_pow]
    ring
  change ‖f x - _‖ ≤ _
  rw [← hTaylor, taylor_integral_remainder (fun y hy ↦ (hf y (hsub hy)).contDiffWithinAt)]
  have hcoord : |x - t| ≤ h := by
    dsimp [x]
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hh]
    exact mul_le_of_le_one_right hh.le hv
  calc
    _ ≤ (h ^ q / (q.factorial : ℝ) * B) * |x - t| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      have hy' : y ∈ uIcc t x := uIoc_subset_uIcc hy
      have hyx : |x - y| ≤ |x - t| := by
        rcases le_total t x with h | h
        · rw [uIcc_of_le h] at hy'
          rw [abs_of_nonneg (sub_nonneg.mpr hy'.2), abs_of_nonneg (sub_nonneg.mpr h)]
          linarith [hy'.1]
        · rw [uIcc_of_ge h] at hy'
          rw [abs_of_nonpos (sub_nonpos.mpr hy'.1), abs_of_nonpos (sub_nonpos.mpr h)]
          linarith [hy'.2]
      rw [iteratedDerivWithin_eq_iteratedDeriv hsu (hf y (hsub hy')) hy', norm_smul,
        Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
      gcongr
      · exact hyx.trans hcoord
      · exact hB y (hsub hy')
    _ ≤ (h ^ q / (q.factorial : ℝ) * B) * h :=
      mul_le_mul_of_nonneg_left hcoord (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- Taylor smoothing error on a symmetric time interval, with the derivative bound explicit. -/
theorem norm_smoothed_average_sub_le {f : ℝ → ℂ} (q : ℕ) {t h B : ℝ}
    (hh : 0 < h) (hm : Measurable f)
    (hf : ∀ x ∈ Icc (t - h) (t + h), ContDiffAt ℝ (q + 1 : ℕ) f x)
    (hB : ∀ x ∈ Icc (t - h) (t + h), ‖iteratedDeriv (q + 1) f x‖ ≤ B) :
    ‖(∫ v : ℝ, (momentKernel q v : ℂ) * f (t + h * v)) - f t‖ ≤
      (∫ v : ℝ, |momentKernel q v|) * (B * h ^ (q + 1) / (q.factorial : ℝ)) := by
  let c := fun k : ℕ ↦ ((h : ℂ) ^ k / (k.factorial : ℂ)) * iteratedDeriv k f t
  have hconst : c 0 = f t := by simp [c]
  rw [← hconst]
  apply norm_integral_momentKernel_sub_le q c (hm.comp (by fun_prop))
  intro v hv
  have hv' : |v| ≤ 1 := by
    exact (by simpa [Metric.mem_closedBall, Real.dist_eq] using hv : |v| ≤ 1 / 2).trans (by norm_num)
  exact norm_taylor_shift_remainder hh hv' hf hB

end AmericanPut
