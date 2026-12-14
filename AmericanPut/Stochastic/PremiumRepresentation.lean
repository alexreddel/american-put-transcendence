import AmericanPut.Stochastic.GaussianCutoff
import AmericanPut.Stochastic.GaussianLimits
import AmericanPut.Stochastic.GaussianSource

/-! # The early-exercise premium of the canonical stopping put -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory Set
open MathFin.BlackScholes.AmericanPut.Boundary
open MathFin.BlackScholes.AmericanPut.Stopping
open scoped Topology Interval

/-- The normalized Brownian stopping value equals the Gaussian evolution of the
payoff plus the exercise-region source. -/
theorem canonicalPrice_eq_gaussianPremiumPut {k x T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    canonicalPrice k 0 x T = gaussianPremiumPut k (canonicalLogBoundary k 0) x T := by
  let F (t : ℝ) := k * (∫ y in Iic (canonicalLogBoundary k 0 t), adjointPutKernel k x T y t)
  let G (t : ℝ) := ∫ y : ℝ, canonicalPrice k 0 y t * adjointPutKernel k x T y t
  have hP : Continuous (fun z : ℝ × ℝ ↦ canonicalPrice k 0 z.1 z.2) :=
    canonicalPrice_continuous hk.le
  have hbound (y t : ℝ) (_ : 0 ≤ t) : ‖canonicalPrice k 0 y t‖ ≤ 1 := by
    have hb := canonicalPrice_bounds (h := 0) hk.le y t
    exact (Real.norm_of_nonneg ((le_max_right _ _).trans hb.1)).trans_le hb.2
  let a (n : ℕ) := (T / 3) * (1 / ((n : ℝ) + 1))
  let b (n : ℕ) := T - a n
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have halow (n : ℕ) : a n ≤ T / 3 := by
    apply mul_le_of_le_one_right (by positivity)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hb (n : ℕ) : b n < T := sub_lt_self _ (ha n)
  have hab (n : ℕ) : a n ≤ b n := by dsimp [b]; linarith only [halow n, hT]
  have halim : Tendsto a atTop (𝓝 0) := by
    simpa only [a, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T / 3)
  have hblim : Tendsto b atTop (𝓝 T) := by
    simpa only [b, sub_zero] using halim.const_sub T
  have halim' : Tendsto a atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨halim, Eventually.of_forall ha⟩
  have hblim' : Tendsto b atTop (𝓝[<] T) :=
    tendsto_nhdsWithin_iff.mpr ⟨hblim, Eventually.of_forall hb⟩
  have hG := ((adjointPutKernel_tendsto_terminal (k := k) (x := x) hP hbound hT).comp hblim').sub
    ((adjointPutKernel_tendsto_initial (k := k) (x := x) hP hbound hT).comp halim')
  have hF := tendsto_intervalIntegral_subinterval (F := F)
    (canonicalAdjointExerciseSource_intervalIntegrable (x := x) hk hT) hT.le halim hblim
    (Eventually.of_forall fun n ↦ ⟨(ha n).le, (hab n).trans (hb n).le⟩)
    (Eventually.of_forall fun n ↦ ⟨(ha n).le.trans (hab n), (hb n).le⟩)
  have hG' : Tendsto (fun n : ℕ ↦ ∫ t in a n..b n, F t) atTop
      (𝓝 (canonicalPrice k 0 x T - G 0)) := by
    apply hG.congr'
    exact Eventually.of_forall fun n ↦
      canonicalPrice_adjoint_interval (x := x) hk (ha n) (hab n) (hb n)
  have heq := tendsto_nhds_unique hG' hF
  calc
    canonicalPrice k 0 x T = G 0 + ∫ t in (0 : ℝ)..T, F t := by linarith only [heq]
    _ = gaussianPremiumPut k (canonicalLogBoundary k 0) x T := by
      rw [gaussianPremiumPut, show (∫ t in (0 : ℝ)..T, F t) = _ from
        integral_adjointExerciseSource_eq k x T (canonicalLogBoundary k 0)]
      congr 1
      simp only [G, canonicalPrice_initial hk.le, putPayoff, adjointPutKernel, sub_zero]
      simp_rw [mul_left_comm (max _ _), integral_const_mul]

end AmericanPut.Stochastic
