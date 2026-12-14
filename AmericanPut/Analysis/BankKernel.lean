import AmericanPut.Analysis.Laplace
import AmericanPut.Analysis.QuadrantContinuation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The kernels of the two banks

The shift index `s` is one less than the convolution order. The two banks use
`ω = I` and `ω = -I` respectively.
-/

open Complex Set

namespace AmericanPut

/-- The coefficient multiplying the delayed convolution on either bank of the cut. -/
noncomputable def bankKernel (ρ ω : ℂ) (s : ℕ) (x : ℝ) : ℂ :=
  if s = 0 then 0 else gapTaylorWeight (ρ + ω * (Real.sqrt x : ℂ)) (s + 1)

@[simp] theorem bankKernel_zero (ρ ω : ℂ) (x : ℝ) : bankKernel ρ ω 0 x = 0 := by
  simp [bankKernel]

theorem continuous_bankKernel (ρ ω : ℂ) (s : ℕ) : Continuous (bankKernel ρ ω s) := by
  by_cases hs : s = 0
  · subst s
    change Continuous (fun _ : ℝ ↦ (0 : ℂ))
    exact continuous_const
  · have heq : bankKernel ρ ω s =
        fun x ↦ gapTaylorWeight (ρ + ω * (Real.sqrt x : ℂ)) (s + 1) := by
      ext x
      exact ite_eq_right hs
    rw [heq]
    unfold gapTaylorWeight
    fun_prop

/-- The shifted bank kernels extend holomorphically, with a continuous trace on the closed
quadrant. The nonzero term has positive shift, so its square root is away from the slit. -/
theorem hasQuadrantContinuation_bankKernel (ρ ω : ℂ) (s n : ℕ) (hsn : s ≤ n) :
    HasQuadrantContinuation (fun y ↦ bankKernel ρ ω s (y + n)) := by
  by_cases hs : s = 0
  · subst s
    change HasQuadrantContinuation (0 : ℝ → ℂ)
    exact HasQuadrantContinuation.zero
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr ((Nat.pos_of_ne_zero hs).trans_le hsn)
    let F : ℂ → ℂ := fun z ↦ gapTaylorWeight (ρ + ω * ((z + n) ^ (1 / 2 : ℂ))) (s + 1)
    have hslit (z : ℂ) (hz : 0 ≤ z.re) : z + (n : ℂ) ∈ slitPlane := by
      rw [mem_slitPlane_iff, add_re, natCast_re]
      exact Or.inl (add_pos_of_nonneg_of_pos hz hn)
    refine ⟨F, ?_, ?_, ?_⟩
    · have ha : AnalyticOnNhd ℂ (fun z : ℂ ↦ ((z + (n : ℂ)) ^ (1 / 2 : ℂ)))
          upperRightQuadrant :=
        (analyticOnNhd_id.add analyticOnNhd_const).cpow analyticOnNhd_const
          (fun z hz ↦ hslit z hz.1.le)
      unfold F gapTaylorWeight
      have ha' : AnalyticOnNhd ℂ (fun z : ℂ ↦ ρ + ω * ((z + (n : ℂ)) ^ (1 / 2 : ℂ)))
          upperRightQuadrant := analyticOnNhd_const.add (analyticOnNhd_const.mul ha)
      exact (analyticOnNhd_const.mul (ha'.pow _)).div_const
    · have hc : ContinuousOn (fun z : ℂ ↦ ((z + (n : ℂ)) ^ (1 / 2 : ℂ)))
          closedUpperRightQuadrant :=
        (continuous_id.add continuous_const).continuousOn.cpow_const (fun z hz ↦ hslit z hz.1)
      unfold F gapTaylorWeight
      have hc' : ContinuousOn (fun z : ℂ ↦ ρ + ω * ((z + (n : ℂ)) ^ (1 / 2 : ℂ)))
          closedUpperRightQuadrant := continuousOn_const.add (continuousOn_const.mul hc)
      exact (continuousOn_const.mul (hc'.pow _)).div_const _
    · intro x hx
      have hxnat : 0 ≤ x + (n : ℝ) := add_nonneg hx hn.le
      dsimp only [F, bankKernel]
      rw [ite_eq_right hs, Real.sqrt_eq_rpow, ofReal_cpow hxnat]
      simp

end AmericanPut
