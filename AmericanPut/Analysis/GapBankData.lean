import AmericanPut.Analysis.GlobalJump
import AmericanPut.Analysis.SameBankGluing

/-!
# Bank data from the normalized gap equation

The finite-cut induction gives one global jump. The same-bank Taylor
formulas give the two quadrant continuations of its leading germ.
-/

namespace AmericanPut

open Complex Set
open scoped ComplexConjugate ContDiff

set_option maxHeartbeats 1000000 in
/-- The normalized transform equation, exponential decay, and positive-time
regularity give the two bank identities and the finite-cut estimates used
by the differential-algebraic obstruction. -/
theorem exists_bank_data_of_gap_equation (p : Parameters) {u : ℝ → ℝ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, 0 ≤ u t ∧ u t ≤ M * Real.exp (-t))
    (hEq : SatisfiesGapEquation p u)
    (hreg : ∀ x > 0, ContDiffAt ℝ ∞ (scaledGap u) x)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ x ≥ 1,
      ‖iteratedDeriv n (scaledGap u) x‖ ≤ N * Real.exp x) :
    ∃ Yplus Yminus D : ℝ → ℂ,
      Continuous Yplus ∧ Yplus 0 = 0 ∧
      HasQuadrantContinuation Yplus ∧ HasQuadrantContinuation (fun x ↦ conj (Yminus x)) ∧
      EqOn (fun x ↦ initialJumpPullback p u (Real.sqrt x)) Yplus (Ico 0 1) ∧
      EqOn Yplus Yminus (Iio 1) ∧ (∀ x ≤ 0, Yminus x = 0) ∧ (∀ x ≤ 0, D x = 0) ∧
      (∀ x > 0, D x = Yplus x + jumpOperator (bankKernel (rho p) I) D x) ∧
      (∀ x > 0, D x = Yminus x + jumpOperator (bankKernel (rho p) (-I)) D x) ∧
      ∀ L ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∀ m : ℕ, ∃ C : ℝ, ∀ t ≥ 2,
        ‖iteratedDeriv m (scaledGap u) t - finiteCutIntegral D m L t‖ ≤ C * Real.exp (-δ * t) := by
  obtain ⟨G, hG0, hG⟩ := exists_gapContinuation_finiteCut p humeas hu hM hdecay hEq hreg hderiv
  have hdec (x : ℝ) (hx : 0 < x) : |u x| ≤ M * Real.exp (-x) := by
    rw [abs_of_nonneg (hdecay x hx).1]
    exact (hdecay x hx).2
  have hQ (upper : Bool) :
      HasQuadrantContinuation (if upper then G.sameBankTrace (rho p) upper else
        fun x ↦ conj (G.sameBankTrace (rho p) upper x)) := by
    apply hasQuadrantContinuation_of_local_sameBank upper _
      (fun s ↦ initialJumpPullback p u (Complex.sqrt (gapBankArgument upper s)))
    intro H hH
    have hH' : 0 < H + 1 := by linarith
    have hinv : ∃ C ≥ (0 : ℝ), ∀ t ≥ 2,
        ‖scaledGap u t - finiteCutIntegral G.jump 0 (H + 1) t‖ ≤ C * Real.exp (-(H + 1 / 2) * t) := by
      simpa only [iteratedDeriv_zero, show H + 1 - 1 / 2 = H + 1 / 2 by ring] using
        (hG (H + 1) hH').2 (1 / 2) (by norm_num) 0
    let D := G.taperedJump H hH.le
    obtain ⟨α, BD, MD, B, C, hD, hDi, hD0, hDL, hα, _, _, hMD, hBD, hB, hMB, hC, hDB, herr, htrace⟩ :=
      exists_taperedGlobalJump_data p G hG0 humeas hu hM hH.le hdec hEq (hG (H + 1) hH').1 hinv
    obtain ⟨J, hJ⟩ := exists_nat_gt H
    have hJ₀ : 1 ≤ J := by
      by_contra h
      have hzero : J = 0 := by omega
      simp only [hzero, Nat.cast_zero] at hJ
      linarith
    obtain ⟨hA, hC⟩ := continuedGapSameBankFunction_analytic_continuous p humeas hu J upper
      hM hdec hD hDi hD0 hH'.le hDL hα hMD hBD hB hMB hC hDB herr hJ.le (le_add_of_nonneg_right zero_le_one)
    refine ⟨continuedGapSameBankFunction p u D J upper, hA, hC,
      continuedGapSameBankFunction_eq_initial p humeas hM hdec hD hDi hD0 hH'.le hDL hJ₀ upper, ?_⟩
    intro x hx
    rw [continuedGapSameBankFunction_real p u D J upper hx.1]
    exact htrace J hJ₀ hJ upper ⟨hx.1, hx.2.le⟩
  let Yplus := G.sameBankTrace (rho p) true
  let Yminus := G.sameBankTrace (rho p) false
  have hplusQ : HasQuadrantContinuation Yplus := hQ true
  have hminusQ : HasQuadrantContinuation (fun x ↦ conj (Yminus x)) := hQ false
  have hzero (upper : Bool) (x : ℝ) (hx : x ≤ 0) : G.sameBankTrace (rho p) upper x = 0 :=
    (G.sameBankTrace_eq_jump_of_le_one (rho p) upper (hx.trans zero_le_one)).trans
      (G.jump_eq_zero_of_nonpos hG0 hx)
  have hYc : Continuous Yplus := G.continuous_sameBankTrace (rho p) true hG0
  refine ⟨Yplus, Yminus, G.jump, hYc, hzero true 0 le_rfl, hplusQ, hminusQ, ?_, ?_, hzero false,
    fun x hx ↦ G.jump_eq_zero_of_nonpos hG0 hx, ?_, ?_, ?_⟩
  · intro x hx
    exact ((G.sameBankTrace_eq_jump_of_le_one (rho p) true hx.2.le).trans
      (G.jump_eq_initialJumpPullback p humeas hu hM hdec hEq hx)).symm
  · intro x hx
    exact (G.sameBankTrace_eq_jump_of_le_one (rho p) true (le_of_lt hx)).trans
      (G.sameBankTrace_eq_jump_of_le_one (rho p) false (le_of_lt hx)).symm
  · intro x _
    simp [Yplus, GapContinuation.sameBankTrace]
  · intro x _
    simp [Yminus, GapContinuation.sameBankTrace]
  · intro L hL
    refine ⟨L / 2, by linarith [hL.1], fun m ↦ ?_⟩
    obtain ⟨C, _, hC⟩ := (hG L hL.1).2 (L / 2) (by linarith [hL.1]) m
    exact ⟨C, by simpa only [show L - L / 2 = L / 2 by ring] using hC⟩

end AmericanPut
