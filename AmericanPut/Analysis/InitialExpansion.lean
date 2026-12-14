import AmericanPut.Analysis.HalfPowerExpansion
import AmericanPut.Analysis.InitialTraces

/-!
# The initial jump sector

The analytic odd pullback of the bank difference gives a convergent half-power
germ. Its first permitted raw coefficient is the derivative in the square-root
variable times `Γ(3/2)`. Nonvanishing of that derivative is sufficient to
normalize the zeroth formal sector.
-/

open PowerSeries Set
open scoped PowerSeries

namespace AmericanPut.Formal

/-- The first two permitted coefficients of the initial jump kernel. -/
theorem initialJump_hasHalfPowerExpansion (p : Parameters) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    ∃ A : ℂ⟦X⟧, ∃ r > 0,
      HasHalfPowerExpansion (fun x ↦ initialJumpPullback p u (Real.sqrt x)) A r ∧
        coeff 2 A = 0 ∧ coeff 3 A = deriv (initialJumpPullback p u) 0 := by
  obtain ⟨A, r, hr, hA, hA₂, hA₃⟩ := HasHalfPowerExpansion.of_analyticAt_sqrt_coefficients
    (analyticAt_initialJumpPullback p hu hM hdecay)
  exact ⟨A, r, hr, hA, by simpa [initialJumpPullback] using hA₂, hA₃⟩

/-- The initial half-power expansion determines the normalized zeroth formal sector. -/
theorem initialJump_normalizedBase (p : Parameters) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hderiv : deriv (initialJumpPullback p u) 0 ≠ 0) :
    ∃ (A base : ℂ⟦X⟧) (r : ℝ), 0 < r ∧
      HasHalfPowerExpansion (fun x ↦ initialJumpPullback p u (Real.sqrt x)) A r ∧
      coeff 0 base = 1 ∧
      formalLaplace A = C (gammaWeight 3 * deriv (initialJumpPullback p u) 0) * X ^ 3 * base := by
  obtain ⟨A, r, hr, hA, hA₂, hA₃⟩ := initialJump_hasHalfPowerExpansion p hu hM hdecay
  let c := gammaWeight 3 * deriv (initialJumpPullback p u) 0
  have hc : c ≠ 0 := mul_ne_zero (gammaWeight_ne_zero (by decide)) hderiv
  let base := mk fun n ↦ coeff (n + 3) (formalLaplace A) / c
  refine ⟨A, base, r, hr, hA, ?_, ?_⟩
  · rw [show coeff 0 base = coeff 3 (formalLaplace A) / c from coeff_mk _ _, coeff_formalLaplace, hA₃]
    exact div_self hc
  · change formalLaplace A = C c * X ^ 3 * base
    rw [mul_assoc]
    ext n
    rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hn
    · rw [show coeff (n - 3) base = coeff (n - 3 + 3) (formalLaplace A) / c from coeff_mk _ _,
        Nat.sub_add_cancel hn, mul_comm, div_mul_cancel₀ _ hc]
    · have hAn : coeff n A = 0 := by
        by_cases he : n = 2
        · simpa only [he] using hA₂
        · exact hA.1 n (by omega)
      simp only [coeff_formalLaplace, hAn, mul_zero]

end AmericanPut.Formal
