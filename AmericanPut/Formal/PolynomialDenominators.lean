import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Clearing polynomial coefficient denominators

A multivariate polynomial over a fraction field has only finitely many
nonzero coefficients. Clearing their denominators preserves a nonzero
polynomial and multiplies it by a single nonzero scalar.
-/

namespace AmericanPut.Formal

open Finset

/-- Clear the denominators of a nonzero multivariate polynomial over a fraction field. -/
theorem clear_polynomial_denominators {ι R L : Type*}
    [CommRing R] [IsDomain R] [Field L] [Algebra R L] [IsFractionRing R L]
    (P : MvPolynomial ι L) (hP : P ≠ 0) :
    ∃ Q : MvPolynomial ι R, ∃ d : R, Q ≠ 0 ∧ d ≠ 0 ∧
      MvPolynomial.map (algebraMap R L) Q = MvPolynomial.C (algebraMap R L d) * P := by
  classical
  let M := nonZeroDivisors R
  let d : M := IsLocalization.commonDenom M P.support P.coeff
  let q (e : ι →₀ ℕ) := if he : e ∈ P.support then
    IsLocalization.integerMultiple M P.support P.coeff ⟨e, he⟩ else 0
  let Q := ∑ e ∈ P.support, MvPolynomial.monomial e (q e)
  have hQcoeff (e : ι →₀ ℕ) : Q.coeff e = q e := by
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases he : e ∈ P.support
    · rw [sum_eq_single_of_mem e he]
      · simp
      · intro e' _ hne
        simp [hne]
    · rw [sum_eq_zero]
      · simp only [q, dite_eq_right he]
      · intro e' he'
        have hne : e' ≠ e := by rintro rfl; exact he he'
        simp [hne]
  have hden : d.val ≠ 0 := nonZeroDivisors.ne_zero d.prop
  have hmap : MvPolynomial.map (algebraMap R L) Q =
      MvPolynomial.C (algebraMap R L d.val) * P := by
    ext e
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, hQcoeff]
    by_cases he : e ∈ P.support
    · simp only [q, dite_eq_left he]
      have h := IsLocalization.map_integerMultiple M P.support P.coeff ⟨e, he⟩
      rw [Submonoid.smul_def, Algebra.smul_def] at h
      exact h
    · simp only [q, dite_eq_right he, map_zero, MvPolynomial.notMem_support_iff.mp he, mul_zero]
  refine ⟨Q, d.val, ?_, hden, hmap⟩
  intro hz
  have hd : algebraMap R L d.val ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective R L).ne hden
  rw [hz, map_zero] at hmap
  exact (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hd) hP) hmap.symm

end AmericanPut.Formal
