import AmericanPut.Analysis.HalfPowerExpansion
import AmericanPut.Formal.KernelTransport

/-!
# Formal cut coefficients and normalized sectors

An index in this file is the Laplace index of a half-power monomial. Replacing
convolution by the Beta coefficient rule and multiplication by a Taylor kernel by
ordinary series multiplication gives the algebraic form of the cut recursion.
-/

open Finset PowerSeries
open scoped PowerSeries

namespace AmericanPut.Formal

/-- Shift coefficient of the formal convolution of `s + 1` copies of `U`. -/
noncomputable def betaShiftConvolutionPower (U : ℕ → ℂ⟦X⟧) : ℕ → ℕ → ℂ⟦X⟧
  | 0 => U
  | s + 1 => fun n ↦ ∑ ij ∈ antidiagonal n, betaConvolution (U ij.1)
    (betaShiftConvolutionPower U s ij.2)

theorem shiftConvolutionPower_hasHalfPowerExpansion {f : ℕ → ℝ → ℂ} {U : ℕ → ℂ⟦X⟧} {r : ℝ}
    (hU : ∀ n, HasHalfPowerExpansion (f n) (U n) r) (s n : ℕ) :
    HasHalfPowerExpansion (AmericanPut.shiftConvolutionPower f s n) (betaShiftConvolutionPower U s n) r := by
  induction s generalizing n with
  | zero => exact hU n
  | succ s ih =>
    simp only [AmericanPut.shiftConvolutionPower, betaShiftConvolutionPower]
    refine HasHalfPowerExpansion.finset_sum _ fun ij _ ↦ ?_
    exact (hU ij.1).rayConvolution (ih ij.2)

private theorem coeff_zero_betaShiftConvolutionPower (U : ℕ → ℂ⟦X⟧)
    (hU : ∀ n, coeff 0 (U n) = 0) (s n : ℕ) : coeff 0 (betaShiftConvolutionPower U s n) = 0 := by
  cases s with
  | zero => exact hU n
  | succ s =>
    simp only [betaShiftConvolutionPower, map_sum, betaConvolution, coeff_mk,
      show antidiagonal 0 = {(0, 0)} by rfl, sum_singleton]
    refine sum_eq_zero fun ij _ ↦ ?_
    change betaWeight 0 0 * (coeff 0 (U ij.1) * _) = 0
    rw [hU, zero_mul, mul_zero]

theorem formalLaplace_betaShiftConvolutionPower (U : ℕ → ℂ⟦X⟧)
    (hU : ∀ n, coeff 0 (U n) = 0) (s n : ℕ) :
    formalLaplace (betaShiftConvolutionPower U s n) =
      coeff n (mk (fun m ↦ formalLaplace (U m)) ^ (s + 1)) := by
  induction s generalizing n with
  | zero => simp [betaShiftConvolutionPower, coeff_mk]
  | succ s ih =>
    rw [betaShiftConvolutionPower, pow_succ', coeff_mul, map_sum]
    refine sum_congr rfl fun ij _ ↦ ?_
    rw [formalLaplace_betaConvolution _ _ (hU ij.1)
      (coeff_zero_betaShiftConvolutionPower U hU s ij.2), ih, coeff_mk]

/-- The Beta coefficient form of the nonlinear terms at shift `n`. -/
noncomputable def betaSectorSum (kernel : ℕ → ℕ → ℕ → ℂ) (U : ℕ → ℂ⟦X⟧) (n : ℕ) : ℂ⟦X⟧ :=
  ∑ j ∈ Icc 2 (n + 1), evenKernel (kernel n j) * betaShiftConvolutionPower U (j - 1) (n + 1 - j)

private theorem formalLaplace_betaSectorSum (c : ℂ) (kernel : ℕ → ℕ → ℕ → ℂ)
    (U b : ℕ → ℂ⟦X⟧) (hU : ∀ n, coeff 0 (U n) = 0) (n : ℕ)
    (hB : ∀ i < n, formalLaplace (U i) = (C c * X ^ 3) ^ (i + 1) * b i) :
    formalLaplace (betaSectorSum kernel U n) = (C c * X ^ 3) ^ (n + 1) *
      ∑ j ∈ Icc 2 (n + 1), kernelAction (3 * (n + 1)) (kernel n j) (Arithmetic.coeffAt b n j) := by
  rw [betaSectorSum, map_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hbounds := mem_Icc.mp hj
  let T := betaShiftConvolutionPower U (j - 1) (n + 1 - j)
  let a := Arithmetic.coeffAt b n j
  have hT : formalLaplace T = (C c * X ^ 3) ^ (n + 1) * a := by
    rw [formalLaplace_betaShiftConvolutionPower U hU, show j - 1 + 1 = j by omega]
    change Arithmetic.coeffAt (fun m ↦ formalLaplace (U m)) n j = _
    rw [Arithmetic.coeffAt_congr n j (b := fun m ↦ (C c * X ^ 3) ^ (m + 1) * b m)
      (fun m hm ↦ hB m (by omega)), coeffAt_sector_weights _ _ hbounds.2]
  have hscale (f : ℂ⟦X⟧) : (C c * X ^ 3) ^ (n + 1) * f =
      C (c ^ (n + 1)) * X ^ (3 * (n + 1)) * f := by
    rw [mul_pow, map_pow, pow_mul]
  change formalLaplace (evenKernel (kernel n j) * T) =
    (C c * X ^ 3) ^ (n + 1) * kernelAction (3 * (n + 1)) (kernel n j) a
  rw [← formalBorel_formalLaplace T (coeff_zero_betaShiftConvolutionPower U hU _ _),
    hT, hscale a, formalLaplace_evenKernel_mul_formalBorel_weighted _ _ (by omega),
    hscale (kernelAction (3 * (n + 1)) (kernel n j) a)]

/-- The verified Beta recursion for the upper sectors gives the normalized upper recurrence
after restoring the common weight `(c h³)^(n+1)`. -/
theorem formalLaplace_upperSector_of_betaRecurrence (c : ℂ) (base : ℂ⟦X⟧)
    (kernel : ℕ → ℕ → ℕ → ℂ) (U : ℕ → ℂ⟦X⟧)
    (hU₀ : formalLaplace (U 0) = C c * X ^ 3 * base) (hU : ∀ n, coeff 0 (U n) = 0)
    (hRec : ∀ n > 0, U n = betaSectorSum kernel U n) (n : ℕ) :
    formalLaplace (U n) = (C c * X ^ 3) ^ (n + 1) * upperSector base kernel n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [Nat.zero_add, pow_one, upperSector_zero] using hU₀
    rw [hRec n hn, formalLaplace_betaSectorSum c kernel U (upperSector base kernel) hU n ih,
      upperSector_eq hn]

/-- Both recursions of (11) in the Beta coefficient model imply the normalized difference
sectors used in the arithmetic obstruction. -/
theorem formalLaplace_differenceSector_of_betaRecurrences (c : ℂ) (base : ℂ⟦X⟧)
    (upper difference : ℕ → ℕ → ℕ → ℂ) (U W : ℕ → ℂ⟦X⟧)
    (hU₀ : formalLaplace (U 0) = C c * X ^ 3 * base)
    (hW₀ : formalLaplace (W 0) = C c * X ^ 3 * base) (hU : ∀ n, coeff 0 (U n) = 0)
    (hRecU : ∀ n > 0, U n = betaSectorSum upper U n)
    (hRecW : ∀ n > 0, W n = betaSectorSum difference U n) (n : ℕ) :
    formalLaplace (W n) = (C c * X ^ 3) ^ (n + 1) * differenceSector base upper difference n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [differenceSector, Nat.zero_add, pow_one, ite_true] using hW₀
  rw [hRecW n hn, formalLaplace_betaSectorSum c difference U (upperSector base upper) hU n
    (fun i _ ↦ formalLaplace_upperSector_of_betaRecurrence c base upper U hU₀ hU hRecU i),
    differenceSector, ite_eq_right hn.ne']

end AmericanPut.Formal
