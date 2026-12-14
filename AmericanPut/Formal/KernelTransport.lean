import AmericanPut.Formal.Borel
import AmericanPut.Formal.SectorWeighting

/-!
# Transforming multiplication by a kernel

A Taylor series in the cut variable `x` becomes an even series in the
half-integer coefficient model. The formal Laplace transform takes its
multiplication action to the normalized differential action of the sector
recursion.
-/

namespace AmericanPut.Formal

open Finset PowerSeries
open scoped PowerSeries

/-- The Taylor kernel in the coefficient model where an increase of two indices
corresponds to multiplication by `x`. -/
noncomputable def evenKernel (c : ℕ → ℂ) : ℂ⟦X⟧ :=
  mk fun d ↦ if d % 2 = 0 then c (d / 2) else 0

/-- Scaling the Taylor coefficients scales their even power series. -/
theorem evenKernel_const_mul (a : ℂ) (c : ℕ → ℂ) :
    evenKernel (fun k ↦ a * c k) = C a * evenKernel c := by
  ext k
  simp only [evenKernel, coeff_C_mul, coeff_mk]
  split_ifs <;> simp

private theorem coeff_evenKernel_eq_truncation (c : ℕ → ℂ) {d e : ℕ} (he : e ≤ d) :
    coeff e (evenKernel c) = coeff e (∑ ℓ ∈ range (d + 1), C (c ℓ) * X ^ (2 * ℓ)) := by
  simp only [evenKernel, coeff_mk, map_sum, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [sum_eq_single_of_mem (e / 2) (by rw [mem_range]; omega)]
    · rw [ite_eq_left (by omega), mul_one]
    · intro ℓ _ hℓ
      rw [ite_eq_right (by omega), mul_zero]
  · symm
    apply sum_eq_zero
    intro ℓ _
    rw [ite_eq_right (by omega), mul_zero]

private theorem coeff_evenKernel_mul_eq_truncation (c : ℕ → ℂ) (d : ℕ) (a : ℂ⟦X⟧) :
    coeff d (evenKernel c * a) =
      coeff d ((∑ ℓ ∈ range (d + 1), C (c ℓ) * X ^ (2 * ℓ)) * a) := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [coeff_evenKernel_eq_truncation c (d := d) (e := ij.1)
    (by have := mem_antidiagonal.mp hij; omega)]

private noncomputable def minusDt (f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  C ((1 : ℂ) / 2) * (X ^ 3 * derivative f)

private theorem iterate_minusDt_mul_X_pow (k ℓ : ℕ) (f : ℂ⟦X⟧) :
    (minusDt^[ℓ]) (X ^ k * f) =
      X ^ k * ((normalizedMinusDt k)^[ℓ]) f := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact (X_pow_mul_normalizedMinusDt _ _).symm

private theorem formalLaplace_mul_X_two_mul (a : ℂ⟦X⟧) (ha : coeff 0 a = 0) (ℓ : ℕ) :
    formalLaplace (X ^ (2 * ℓ) * a) = (minusDt^[ℓ]) (formalLaplace a) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Nat.mul_succ, pow_add, mul_comm (X ^ (2 * ℓ)), mul_assoc, Function.iterate_succ_apply']
    have ha' : coeff 0 (X ^ (2 * ℓ) * a) = 0 := by
      rw [coeff_X_pow_mul']
      rcases ℓ with _ | ℓ
      · simpa only [Nat.mul_zero, Nat.zero_le, ite_true, Nat.sub_zero] using ha
      · simp
    rw [formalLaplace_mul_X_sq _ ha', ih]
    rfl

private theorem formalLaplace_C_mul (c : ℂ) (f : ℂ⟦X⟧) :
    formalLaplace (C c * f) = C c * formalLaplace f := by
  ext d
  simp only [coeff_formalLaplace, coeff_C_mul, mul_left_comm]

private theorem formalBorel_C_mul (c : ℂ) (f : ℂ⟦X⟧) :
    formalBorel (C c * f) = C c * formalBorel f := by
  ext d
  simp only [coeff_formalBorel, coeff_C_mul, mul_div_assoc]

/-- With the leading power of `h` factored out, multiplication by any Taylor kernel on the
cut side becomes the operator `kernelAction`, including all higher coefficients. -/
theorem formalLaplace_evenKernel_mul_formalBorel (c : ℕ → ℂ) {k : ℕ} (hk : 0 < k)
    (f : ℂ⟦X⟧) :
    formalLaplace (evenKernel c * formalBorel (X ^ k * f)) = X ^ k * kernelAction k c f := by
  let a := formalBorel (X ^ k * f)
  have ha : coeff 0 a = 0 := by simp [a]
  have hfa : formalLaplace a = X ^ k * f := by
    apply formalLaplace_formalBorel
    simp only [coeff_X_pow_mul', Nat.le_zero, ite_eq_right hk.ne']
  ext d
  change coeff d (formalLaplace (evenKernel c * a)) = _
  calc
    _ = coeff d (formalLaplace ((∑ ℓ ∈ range (d + 1), C (c ℓ) * X ^ (2 * ℓ)) * a)) := by
      rw [coeff_formalLaplace, coeff_formalLaplace, coeff_evenKernel_mul_eq_truncation]
    _ = coeff d (∑ ℓ ∈ range (d + 1), C (c ℓ) *
          (X ^ k * ((normalizedMinusDt k)^[ℓ]) f)) := by
      rw [sum_mul, map_sum]
      congr 1
      refine sum_congr rfl fun ℓ _ ↦ ?_
      rw [mul_assoc, formalLaplace_C_mul, formalLaplace_mul_X_two_mul a ha, hfa,
        iterate_minusDt_mul_X_pow]
    _ = coeff d (X ^ k * kernelAction k c f) := by
      simp only [map_sum, coeff_C_mul, coeff_X_pow_mul', kernelAction, coeff_mk]
      split_ifs with hkd
      · refine (sum_subset (range_mono (by omega) : range (d - k + 1) ⊆ range (d + 1))
          fun ℓ hℓ hnot ↦ ?_).symm
        have hle : d - k + 1 ≤ ℓ := le_of_not_gt fun h ↦ hnot (mem_range.mpr h)
        rw [coeff_iterate_normalizedMinusDt_eq_zero f (by omega), mul_zero]
      · simp

theorem formalLaplace_evenKernel_mul_formalBorel_weighted (c : ℕ → ℂ) (a : ℂ)
    {k : ℕ} (hk : 0 < k) (f : ℂ⟦X⟧) :
    formalLaplace (evenKernel c * formalBorel (C a * X ^ k * f)) =
      C a * X ^ k * kernelAction k c f := by
  rw [mul_assoc, formalBorel_C_mul, mul_left_comm (evenKernel c), formalLaplace_C_mul,
    formalLaplace_evenKernel_mul_formalBorel c hk, ← mul_assoc]

/-- Translation of a cut kernel by `n` changes multiplication by `-x` into
multiplication by `-(x+n)`. Its formal Laplace transform is the raw derivative
at outer index `n`. -/
theorem formalLaplace_shifted_monomial (n j : ℕ) (a : ℂ⟦X⟧)
    (ha : coeff 0 a = 0) :
    formalLaplace ((-(C (n : ℂ) + X ^ 2)) ^ j * a) =
      ((rawSectorDeriv n)^[j]) (formalLaplace a) := by
  have hstep (f : ℂ⟦X⟧) (hf : coeff 0 f = 0) :
      formalLaplace (-(C (n : ℂ) + X ^ 2) * f) = rawSectorDeriv n (formalLaplace f) := by
    rw [show -(C (n : ℂ) + X ^ 2) * f = -(C (n : ℂ) * f) - X ^ 2 * f by ring,
      map_sub, map_neg, formalLaplace_C_mul, formalLaplace_mul_X_sq _ hf]
    simp [rawSectorDeriv]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply', hstep, ih]
    rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff_apply a,
      ha, mul_zero]

end AmericanPut.Formal
