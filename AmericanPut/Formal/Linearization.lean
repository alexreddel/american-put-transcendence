import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

/-!
# Coefficientwise linearization of a polynomial identity

Polynomial evaluation is linear modulo the square of the ideal containing
the changes in its arguments. For power series this controls the first
coefficient that can differ.
-/

namespace AmericanPut.Formal

open Finset PowerSeries
open scoped PowerSeries

variable {R : Type*} [CommRing R]

theorem coeff_mul_of_vanishing_below {n : ℕ} {a b : R⟦X⟧}
    (ha : ∀ k < n, coeff k a = 0) :
    coeff n (a * b) = coeff n a * coeff 0 b := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  intro ij hij hne
  have hij' := Finset.mem_antidiagonal.mp hij
  have hlt : ij.1 < n := by
    by_contra! h
    apply hne
    exact Prod.ext (by omega) (by omega)
  rw [ha _ hlt, zero_mul]

private theorem eval₂_coeff_zero {ι : Type*}
    (P : MvPolynomial ι R) (a : ι → R⟦X⟧) :
    coeff 0 (P.eval₂ C a) = P.eval (fun j ↦ coeff 0 (a j)) := by
  rw [coeff_zero_eq_constantCoeff, MvPolynomial.hom_eval₂]
  have h : (constantCoeff (R := R)).comp C = RingHom.id R := by ext; simp
  rw [h]
  rfl

/-- Polynomial evaluation preserves congruence modulo an ideal. -/
theorem eval_sub_mem_ideal {ι : Type*}
    (I : Ideal R) (a b : ι → R) (h : ∀ j, a j - b j ∈ I) (P : MvPolynomial ι R) :
    P.eval a - P.eval b ∈ I := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ =>
    rw [map_add, map_add, show P.eval a + Q.eval a - (P.eval b + Q.eval b) =
      (P.eval a - P.eval b) + (Q.eval a - Q.eval b) by ring]
    exact I.add_mem hP hQ
  | mul_X P j hP =>
    rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X,
      show P.eval a * a j - P.eval b * b j =
        a j * (P.eval a - P.eval b) + P.eval b * (a j - b j) by ring]
    exact I.add_mem (I.mul_mem_left _ hP) (I.mul_mem_left _ (h j))

/-- Partial differentiation preserves membership of polynomial coefficients
in a subring. -/
theorem pderiv_coeff_mem {ι : Type*} (S : Subring R) (P : MvPolynomial ι R)
    (hP : ∀ e, P.coeff e ∈ S) (j : ι) (e : ι →₀ ℕ) :
    (MvPolynomial.pderiv j P).coeff e ∈ S := by
  rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ]
  exact S.mul_mem (hP _) (natCast_mem S _)

/-- Polynomial evaluation changes by its first-order term modulo the
square of the ideal containing the changes in its arguments. -/
theorem eval_linearization_mod_ideal_sq
    {ι : Type*} [Fintype ι] (I : Ideal R) (a b : ι → R) (h : ∀ j, a j - b j ∈ I)
    (P : MvPolynomial ι R) :
    P.eval a - P.eval b - ∑ j : ι, (MvPolynomial.pderiv j P).eval a * (a j - b j) ∈ I ^ 2 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ =>
    simp only [map_add, add_mul, sum_add_distrib]
    convert (I ^ 2).add_mem hP hQ using 1
    ring
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_mul, map_add,
      add_mul, sum_add_distrib]
    have hδ : (∑ j : ι, P.eval a * (MvPolynomial.pderiv j (MvPolynomial.X i)).eval a *
        (a j - b j)) = P.eval a * (a i - b i) := by
      rw [sum_eq_single i]
      · simp
      · intro j _ hne
        simp [MvPolynomial.pderiv_X, Ne.symm hne]
      · simp
    rw [hδ, show (∑ j : ι, (MvPolynomial.pderiv j P).eval a * a i * (a j - b j)) =
      a i * ∑ j : ι, (MvPolynomial.pderiv j P).eval a * (a j - b j) by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
    have hquad := Ideal.mul_mem_mul (I := I) (J := I) (eval_sub_mem_ideal I a b h P) (h i)
    rw [← pow_two] at hquad
    convert (I ^ 2).sub_mem ((I ^ 2).mul_mem_left (a i) hP) hquad using 1
    ring

private theorem sub_mem_span_X_pow {n : ℕ} {a b : R⟦X⟧}
    (h : ∀ k < n, coeff k a = coeff k b) : a - b ∈ Ideal.span {X ^ n} := by
  rw [Ideal.mem_span_singleton, X_pow_dvd_iff]
  exact fun k hk ↦ by rw [map_sub, h k hk, sub_self]

theorem eval₂_coeff_congr_below {ι : Type*} {n : ℕ} (P : MvPolynomial ι R)
    {a b : ι → R⟦X⟧} (h : ∀ j k, k < n → coeff k (a j) = coeff k (b j)) :
    ∀ k < n, coeff k (P.eval₂ C a) = coeff k (P.eval₂ C b) := by
  have hval := eval_sub_mem_ideal (Ideal.span {X ^ n}) a b
    (fun j ↦ sub_mem_span_X_pow (h j)) (MvPolynomial.map C P)
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map, Ideal.mem_span_singleton, X_pow_dvd_iff] at hval
  intro k hk
  simpa only [map_sub, sub_eq_zero] using hval k hk

/-- The first coefficient that can differ under evaluation, expressed by
the partial derivatives at the common constant terms. -/
theorem eval₂_coeff_sub_eq_sum_pderiv {ι : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n)
    (P : MvPolynomial ι R) {a b : ι → R⟦X⟧}
    (h : ∀ j k, k < n → coeff k (a j) = coeff k (b j)) :
    coeff n (P.eval₂ C a) - coeff n (P.eval₂ C b) =
      ∑ j : ι, (MvPolynomial.pderiv j P).eval (fun i ↦ coeff 0 (b i)) *
        (coeff n (a j) - coeff n (b j)) := by
  have hlin := eval_linearization_mod_ideal_sq (Ideal.span {X ^ n}) a b
    (fun j ↦ sub_mem_span_X_pow (h j)) (MvPolynomial.map C P)
  rw [Ideal.span_singleton_pow, ← pow_mul, Ideal.mem_span_singleton, X_pow_dvd_iff] at hlin
  have hc := hlin n (by omega)
  simp only [MvPolynomial.pderiv_map, MvPolynomial.eval_map, map_sub, map_sum, sub_eq_zero] at hc
  rw [hc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, coeff_mul_of_vanishing_below (fun k hk ↦ by rw [map_sub, h j k hk, sub_self]),
    map_sub, eval₂_coeff_zero, mul_comm]
  congr 1
  exact congrArg (fun v : ι → R ↦ (MvPolynomial.pderiv j P).eval v)
    (funext fun i ↦ h i 0 hn)

end AmericanPut.Formal
