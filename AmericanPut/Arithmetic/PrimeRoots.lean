import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Rat.Squarefree
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Squarefree radicals in finitely generated fields

A finitely generated extension of the rationals can contain square roots of only finitely many
squarefree natural numbers. The proof bounds its relative algebraic closure using a transcendence
basis and maps the squarefree numbers with roots into the finite set of intermediate fields of
that closure.
-/

namespace AmericanPut

open scoped BigOperators IntermediateField
open IntermediateField

/-- Adjoining an algebraically independent family preserves the linear independence of algebraic
elements. Clear denominators in a putative relation and compare polynomial coefficients. -/
private theorem linearIndependent_adjoin_transcendentals
    {F E σ ι : Type*} [Field F] [Field E] [Algebra F E] {x : σ → E}
    (hx : AlgebraicIndependent F x) {y : ι → algebraicClosure F E}
    (hy : LinearIndependent F y) :
    LinearIndependent (adjoin F (Set.range x)) (fun i ↦ (y i : E)) := by
  classical
  let B := algebraicClosure F E
  let R := MvPolynomial σ F
  let M := nonZeroDivisors R
  have hxB : AlgebraicIndependent B x := hx.algebraicClosure
  apply linearIndependent_iff'.mpr
  intro s a hs i hi
  let frac : ι → FractionRing R := fun j ↦ hx.reprField (a j)
  let den : M := IsLocalization.commonDenom M s frac
  let num : s → R := IsLocalization.integerMultiple M s frac
  have hnum (j : s) : MvPolynomial.aeval x (num j) =
      MvPolynomial.aeval x den.val * (a j : E) := by
    have h := IsLocalization.map_integerMultiple M s frac j
    rw [Submonoid.smul_def, Algebra.smul_def] at h
    change algebraMap R (FractionRing R) (num j) =
      algebraMap R (FractionRing R) den.val * frac j at h
    calc
      _ = (hx.aevalEquivField (algebraMap R (FractionRing R) (num j)) : E) :=
        (hx.aevalEquivField_algebraMap_apply_coe (num j)).symm
      _ = (hx.aevalEquivField (algebraMap R (FractionRing R) den.val * frac j) : E) :=
        congrArg (fun z ↦ (hx.aevalEquivField z : E)) h
      _ = _ := by
        rw [map_mul, IntermediateField.coe_mul]
        exact congrArg₂ (· * ·) (hx.aevalEquivField_algebraMap_apply_coe den.val)
          (congrArg Subtype.val (hx.aevalEquivField.apply_symm_apply (a j)))
  let polynomial : MvPolynomial σ B :=
    ∑ j : s, MvPolynomial.C (y j) * (num j).map (algebraMap F B)
  have hsum : ∑ j : s, (a j : E) * (y j : E) = 0 := by
    change ∑ j ∈ s.attach, (a j : E) * (y j : E) = 0
    rw [Finset.sum_attach s (fun j ↦ (a j : E) * (y j : E))]
    exact hs
  have hzero : MvPolynomial.aeval x polynomial = 0 := by
    simp only [polynomial, map_sum, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.aeval_map_algebraMap, hnum]
    calc
      _ = ∑ j : s, MvPolynomial.aeval x den.val * ((a j : E) * (y j : E)) := by
        apply Finset.sum_congr rfl
        intro j _
        change (y j : E) * (MvPolynomial.aeval x den.val * (a j : E)) = _
        ring
      _ = 0 := by rw [← Finset.mul_sum, hsum, mul_zero]
  have hpoly : polynomial = 0 := hxB (by simpa only [map_zero] using hzero)
  have hnzero : num ⟨i, hi⟩ = 0 := by
    ext m
    rw [AddMonoidAlgebra.coeff_zero]
    have h := congrArg (fun p : MvPolynomial σ B ↦ p.coeff m) hpoly
    simp only [polynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
    have hrel : ∑ j : s, ((num j).coeff m : F) • y j = 0 := by
      simpa only [Algebra.smul_def, mul_comm] using h
    exact Fintype.linearIndependent_iff.mp (hy.comp Subtype.val Subtype.val_injective)
      _ hrel ⟨i, hi⟩
  have hz := hnum ⟨i, hi⟩
  rw [hnzero, map_zero] at hz
  have hden : MvPolynomial.aeval x den.val ≠ 0 := by
    intro h
    exact nonZeroDivisors.ne_zero den.prop (hx (by simpa only [map_zero] using h))
  exact Subtype.val_injective ((mul_eq_zero.mp hz.symm).resolve_left hden)

/-- The relative algebraic closure of the base field in a finitely generated field extension is
finite over the base. -/
theorem finite_relative_algebraic_closure
    (F E : Type*) [Field F] [Field E] [Algebra F E] [Algebra.EssFiniteType F E] :
    Module.Finite F (algebraicClosure F E) := by
  obtain ⟨S, hS⟩ := exists_isTranscendenceBasis F E
  let A := adjoin F S
  have : Algebra.IsAlgebraic A E := by
    have h := hS.isAlgebraic_field
    rw [Subtype.range_coe] at h
    exact h
  have : Algebra.EssFiniteType A E := Algebra.EssFiniteType.of_comp F A E
  have : Module.Finite A E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let b := Module.Free.chooseBasis F (algebraicClosure F E)
  have hb := linearIndependent_adjoin_transcendentals hS.1 b.linearIndependent
  rw [Subtype.range_coe] at hb
  let := hb.finite
  exact Module.Finite.of_basis b

private theorem squarefree_not_rat_square {p : ℕ} (hp : Squarefree p) (hp₁ : p ≠ 1)
    (a : ℚ) : a ^ 2 ≠ (p : ℚ) := by
  intro ha
  have hp' : Squarefree (p : ℤ) := Int.squarefree_natAbs.mp (by simpa only [Int.natAbs_natCast] using hp)
  have h : (1 : ℚ) ^ 2 * (p : ℤ) = a ^ 2 * (1 : ℤ) := by simpa using ha.symm
  exact hp₁ (by exact_mod_cast Rat.sq_mul_squarefree_unique hp' squarefree_one 1 a one_ne_zero h)

private theorem nat_root_isIntegral {E : Type*} [Field E] [CharZero E] {p : ℕ}
    {x : E} (hx : x ^ 2 = (p : E)) : IsIntegral ℚ x := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (p : ℚ),
    Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
  simp [hx]

/-- Every element of a simple quadratic extension is linear in the generating root. -/
theorem exists_add_mul_of_mem_adjoin_root
    {K E : Type*} [Field K] [Field E] [Algebra K E] {q : K} (hq : ∀ a : K, a ^ 2 ≠ q)
    {x y : E} (hy : y ^ 2 = algebraMap K E q) (hx : x ∈ K⟮y⟯) :
    ∃ a b : K, x = algebraMap K E a + algebraMap K E b * y := by
  classical
  have hint : IsIntegral K y := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C q, Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [hy]
  let basis := adjoin.powerBasis hint
  have hmin : Polynomial.X ^ 2 - Polynomial.C q = minpoly K y := by
    refine minpoly.eq_of_irreducible_of_monic
      (irreducible_X_pow_sub_C_of_prime Nat.prime_two hq)
      ?_ (Polynomial.monic_X_pow_sub_C _ (by decide))
    simpa only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_natCast,
      sub_eq_zero] using hy
  have hdim : basis.dim = 2 := by
    change (minpoly K y).natDegree = 2
    rw [← hmin, Polynomial.natDegree_X_pow_sub_C]
  let b := basis.basis.reindex (finCongr hdim)
  have hb (i : Fin 2) : (b i : E) = y ^ i.val := by
    simp only [b, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, finCongr_symm,
      finCongr_apply, Fin.val_cast, IntermediateField.coe_pow]
    rfl
  have h := b.sum_repr ⟨x, hx⟩
  refine ⟨b.repr ⟨x, hx⟩ 0, b.repr ⟨x, hx⟩ 1, ?_⟩
  rw [Fin.sum_univ_two] at h
  have h' := congrArg (algebraMap K⟮y⟯ E) h
  simp only [Algebra.smul_def, map_add, map_mul, ← IsScalarTower.algebraMap_apply K K⟮y⟯ E] at h'
  simpa only [IntermediateField.algebraMap_apply, hb, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, mul_one] using h'.symm

/-- Distinct squarefree naturals greater than one generate distinct quadratic fields. -/
private theorem squarefree_eq_of_root_mem_adjoin_root
    {E : Type*} [Field E] [CharZero E] {p q : ℕ} (hp : Squarefree p) (hq : Squarefree q) (hp₁ : p ≠ 1) (hq₁ : q ≠ 1)
    {x y : E} (hxp : x ^ 2 = (p : E)) (hyq : y ^ 2 = (q : E)) (hx : x ∈ ℚ⟮y⟯) :
    p = q := by
  have hyq' : y ^ 2 = algebraMap ℚ E (q : ℚ) := by simpa only [map_natCast] using hyq
  obtain ⟨a, b, rfl⟩ := exists_add_mul_of_mem_adjoin_root (squarefree_not_rat_square hq hq₁) hyq' hx
  have hb : b ≠ 0 := by
    rintro rfl
    apply squarefree_not_rat_square hp hp₁ a
    apply (algebraMap ℚ E).injective
    simpa only [map_pow, map_natCast, map_zero, zero_mul, add_zero] using hxp
  have ha : a = 0 := by
    by_contra ha
    have hne : (2 : ℚ) * a * b ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by decide) ha) hb
    have hlin : algebraMap ℚ E (2 * a * b) * y =
        algebraMap ℚ E ((p : ℚ) - a ^ 2 - b ^ 2 * q) := by
      rw [add_sq, mul_pow, hyq] at hxp
      simp only [map_mul, map_sub, map_pow, map_natCast, map_ofNat]
      linear_combination hxp
    let c : ℚ := ((p : ℚ) - a ^ 2 - b ^ 2 * q) / (2 * a * b)
    have hy : y = algebraMap ℚ E c := by
      change y = algebraMap ℚ E (_ / _)
      rw [map_div₀]
      have hnE : algebraMap ℚ E (2 * a * b) ≠ 0 := by
        simpa only [map_zero] using (algebraMap ℚ E).injective.ne hne
      exact (eq_div_iff hnE).2 (by rwa [mul_comm])
    apply squarefree_not_rat_square hq hq₁ c
    apply (algebraMap ℚ E).injective
    simpa only [hy, map_pow, map_natCast] using hyq
  subst a
  have h : (1 : ℚ) ^ 2 * (p : ℤ) = b ^ 2 * (q : ℤ) := by
    apply (algebraMap ℚ E).injective
    simpa [mul_pow, hyq] using hxp.symm
  exact Int.natCast_inj.mp (Rat.sq_mul_squarefree_unique
    (Int.squarefree_natAbs.mp (by simpa only [Int.natAbs_natCast] using hp))
    (Int.squarefree_natAbs.mp (by simpa only [Int.natAbs_natCast] using hq))
    1 b one_ne_zero h)

/-- A finitely generated rational field contains square roots of finitely many squarefree naturals greater than one. -/
theorem finite_squarefree_with_square_root {E : Type*} [Field E] [CharZero E]
    [Algebra.EssFiniteType ℚ E] :
    {p : ℕ | Squarefree p ∧ p ≠ 1 ∧ ∃ x : E, x ^ 2 = (p : E)}.Finite := by
  classical
  let S : Set ℕ := {p | Squarefree p ∧ p ≠ 1 ∧ ∃ x : E, x ^ 2 = (p : E)}
  let F := algebraicClosure ℚ E
  have : Module.Finite ℚ F := finite_relative_algebraic_closure ℚ E
  have : Finite (IntermediateField ℚ F) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ F
      (Field.exists_primitive_element ℚ F)
  have hex (p : S) : ∃ x : F, x ^ 2 = (p.val : F) := by
    obtain ⟨x, hx⟩ := p.prop.2.2
    refine ⟨⟨x, mem_algebraicClosure_iff'.2 (nat_root_isIntegral hx)⟩, ?_⟩
    exact Subtype.val_injective (by simpa using hx)
  choose x hx using hex
  let f (p : S) := ℚ⟮x p⟯
  have hfin : Finite S := Finite.of_injective f fun p q hpq ↦ by
    apply Subtype.ext
    change ℚ⟮x p⟯ = ℚ⟮x q⟯ at hpq
    refine squarefree_eq_of_root_mem_adjoin_root p.prop.1 q.prop.1 p.prop.2.1 q.prop.2.1 (hx p) (hx q) ?_
    rw [← hpq]
    exact mem_adjoin_simple_self ℚ (x p)
  exact S.toFinite

/-- A finitely generated rational field extension contains square roots of finitely many primes. -/
theorem finite_primes_with_square_root {E : Type*} [Field E] [CharZero E]
    [Algebra.EssFiniteType ℚ E] :
    {p : ℕ | p.Prime ∧ ∃ x : E, x ^ 2 = (p : E)}.Finite :=
  finite_squarefree_with_square_root.subset fun _ h ↦ ⟨h.1.squarefree, h.1.ne_one, h.2⟩

/-- Every finitely generated subfield of `ℂ` misses the positive square root of an arbitrarily
large prime. -/
theorem exists_prime_sqrt_not_mem (F : IntermediateField ℚ ℂ) (hF : F.FG) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ (↑(Real.sqrt (p : ℝ)) : ℂ) ∉ F := by
  let S : Set ℕ := {p | p.Prime ∧ ∃ x : F, x ^ 2 = (p : F)}
  have : Algebra.EssFiniteType ℚ F := IntermediateField.essFiniteType_iff.mpr hF
  have hfinite : S.Finite := finite_primes_with_square_root
  obtain ⟨m, hm⟩ := hfinite.bddAbove
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (max N (m + 1))
  refine ⟨p, hp, (le_max_left _ _).trans h, fun hmem ↦ ?_⟩
  have hroot : ((Real.sqrt (p : ℝ) : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hpS : p ∈ S := ⟨hp, ⟨⟨_, hmem⟩, Subtype.val_injective (by simpa using hroot)⟩⟩
  have hmp : m < p := (le_max_right _ _).trans h
  exact (not_lt_of_ge (hm hpS)) hmp

end AmericanPut
