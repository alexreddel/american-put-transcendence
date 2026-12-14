import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.CharP.Lemmas

/-!
# A regular polynomial relation

Among nonzero relations satisfied by a fixed tuple, a relation of minimal
total degree has a partial derivative that is nonzero at that tuple.
This gives the separant needed in Section 8 without ranking derivatives.
-/

namespace AmericanPut.Formal

open MvPolynomial Finsupp

variable {ι R A : Type*} [CommRing R]

/-- Every nonzero formal partial derivative has smaller total degree. -/
theorem pderiv_totalDegree_lt {p : MvPolynomial ι R} {i : ι}
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hpos : 0 < p.totalDegree := by
    by_contra! hz
    have hp : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
    exact h (by rw [hp, pderiv_C])
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hpos]
  intro s hs
  have hcoeff : p.coeff (s + single i 1) ≠ 0 := by
    intro hz
    rw [MvPolynomial.mem_support_iff, coeff_pderiv, hz, zero_mul] at hs
    exact hs rfl
  have hle := le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
  have hsum : (s + single i 1).sum (fun _ e ↦ e) = (s.sum fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index]
    rfl
  omega

private theorem eq_const_of_all_pderiv_zero [NoZeroDivisors R] [CharZero R]
    {p : MvPolynomial ι R} (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  ext s
  rw [coeff_C]
  split_ifs with hs
  · simp [hs]
  · have hex : ∃ i, s i ≠ 0 := by
      by_contra! hz
      exact hs (Finsupp.ext fun i ↦ by simpa using (hz i).symm)
    obtain ⟨i, hi⟩ := hex
    let t := s - single i 1
    have ht : t + single i 1 = s := sub_add_single_one_cancel hi
    have hz := congrArg (fun q : MvPolynomial ι R ↦ q.coeff t) (h i)
    simp only [coeff_pderiv, ht] at hz
    exact (mul_eq_zero.mp hz).resolve_right (by exact_mod_cast Nat.succ_ne_zero (t i))

/-- If a tuple satisfies a nonzero polynomial relation over an injectively
embedded characteristic-zero domain, it satisfies one with a nonzero
evaluated partial derivative. -/
theorem exists_relation_with_nonzero_partial [IsDomain R] [CharZero R] [CommRing A]
    (f : R →+* A) (hf : Function.Injective f) (v : ι → A)
    (h : ∃ p : MvPolynomial ι R, p ≠ 0 ∧ p.eval₂ f v = 0) :
    ∃ p : MvPolynomial ι R, p ≠ 0 ∧ p.eval₂ f v = 0 ∧
      ∃ i, (pderiv i p).eval₂ f v ≠ 0 := by
  classical
  let ex := fun d : ℕ ↦ ∃ p : MvPolynomial ι R,
    p.totalDegree = d ∧ p ≠ 0 ∧ p.eval₂ f v = 0
  have hex : ∃ d, ex d := by
    obtain ⟨p, hp, hv⟩ := h
    exact ⟨p.totalDegree, p, rfl, hp, hv⟩
  obtain ⟨p, hdeg, hp, hv⟩ := Nat.find_spec hex
  refine ⟨p, hp, hv, ?_⟩
  by_contra! hz
  have hderiv : ∀ i, pderiv i p = 0 := by
    intro i
    by_contra hi
    have hlt := pderiv_totalDegree_lt hi
    rw [hdeg] at hlt
    exact Nat.find_min hex hlt ⟨pderiv i p, rfl, hi, hz i⟩
  have hconst := eq_const_of_all_pderiv_zero hderiv
  have hc : p.coeff 0 = 0 := hf (calc
    f (p.coeff 0) = (C (p.coeff 0)).eval₂ f v := (eval₂_C f v _).symm
    _ = p.eval₂ f v := congrArg (eval₂ f v) hconst.symm
    _ = 0 := hv
    _ = f (0 : R) := (map_zero f).symm)
  apply hp
  rw [hconst, hc, map_zero]

end AmericanPut.Formal
