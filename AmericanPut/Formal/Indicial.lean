import AmericanPut.Formal.CoefficientSubring
import AmericanPut.Formal.Linearization
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The indicial restriction

Write `h = t^(-1/2)` and the sector of index `n` as
`q^n h^(3*(n+1)) aₙ(h)`. The weighted variable `Z = q h^3` collects
normalized coefficients. Absorb the common `h^3` from each jet into
the corresponding variable of the differential polynomial.
-/

namespace AmericanPut.Formal

open PowerSeries
open scoped PowerSeries BigOperators

variable {K : Type*} [Field K]

/-- The action of `∂ₜ` on a normalized sector, using `∂ₜq = -q`. -/
noncomputable def sectorDeriv (n : ℕ) (f : K⟦X⟧) : K⟦X⟧ :=
  mk fun k ↦ -(n : K) * coeff k f -
    if 2 ≤ k then ((3 * (n + 1) + (k - 2) : ℕ) : K) / 2 * coeff (k - 2) f else 0

@[simp] theorem coeff_zero_sectorDeriv (n : ℕ) (f : K⟦X⟧) :
    coeff 0 (sectorDeriv n f) = -(n : K) * coeff 0 f := by
  simp [sectorDeriv]

@[simp] theorem coeff_zero_iterate_sectorDeriv (n j : ℕ) (f : K⟦X⟧) :
    coeff 0 ((sectorDeriv n)^[j] f) = (-(n : K)) ^ j * coeff 0 f := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', coeff_zero_sectorDeriv, ih, pow_succ',
      mul_assoc]

theorem coeff_iterate_sectorDeriv_mem (S : Subfield K) (n j d : ℕ) (f : K⟦X⟧)
    (hf : ∀ k ≤ d, coeff k f ∈ S) :
    ∀ k ≤ d, coeff k ((sectorDeriv n)^[j] f) ∈ S := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    intro k hk
    rw [Function.iterate_succ_apply']
    simp only [sectorDeriv, coeff_mk]
    apply S.sub_mem (S.mul_mem (S.neg_mem (natCast_mem S _)) (ih k hk))
    split_ifs
    · exact S.mul_mem (S.div_mem (natCast_mem S _) (natCast_mem S 2))
        (ih _ (by omega))
    · exact S.zero_mem

variable {m : ℕ}

/-- The derivative jets of the sector series in the weighted variable. -/
noncomputable def sectorJets (a : ℕ → K⟦X⟧) (j : Fin m) : PowerSeries K⟦X⟧ :=
  mk fun n ↦ (sectorDeriv n)^[j.val] (a n)

/-- Truncate the sectors strictly below `n`. -/
noncomputable def prefixJets (a : ℕ → K⟦X⟧) (n : ℕ) (j : Fin m) :
    PowerSeries K⟦X⟧ :=
  ((sectorJets a j).trunc n : PowerSeries K⟦X⟧)

/-- The partial derivative at sector zero. -/
noncomputable def sensitivity (P : MvPolynomial (Fin m) K⟦X⟧)
    (a₀ : K⟦X⟧) (j : Fin m) : K⟦X⟧ :=
  (MvPolynomial.pderiv j P).eval (fun i ↦ (sectorDeriv 0)^[i.val] a₀)

theorem coeff_sectorEquation_linearization {n d : ℕ} (hn : 0 < n)
    (P : MvPolynomial (Fin m) K⟦X⟧) (a : ℕ → K⟦X⟧)
    (hvan : ∀ j k, k < d → coeff k (sensitivity P (a 0) j) = 0)
    (heq : P.eval₂ C (sectorJets a) = 0) :
    -coeff d (coeff n (P.eval₂ C (prefixJets a n))) =
      (∑ j : Fin m, coeff d (sensitivity P (a 0) j) * (-(n : K)) ^ j.val) *
        coeff 0 (a n) := by
  have hlinear := eval₂_coeff_sub_eq_sum_pderiv hn P
    (a := sectorJets a) (b := prefixJets a n) (fun j k hk ↦ by simp [prefixJets, coeff_trunc, hk])
  rw [heq, map_zero, zero_sub] at hlinear
  apply_fun coeff d at hlinear
  rw [map_neg, map_sum] at hlinear
  rw [hlinear, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [prefixJets, Polynomial.coeff_coe, coeff_trunc, sectorJets, coeff_mk, hn, ite_true, lt_irrefl, ite_false, sub_zero,
    sensitivity]
  change coeff d (sensitivity P (a 0) j * (sectorDeriv n)^[j.val] (a n)) = _
  rw [coeff_mul_of_vanishing_below (hvan j), coeff_zero_iterate_sectorDeriv, mul_assoc]
  rfl

/-- Degree `(n,d)` on the prefix jets uses only the first `d+1`
normalized coefficients of earlier sectors. -/
theorem coeff_prefixEquation_mem (S : Subfield K) (n d : ℕ)
    (P : MvPolynomial (Fin m) K⟦X⟧) (a : ℕ → K⟦X⟧)
    (hP : ∀ e ∈ P.support, ∀ k ≤ d, coeff k (P.coeff e) ∈ S)
    (ha : ∀ i < n, ∀ k ≤ d, coeff k (a i) ∈ S) :
    coeff d (coeff n (P.eval₂ C (prefixJets a n))) ∈ S := by
  let S₁ := coefficientSubring S.toSubring d
  let S₂ := coefficientSubring S₁ n
  have h : P.eval₂ C (prefixJets a n) ∈ S₂ := by
    refine MvPolynomial.eval₂_mem (fun e he ↦ ?_) (fun j ↦ ?_)
    · apply mem_coefficientSubring_coe.mpr
      intro k _
      rw [coeff_C]
      split_ifs
      · exact mem_coefficientSubring_coe.mpr (hP e he)
      · exact S₁.zero_mem
    · apply mem_coefficientSubring_coe.mpr
      intro k _
      rw [prefixJets, Polynomial.coeff_coe, coeff_trunc]
      split_ifs with hk
      · rw [sectorJets, coeff_mk]
        exact mem_coefficientSubring_coe.mpr (coeff_iterate_sectorDeriv_mem S k j.val d (a k) (ha k hk))
      · exact S₁.zero_mem
  exact mem_coefficientSubring_coe.mp (mem_coefficientSubring_coe.mp h n le_rfl) d le_rfl

/-- The polynomial recording degree `d` of each coefficient of a linear
operator, indexed by the derivative order. -/
noncomputable def indicialPolynomialOf (b : Fin m → K⟦X⟧) (d : ℕ) : Polynomial K :=
  ∑ j : Fin m, Polynomial.monomial j.val (coeff d (b j))

theorem indicialPolynomialOf_ne_zero (b : Fin m → K⟦X⟧) (d : ℕ)
    {j : Fin m} (hj : coeff d (b j) ≠ 0) : indicialPolynomialOf b d ≠ 0 := by
  classical
  intro hz
  apply hj
  have h := congrArg (Polynomial.lcoeff K j.val) hz
  simp only [indicialPolynomialOf, map_sum, map_zero, Polynomial.lcoeff_apply] at h
  rw [Finset.sum_eq_single j] at h
  · simpa using h
  · intro i _ hi
    have hv : i.val ≠ j.val := fun he ↦ hi (Fin.ext he)
    simp [Polynomial.coeff_monomial, hv]
  · simp

/-- The first nonzero degree of a family of linearization coefficients
produces a nonzero indicial polynomial. -/
theorem exists_indicialPolynomialOf_ne_zero (b : Fin m → K⟦X⟧)
    (h : ∃ j, b j ≠ 0) :
    ∃ d, (∀ j l, l < d → coeff l (b j) = 0) ∧ indicialPolynomialOf b d ≠ 0 := by
  classical
  have hcoeff : ∃ d, ∃ j, coeff d (b j) ≠ 0 := by
    obtain ⟨j, hj⟩ := h
    by_contra! hz
    apply hj
    ext l
    simpa using hz l j
  let d := Nat.find hcoeff
  obtain ⟨j, hj⟩ := Nat.find_spec hcoeff
  refine ⟨d, fun i l hl ↦ ?_, indicialPolynomialOf_ne_zero b d hj⟩
  by_contra hn
  exact Nat.find_min hcoeff hl ⟨i, hn⟩

/-- The indicial polynomial of the normalized sectors, evaluated at `-n`. -/
noncomputable def indicialPolynomial (P : MvPolynomial (Fin m) K⟦X⟧)
    (a₀ : K⟦X⟧) (d : ℕ) : Polynomial K :=
  indicialPolynomialOf (sensitivity P a₀) d

theorem indicialPolynomial_ne_zero (P : MvPolynomial (Fin m) K⟦X⟧)
    (a₀ : K⟦X⟧) (d : ℕ) {j : Fin m} (hj : coeff d (sensitivity P a₀ j) ≠ 0) :
    indicialPolynomial P a₀ d ≠ 0 :=
  indicialPolynomialOf_ne_zero _ d hj

/-- At an index where the indicial polynomial does not vanish, the sector's
leading coefficient belongs to the same field as the listed data. -/
theorem leading_sector_mem (S : Subfield K) {n d : ℕ} (hn : 0 < n)
    (P : MvPolynomial (Fin m) K⟦X⟧) (a : ℕ → K⟦X⟧)
    (hvan : ∀ j k, k < d → coeff k (sensitivity P (a 0) j) = 0)
    (heq : P.eval₂ C (sectorJets a) = 0)
    (hP : ∀ e ∈ P.support, ∀ k ≤ d, coeff k (P.coeff e) ∈ S)
    (ha : ∀ i < n, ∀ k ≤ d, coeff k (a i) ∈ S)
    (hI : ∀ j, coeff d (sensitivity P (a 0) j) ∈ S)
    (hnI : (indicialPolynomial P (a 0) d).eval (-(n : K)) ≠ 0) :
    coeff 0 (a n) ∈ S := by
  let c := ∑ j : Fin m, coeff d (sensitivity P (a 0) j) * (-(n : K)) ^ j.val
  have hc : c ≠ 0 := by
    simpa [c, indicialPolynomial, indicialPolynomialOf, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      using hnI
  have hcS : c ∈ S := S.sum_mem fun j _ ↦
    S.mul_mem (hI j) (S.pow_mem (S.neg_mem (natCast_mem S n)) _)
  have hnum := S.neg_mem (coeff_prefixEquation_mem S n d P a hP ha)
  rw [coeff_sectorEquation_linearization hn P a hvan heq] at hnum
  have hdiv := S.div_mem hnum hcS
  rwa [mul_comm, mul_div_cancel_right₀ _ hc] at hdiv

/-- A single truncation depth suffices for all sufficiently large sectors.
The field at that depth may vary with the sector index. -/
theorem eventually_leading_sector_mem [CharZero K]
    (S : ℕ → ℕ → Subfield K) (P : MvPolynomial (Fin m) K⟦X⟧) (a : ℕ → K⟦X⟧)
    (hsep : ∃ j, sensitivity P (a 0) j ≠ 0)
    (heq : P.eval₂ C (sectorJets a) = 0)
    (hP : ∀ d n, ∀ e ∈ P.support, ∀ k ≤ d, coeff k (P.coeff e) ∈ S d n)
    (ha : ∀ d n i, i < n → ∀ k ≤ d, coeff k (a i) ∈ S d n)
    (hI : ∀ d n j, coeff d (sensitivity P (a 0) j) ∈ S d n) :
    ∃ d N : ℕ, ∀ n ≥ N, coeff 0 (a n) ∈ S d n := by
  classical
  obtain ⟨d, hvan, hIne⟩ := exists_indicialPolynomialOf_ne_zero (sensitivity P (a 0)) hsep
  let I := indicialPolynomial P (a 0) d
  have hfin : Set.Finite {n : ℕ | I.eval (-(n : K)) = 0} :=
    (Polynomial.finite_setOfPred_isRoot hIne).preimage
      (fun _ _ _ _ h ↦ Nat.cast_injective (neg_injective h))
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨d, M + 1, fun n hn ↦ leading_sector_mem (S d n) (by omega) P a hvan heq
    (hP d n) (ha d n) (hI d n) ?_⟩
  intro hz
  have hle : n ≤ M := hM hz
  omega

end AmericanPut.Formal
