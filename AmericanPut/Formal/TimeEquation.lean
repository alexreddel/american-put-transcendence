import AmericanPut.Formal.SectorWeighting

/-!
# Coefficients of formal time equations

In the variable `h = t^(-1/2)`, the time derivative raises the degree by two.
A linear equation with a nonzero operator, or a polynomial equation with a
nonzero linearization, determines the coefficients after a finite prefix.
-/

namespace AmericanPut.Formal

open Finset PowerSeries
open scoped PowerSeries

/-! ## The leading coefficient of a time operator -/

private noncomputable def timeMonomialFactor : ℕ → Polynomial ℂ
  | 0 => 1
  | j + 1 => Polynomial.C (-(1 / 2 : ℂ)) *
      (Polynomial.X + Polynomial.C (2 * (j : ℂ))) * timeMonomialFactor j

@[simp]
theorem eval_timeMonomialFactor_zero (x : ℂ) : (timeMonomialFactor 0).eval x = 1 :=
  Polynomial.eval_one

private theorem timeMonomialFactor_degree (j : ℕ) :
    (timeMonomialFactor j).natDegree = j ∧ timeMonomialFactor j ≠ 0 := by
  induction j with
  | zero => simp [timeMonomialFactor]
  | succ j ih =>
    simp only [timeMonomialFactor]
    have h₁ : Polynomial.C (-(1 / 2 : ℂ)) ≠ 0 := Polynomial.C_ne_zero.mpr (by norm_num)
    have h₂ : (Polynomial.X + Polynomial.C (2 * (j : ℂ))).natDegree = 1 :=
      Polynomial.natDegree_X_add_C _
    have h₃ : Polynomial.X + Polynomial.C (2 * (j : ℂ)) ≠ 0 := by
      intro hz
      rw [hz, Polynomial.natDegree_zero] at h₂
      exact Nat.zero_ne_one h₂
    exact ⟨by rw [Polynomial.natDegree_mul (mul_ne_zero h₁ h₃) ih.2,
      Polynomial.natDegree_mul h₁ h₃, Polynomial.natDegree_C, h₂, ih.1]; omega,
      mul_ne_zero (mul_ne_zero h₁ h₃) ih.2⟩

private theorem eval_timeMonomialFactor_mem (E : Subfield ℂ) {x : ℂ}
    (hx : x ∈ E) (j : ℕ) : (timeMonomialFactor j).eval x ∈ E := by
  induction j with
  | zero => simp [timeMonomialFactor]
  | succ j ih =>
    simp only [timeMonomialFactor, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    exact E.mul_mem (E.mul_mem (E.neg_mem (E.div_mem E.one_mem (ofNat_mem E 2)))
      (E.add_mem hx (E.mul_mem (ofNat_mem E 2) (natCast_mem E j)))) ih

private theorem coeff_timeDeriv (f : ℂ⟦X⟧) (k : ℕ) :
    coeff k (rawSectorDeriv 0 f) = if 2 ≤ k then
      -(1 / 2 : ℂ) * (k - 2 : ℕ) * coeff (k - 2) f else 0 := by
  have h := X_pow_mul_normalizedMinusDt 0 f
  simp only [pow_zero, one_mul] at h
  rw [rawSectorDeriv, Nat.cast_zero, neg_zero, map_zero, zero_mul, zero_sub,
    ← h, map_neg, normalizedMinusDt, coeff_mk]
  split_ifs
  · simp [div_mul_eq_mul_div]
    ring
  · simp

private theorem coeff_iterate_timeDeriv (f : ℂ⟦X⟧) (j k : ℕ) :
    coeff k ((rawSectorDeriv 0)^[j] f) = if 2 * j ≤ k then
      (timeMonomialFactor j).eval ((k - 2 * j : ℕ) : ℂ) * coeff (k - 2 * j) f else 0 := by
  induction j generalizing k with
  | zero => simp [timeMonomialFactor]
  | succ j ih =>
    rw [Function.iterate_succ_apply', coeff_timeDeriv]
    by_cases hk : 2 ≤ k
    · rw [ite_eq_left hk, ih]
      by_cases hj : 2 * j ≤ k - 2
      · simp only [ite_eq_left hj, ite_eq_left (show 2 * (j + 1) ≤ k by omega), timeMonomialFactor,
          Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        rw [show k - 2 - 2 * j = k - 2 * (j + 1) by omega]
        have he : ((k - 2 : ℕ) : ℂ) = ((k - 2 * (j + 1) : ℕ) : ℂ) + 2 * j := by
          exact_mod_cast (show k - 2 = (k - 2 * (j + 1)) + 2 * j by omega)
        rw [he]
        ring
      · rw [ite_eq_right hj, ite_eq_right (by omega), mul_zero]
    · rw [ite_eq_right hk, ite_eq_right (by omega)]

private theorem sum_timeMonomialFactor_ne_zero {m : ℕ} (a : Fin m → ℂ)
    (ha : ∃ j, a j ≠ 0) :
    ∑ j : Fin m, Polynomial.C (a j) * timeMonomialFactor j.val ≠ 0 := by
  classical
  let s := (univ : Finset (Fin m)).filter fun j ↦ a j ≠ 0
  obtain ⟨i, hi⟩ := ha
  have hs : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let j := s.max' hs
  have hj : a j ≠ 0 := (mem_filter.mp (max'_mem s hs)).2
  have hdeg (l : Fin m) (hl : a l ≠ 0) :
      (Polynomial.C (a l) * timeMonomialFactor l.val).natDegree = l.val := by
    obtain ⟨hd, hne⟩ := timeMonomialFactor_degree l.val
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hl) hne,
      Polynomial.natDegree_C, zero_add, hd]
  have hjcoeff : (Polynomial.C (a j) * timeMonomialFactor j.val).coeff j.val ≠ 0 := by
    let p := Polynomial.C (a j) * timeMonomialFactor j.val
    change p.coeff j.val ≠ 0
    have hd : p.natDegree = j.val := hdeg j hj
    rw [← hd, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hj) (timeMonomialFactor_degree _).2)
  intro h
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff j.val) h
  change (Polynomial.lcoeff ℂ j.val) (∑ l : Fin m, Polynomial.C (a l) *
    timeMonomialFactor l.val) = 0 at hc
  simp only [map_sum, Polynomial.lcoeff_apply] at hc
  rw [sum_eq_single j] at hc
  · exact hjcoeff hc
  · intro l _ hlj
    by_cases hl : a l = 0
    · simp [hl]
    · have hle : l ≤ j := le_max' s l (mem_filter.mpr ⟨mem_univ _, hl⟩)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [hdeg l hl]
        exact lt_of_le_of_ne hle (fun he ↦ hlj (Fin.ext he)))
  · simp

/-- The polynomial multiplying the first undetermined coefficient of a linear time equation. -/
noncomputable def timeOperatorPolynomial {m : ℕ} (b : Fin m → ℂ⟦X⟧)
    (d : ℕ) : Polynomial ℂ :=
  ∑ j : Fin m, Polynomial.C (if 2 * j.val ≤ d then coeff (d - 2 * j.val) (b j) else 0) *
    timeMonomialFactor j.val

private theorem coeff_mul_iterate_timeDeriv_of_vanishing (b f : ℂ⟦X⟧) (j d k : ℕ)
    (hb : ∀ l, l + 2 * j < d → coeff l b = 0) (hf : ∀ l < k, coeff l f = 0) :
    coeff (k + d) (b * (rawSectorDeriv 0)^[j] f) =
      (if 2 * j ≤ d then coeff (d - 2 * j) b else 0) *
        (timeMonomialFactor j).eval (k : ℂ) * coeff k f := by
  rw [coeff_mul]
  by_cases hj : 2 * j ≤ d
  · rw [ite_eq_left hj, sum_eq_single_of_mem (d - 2 * j, k + 2 * j)
      (mem_antidiagonal.mpr (by omega))]
    · rw [coeff_iterate_timeDeriv, ite_eq_left (by omega), Nat.add_sub_cancel, mul_assoc]
    · intro ij hij hne
      have hsum := mem_antidiagonal.mp hij
      by_cases hi : ij.1 + 2 * j < d
      · rw [hb _ hi, zero_mul]
      rw [coeff_iterate_timeDeriv]
      split_ifs with hw
      · have : ij.2 - 2 * j < k := by
          by_contra! hl
          apply hne
          exact Prod.ext (by omega) (by omega)
        rw [hf _ this, mul_zero, mul_zero]
      · rw [mul_zero]
  · rw [ite_eq_right hj, zero_mul, zero_mul]
    refine sum_eq_zero fun ij hij ↦ ?_
    have hsum := mem_antidiagonal.mp hij
    rw [coeff_iterate_timeDeriv]
    split_ifs with hw
    · rw [hf _ (by omega), mul_zero, mul_zero]
    · rw [mul_zero]

private theorem coeff_timeOperator_of_vanishing {m : ℕ} (b : Fin m → ℂ⟦X⟧)
    (f : ℂ⟦X⟧) (d k : ℕ)
    (hb : ∀ (j : Fin m) l, l + 2 * j.val < d → coeff l (b j) = 0)
    (hf : ∀ l < k, coeff l f = 0) :
    coeff (k + d) (∑ j : Fin m, b j * (rawSectorDeriv 0)^[j.val] f) =
      (timeOperatorPolynomial b d).eval (k : ℂ) * coeff k f := by
  simp only [map_sum, timeOperatorPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_mul]
  exact sum_congr rfl fun j _ ↦ coeff_mul_iterate_timeDeriv_of_vanishing
    (b j) f j.val d k (hb j) hf

private theorem exists_timeOperatorPolynomial_ne_zero {m : ℕ} (b : Fin m → ℂ⟦X⟧)
    (h : ∃ j, b j ≠ 0) :
    ∃ d, (∀ (j : Fin m) l, l + 2 * j.val < d → coeff l (b j) = 0) ∧
      timeOperatorPolynomial b d ≠ 0 := by
  classical
  have hcoeff : ∃ d, ∃ j : Fin m, 2 * j.val ≤ d ∧ coeff (d - 2 * j.val) (b j) ≠ 0 := by
    obtain ⟨j, hj⟩ := h
    have : ∃ l, coeff l (b j) ≠ 0 := by
      by_contra! hzero
      apply hj
      ext l
      simpa using hzero l
    obtain ⟨l, hl⟩ := this
    exact ⟨l + 2 * j.val, j, by omega, by simpa using hl⟩
  let d := Nat.find hcoeff
  obtain ⟨j, hj, hc⟩ := Nat.find_spec hcoeff
  refine ⟨d, ?_, sum_timeMonomialFactor_ne_zero _ ⟨j, ?_⟩⟩
  · intro i l hl
    by_contra hne
    exact Nat.find_min hcoeff hl ⟨i, by omega, by simpa using hne⟩
  · rw [ite_eq_left hj]
    exact hc

private theorem eval_timeOperatorPolynomial_mem {m : ℕ} (E : Subfield ℂ)
    (b : Fin m → ℂ⟦X⟧) (d k : ℕ) (hb : ∀ j l, l ≤ d → coeff l (b j) ∈ E) :
    (timeOperatorPolynomial b d).eval (k : ℂ) ∈ E := by
  simp only [timeOperatorPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C]
  refine E.sum_mem fun j _ ↦ E.mul_mem ?_ (eval_timeMonomialFactor_mem E (natCast_mem E k) _)
  split_ifs
  · exact hb j _ (Nat.sub_le _ _)
  · exact E.zero_mem

private theorem exists_timeOperator_root_bound {m : ℕ} {b : Fin m → ℂ⟦X⟧} {d : ℕ}
    (h : timeOperatorPolynomial b d ≠ 0) :
    ∃ N : ℕ, ∀ k ≥ N, (timeOperatorPolynomial b d).eval (k : ℂ) ≠ 0 := by
  have hf : Set.Finite {k : ℕ | (timeOperatorPolynomial b d).eval (k : ℂ) = 0} :=
    (Polynomial.finite_setOfPred_isRoot h).preimage Nat.cast_injective.injOn
  obtain ⟨N, hN⟩ := hf.bddAbove
  exact ⟨N + 1, fun k hk he ↦ by have := hN he; omega⟩

/-! ## Determining a series from a finite prefix -/

private theorem trunc_coeff_mem (E : Subfield ℂ) {f : ℂ⟦X⟧} {k : ℕ}
    (h : ∀ l < k, coeff l f ∈ E) (l : ℕ) : (f.trunc k).coeff l ∈ E := by
  rw [coeff_trunc]
  split_ifs with hl
  · exact h l hl
  · exact E.zero_mem

private theorem sub_trunc_coeff_eq_zero (f : ℂ⟦X⟧) {k l : ℕ} (hl : l < k) :
    coeff l (f - (f.trunc k : ℂ⟦X⟧)) = 0 := by simp [coeff_trunc, hl]

private theorem iterate_timeDeriv_sub (f g : ℂ⟦X⟧) (j : ℕ) :
    (rawSectorDeriv 0)^[j] (f - g) = (rawSectorDeriv 0)^[j] f - (rawSectorDeriv 0)^[j] g := by
  induction j with
  | zero => rfl
  | succ j hj =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', hj]
    simp only [rawSectorDeriv, map_sub]
    ring

/-- Iterated time derivatives preserve membership of all coefficients in a subfield. -/
theorem iterate_timeDeriv_mem (E : Subfield ℂ) {f : ℂ⟦X⟧}
    (hf : ∀ l, coeff l f ∈ E) (j l : ℕ) : coeff l ((rawSectorDeriv 0)^[j] f) ∈ E := by
  rw [coeff_iterate_timeDeriv]
  split_ifs
  · exact E.mul_mem (eval_timeMonomialFactor_mem E (natCast_mem E _) _) (hf _)
  · exact E.zero_mem

private abbrev seriesOver (E : Subfield ℂ) : Subring ℂ⟦X⟧ := coefficientSubring E.toSubring ⊤

/-- Recover the coefficients from a prefix when the leading polynomial has no further roots. -/
theorem coeff_mem_of_linear_time_equation {m : ℕ} (b : Fin m → ℂ⟦X⟧) {d N : ℕ}
    (hd : ∀ (j : Fin m) l, l + 2 * j.val < d → coeff l (b j) = 0)
    (hN : ∀ k ≥ N, (timeOperatorPolynomial b d).eval (k : ℂ) ≠ 0) :
    ∀ (E : Subfield ℂ) (f g : ℂ⟦X⟧),
    (∀ j l, coeff l (b j) ∈ E) → (∀ l, coeff l g ∈ E) →
    (∀ l < N, coeff l f ∈ E) →
    (∑ j : Fin m, b j * (rawSectorDeriv 0)^[j.val] f) = g →
    ∀ l, coeff l f ∈ E := by
  intro E f g hb hg hin heq k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < N
    · exact hin k hk
    let p := (f.trunc k : ℂ⟦X⟧)
    have hp (l : ℕ) : coeff l p ∈ E := by
      simpa only [p, Polynomial.coeff_coe] using trunc_coeff_mem E ih l
    have hpSum : coeff (k + d) (∑ j : Fin m, b j * (rawSectorDeriv 0)^[j.val] p) ∈ E :=
      mem_coefficientSubring_top.mp ((seriesOver E).sum_mem (fun j _ ↦
        (seriesOver E).mul_mem (mem_coefficientSubring_top.mpr (hb j))
          (mem_coefficientSubring_top.mpr (iterate_timeDeriv_mem E hp j.val)))) (k + d)
    have hcalc := coeff_timeOperator_of_vanishing b (f - p) d k hd
      (fun _ hl ↦ sub_trunc_coeff_eq_zero f hl)
    simp only [iterate_timeDeriv_sub, mul_sub, sum_sub_distrib, heq, map_sub,
      show coeff k p = 0 by simp [p, coeff_trunc], sub_zero] at hcalc
    have hpivot := eval_timeOperatorPolynomial_mem E b d k (fun j l _ ↦ hb j l)
    have hquot := E.div_mem (E.sub_mem (hg (k + d)) hpSum) hpivot
    rwa [hcalc, mul_comm, mul_div_cancel_right₀ _ (hN k (le_of_not_gt hk))] at hquot

/-- A nonzero linear time equation determines the coefficients of its
solution over any subfield containing the equation data and a finite prefix. -/
theorem exists_prefix_of_linear_time_equation {m : ℕ} (b : Fin m → ℂ⟦X⟧)
    (h : ∃ j, b j ≠ 0) : ∃ N : ℕ, ∀ (E : Subfield ℂ) (f g : ℂ⟦X⟧),
    (∀ j l, coeff l (b j) ∈ E) → (∀ l, coeff l g ∈ E) →
    (∀ l < N, coeff l f ∈ E) →
    (∑ j : Fin m, b j * (rawSectorDeriv 0)^[j.val] f) = g →
    ∀ l, coeff l f ∈ E := by
  obtain ⟨d, hd, hpoly⟩ := exists_timeOperatorPolynomial_ne_zero b h
  obtain ⟨N, hN⟩ := exists_timeOperator_root_bound hpoly
  exact ⟨N, coeff_mem_of_linear_time_equation b hd hN⟩

/-- Evaluating a polynomial of series preserves their common coefficient subfield. -/
theorem eval_mem_seriesOver {m : ℕ} (E : Subfield ℂ)
    (P : MvPolynomial (Fin m) ℂ⟦X⟧) (v : Fin m → ℂ⟦X⟧)
    (hP : ∀ e ∈ P.support, ∀ l, coeff l (P.coeff e) ∈ E)
    (hv : ∀ j l, coeff l (v j) ∈ E) : ∀ l, coeff l (P.eval v) ∈ E :=
  mem_coefficientSubring_top.mp (MvPolynomial.eval_mem (s := seriesOver E)
    (fun e he ↦ mem_coefficientSubring_top.mpr (hP e he))
    (fun j ↦ mem_coefficientSubring_top.mpr (hv j)))

/-- The partial derivative of a polynomial time equation evaluated on the time jets. -/
noncomputable def timeSensitivity {m : ℕ} (P : MvPolynomial (Fin m) ℂ⟦X⟧)
    (f : ℂ⟦X⟧) (j : Fin m) : ℂ⟦X⟧ :=
  (MvPolynomial.pderiv j P).eval fun i ↦ (rawSectorDeriv 0)^[i.val] f

/-- In a nonlinear polynomial time equation with a nonzero linearization,
all coefficients of the base series are determined over the equation's
coefficient field by a finite initial segment. -/
theorem exists_prefix_of_polynomial_time_equation {m : ℕ}
    (P : MvPolynomial (Fin m) ℂ⟦X⟧) (f : ℂ⟦X⟧)
    (h : ∃ j, (MvPolynomial.pderiv j P).eval (fun i ↦ (rawSectorDeriv 0)^[i.val] f) ≠ 0)
    (heq : P.eval (fun i ↦ (rawSectorDeriv 0)^[i.val] f) = 0) :
    ∃ N : ℕ, ∀ E : Subfield ℂ,
      (∀ e ∈ P.support, ∀ l, coeff l (P.coeff e) ∈ E) →
      (∀ l < N, coeff l f ∈ E) → ∀ l, coeff l f ∈ E := by
  let b := timeSensitivity P f
  obtain ⟨d, hd, hpoly⟩ := exists_timeOperatorPolynomial_ne_zero b h
  obtain ⟨N, hN⟩ := exists_timeOperator_root_bound hpoly
  refine ⟨max N (d + 1), fun E hP hin k ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < max N (d + 1)
    · exact hin k hk
    have hkN : N ≤ k := (le_max_left _ _).trans (le_of_not_gt hk)
    have hdk : d < k := Nat.lt_of_succ_le ((le_max_right _ _).trans (le_of_not_gt hk))
    let p := (f.trunc k : ℂ⟦X⟧)
    let v (j : Fin m) := (rawSectorDeriv 0)^[j.val] f
    let w (j : Fin m) := (rawSectorDeriv 0)^[j.val] p
    have hp (l : ℕ) : coeff l p ∈ E := by
      simpa only [p, Polynomial.coeff_coe] using trunc_coeff_mem E ih l
    have hjets (j : Fin m) : (rawSectorDeriv 0)^[j.val] (f - p) = v j - w j :=
      iterate_timeDeriv_sub f p j.val
    have hdiff (j : Fin m) : (X : ℂ⟦X⟧) ^ k ∣ v j - w j := by
      refine X_pow_dvd_iff.mpr fun l hl ↦ ?_
      rw [← hjets, coeff_iterate_timeDeriv]
      split_ifs with hlj
      · rw [sub_trunc_coeff_eq_zero f (by omega), mul_zero]
      · rfl
    let I : Ideal ℂ⟦X⟧ := Ideal.span {(X : ℂ⟦X⟧) ^ k}
    have hdiffI (j : Fin m) : v j - w j ∈ I := Ideal.mem_span_singleton.mpr (hdiff j)
    have hlin := eval_linearization_mod_ideal_sq I v w hdiffI P
    have hpow : I ^ 2 = Ideal.span {(X : ℂ⟦X⟧) ^ (2 * k)} := by
      change Ideal.span {((X : ℂ⟦X⟧) ^ k)} ^ 2 = _
      rw [Ideal.span_singleton_pow, ← pow_mul, Nat.mul_comm]
    rw [hpow, Ideal.mem_span_singleton, X_pow_dvd_iff] at hlin
    have hzero := hlin (k + d) (by omega)
    have hz : P.eval v = 0 := heq
    have hb : ∀ j, (MvPolynomial.pderiv j P).eval v = b j := fun _ ↦ rfl
    have htime := coeff_timeOperator_of_vanishing b (f - p) d k hd
      (fun _ hl ↦ sub_trunc_coeff_eq_zero f hl)
    simp only [hjets, map_sub, show coeff k p = 0 by simp [p, coeff_trunc], sub_zero] at htime
    rw [hz, map_sub, map_sub, map_zero, zero_sub, show
      (∑ j : Fin m, (MvPolynomial.pderiv j P).eval v * (v j - w j)) =
        ∑ j : Fin m, b j * (v j - w j) by simp only [hb], htime, sub_eq_zero] at hzero
    have hw : ∀ j l, coeff l (w j) ∈ E := fun j ↦ iterate_timeDeriv_mem E hp j.val
    have hnum := E.neg_mem (eval_mem_seriesOver E P w hP hw (k + d))
    have hPall (e : Fin m →₀ ℕ) (l : ℕ) : coeff l (P.coeff e) ∈ E := by
      by_cases he : e ∈ P.support
      · exact hP e he l
      · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
        exact E.zero_mem
    have hcoeff (j : Fin m) (l : ℕ) (hl : l ≤ d) : coeff l (b j) ∈ E := by
      have hP' : ∀ e ∈ (MvPolynomial.pderiv j P).support,
          ∀ l, coeff l ((MvPolynomial.pderiv j P).coeff e) ∈ E := by
        intro e _
        exact mem_coefficientSubring_top.mp (pderiv_coeff_mem (seriesOver E) P
          (fun a ↦ mem_coefficientSubring_top.mpr (hPall a)) j e)
      have hm := eval_sub_mem_ideal I v w hdiffI (MvPolynomial.pderiv j P)
      have hc := X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hm) l (hl.trans_lt hdk)
      rw [map_sub, sub_eq_zero, hb] at hc
      rw [hc]
      exact eval_mem_seriesOver E _ w hP' hw l
    have hpivot := eval_timeOperatorPolynomial_mem E b d k hcoeff
    have hquot := E.div_mem hnum hpivot
    rwa [hzero, mul_comm, mul_div_cancel_right₀ _ (hN k hkN)] at hquot

end AmericanPut.Formal
