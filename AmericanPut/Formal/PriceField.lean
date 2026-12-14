import AmericanPut.Formal.TimeEquation

/-!
# Coefficient fields of formal time sectors

The indicial polynomial determines which shifted time equations require a
finite prefix. Adjoining the prefixes for these exceptional shifts and for
the initial sector supplies one finitely generated field for every sector.
-/

namespace AmericanPut.Formal

open Finset PowerSeries
open scoped PowerSeries

private abbrev seriesOver (E : Subfield ℂ) : Subring ℂ⟦X⟧ := coefficientSubring E.toSubring ⊤

/-! ## Linear operators at shifted sectors -/

private noncomputable def timeEnd (n : ℕ) : Module.End ℂ ℂ⟦X⟧ where
  toFun := rawSectorDeriv n
  map_add' f g := by simp only [rawSectorDeriv, map_add]; ring
  map_smul' c f := by
    simp only [rawSectorDeriv, RingHom.id_apply, smul_eq_C_mul, derivative.leibniz,
      derivative_C, smul_eq_mul]
    ring

private theorem timeEnd_pow_apply (n j : ℕ) (f : ℂ⟦X⟧) :
    (timeEnd n ^ j) f = (rawSectorDeriv n)^[j] f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
    rfl

private theorem iterate_shiftedTime (n : ℕ) {m : ℕ} (j : Fin m) (f : ℂ⟦X⟧) :
    (rawSectorDeriv n)^[j.val] f = ∑ i : Fin m, C ((-(n : ℂ)) ^ (j.val - i.val) *
      (j.val.choose i.val : ℂ)) * (rawSectorDeriv 0)^[i.val] f := by
  let p : Polynomial ℂ := (Polynomial.X + Polynomial.C (-(n : ℂ))) ^ j.val
  have hdeg : p.natDegree < m := by
    dsimp only [p]
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    exact j.isLt
  have hmap : Polynomial.aeval (timeEnd 0) (Polynomial.X + Polynomial.C (-(n : ℂ))) = timeEnd n := by
    ext x : 1
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, smul_eq_C_mul]
    change rawSectorDeriv 0 x + C (-(n : ℂ)) * x = rawSectorDeriv n x
    simp only [rawSectorDeriv, Nat.cast_zero, neg_zero, map_zero, zero_mul]
    ring
  have hp : Polynomial.aeval (timeEnd 0) p = timeEnd n ^ j.val := by
    dsimp only [p]
    rw [map_pow, hmap]
  rw [Polynomial.aeval_eq_sum_range' hdeg] at hp
  have he := congrArg (fun A : Module.End ℂ ℂ⟦X⟧ ↦ A f) hp
  rw [← Fin.sum_univ_eq_sum_range] at he
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, timeEnd_pow_apply, smul_eq_C_mul,
    p, Polynomial.coeff_X_add_C_pow] using he.symm

private noncomputable def shiftTimeOperator {m : ℕ} (n : ℕ) (b : Fin m → ℂ⟦X⟧)
    (i : Fin m) : ℂ⟦X⟧ := ∑ j : Fin m, C ((-(n : ℂ)) ^ (j.val - i.val) *
      (j.val.choose i.val : ℂ)) * b j

private theorem sum_shiftTimeOperator {m : ℕ} (n : ℕ) (b : Fin m → ℂ⟦X⟧)
    (f : ℂ⟦X⟧) : (∑ j : Fin m, b j * (rawSectorDeriv n)^[j.val] f) =
      ∑ i : Fin m, shiftTimeOperator n b i * (rawSectorDeriv 0)^[i.val] f := by
  simp only [iterate_shiftedTime n, shiftTimeOperator, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

private theorem shiftTimeOperator_ne_zero {m : ℕ} (n : ℕ) (b : Fin m → ℂ⟦X⟧)
    (h : ∃ j, b j ≠ 0) : ∃ j, shiftTimeOperator n b j ≠ 0 := by
  classical
  let s := (univ : Finset (Fin m)).filter fun j ↦ b j ≠ 0
  obtain ⟨i, hi⟩ := h
  have hs : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let j := s.max' hs
  have hj : b j ≠ 0 := (mem_filter.mp (max'_mem s hs)).2
  refine ⟨j, ?_⟩
  rw [shiftTimeOperator, sum_eq_single j]
  · simpa using hj
  · intro l _ hlj
    by_cases hl : b l = 0
    · simp [hl]
    · have hle : l ≤ j := le_max' s l (mem_filter.mpr ⟨mem_univ _, hl⟩)
      have hlt : l.val < j.val := lt_of_le_of_ne hle (fun he ↦ hlj (Fin.ext he))
      simp [Nat.choose_eq_zero_of_lt hlt]
  · simp

private theorem shiftTimeOperator_mem {m : ℕ} (E : Subfield ℂ) (n : ℕ)
    (b : Fin m → ℂ⟦X⟧) (hb : ∀ j l, coeff l (b j) ∈ E) (i : Fin m) (l : ℕ) :
    coeff l (shiftTimeOperator n b i) ∈ E := by
  simp only [shiftTimeOperator, map_sum, coeff_C_mul]
  exact E.sum_mem fun j _ ↦ E.mul_mem (E.mul_mem
    (E.pow_mem (E.neg_mem (natCast_mem _ _)) _) (natCast_mem _ _)) (hb j l)

private theorem coeff_shiftTimeOperator_eq_zero_of_lt {m : ℕ} (n : ℕ)
    (b : Fin m → ℂ⟦X⟧) {d l : ℕ} (hd : ∀ j l, l < d → coeff l (b j) = 0)
    (i : Fin m) (hl : l < d) : coeff l (shiftTimeOperator n b i) = 0 := by
  simp only [shiftTimeOperator, map_sum, coeff_C_mul, hd _ _ hl, mul_zero, sum_const_zero]

private theorem eval_timeOperatorPolynomial_shift {m : ℕ} (n : ℕ) (b : Fin m → ℂ⟦X⟧)
    (d : ℕ) (hd : ∀ j l, l < d → coeff l (b j) = 0) (k : ℕ) :
    (timeOperatorPolynomial (shiftTimeOperator n b) d).eval (k : ℂ) =
      (indicialPolynomialOf b d).eval (-(n : ℂ)) := by
  classical
  by_cases hm : 0 < m
  · let z : Fin m := ⟨0, hm⟩
    simp only [timeOperatorPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
    rw [sum_eq_single z]
    · simp only [z, Nat.mul_zero, Nat.zero_le, ite_true, Nat.sub_zero,
        eval_timeMonomialFactor_zero, mul_one, shiftTimeOperator, map_sum,
        coeff_C_mul, Nat.choose_zero_right, Nat.cast_one, indicialPolynomialOf, Polynomial.eval_finsetSum,
        Polynomial.eval_monomial]
      exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    · intro i _ hi
      have hi' : 0 < i.val := Nat.pos_of_ne_zero (fun he ↦ hi (Fin.ext he))
      split_ifs with hh
      · rw [coeff_shiftTimeOperator_eq_zero_of_lt n b hd _ (by omega), zero_mul]
      · rw [zero_mul]
    · simp
  · obtain rfl : m = 0 := by omega
    simp [timeOperatorPolynomial, indicialPolynomialOf]

/-! ## The common field of all sectors -/

private noncomputable def rawTimePrefix {m : ℕ} (a : ℕ → ℂ⟦X⟧) (n : ℕ)
    (j : Fin m) : PowerSeries ℂ⟦X⟧ := (rawSectorJets a j).trunc n

private theorem coeff_rawTimeEquation {m : ℕ} (P : MvPolynomial (Fin m) ℂ⟦X⟧)
    (a : ℕ → ℂ⟦X⟧) {n : ℕ} (hn : 0 < n) (heq : P.eval₂ C (rawSectorJets a) = 0) :
    ∑ j : Fin m, timeSensitivity P (a 0) j * (rawSectorDeriv n)^[j.val] (a n) =
      -coeff n (P.eval₂ C (rawTimePrefix a n)) := by
  have hl := eval₂_coeff_sub_eq_sum_pderiv hn P (a := rawSectorJets a) (b := rawTimePrefix a n)
    (fun j k hk ↦ by rw [rawTimePrefix, Polynomial.coeff_coe, coeff_trunc, ite_eq_left hk])
  rw [heq, map_zero, zero_sub] at hl
  simp only [rawTimePrefix, Polynomial.coeff_coe, coeff_trunc, hn, ite_true, lt_irrefl, ite_false,
    rawSectorJets, coeff_mk, sub_zero] at hl
  exact hl.symm

private theorem coeff_rawTimePrefix_mem {m : ℕ} (E : Subfield ℂ)
    (P : MvPolynomial (Fin m) ℂ⟦X⟧) (a : ℕ → ℂ⟦X⟧) (n : ℕ)
    (hP : ∀ e l, coeff l (P.coeff e) ∈ E)
    (ha : ∀ i < n, ∀ l, coeff l (a i) ∈ E) :
    ∀ l, coeff l (coeff n (P.eval₂ C (rawTimePrefix a n))) ∈ E := by
  let A := coefficientSubring (seriesOver E) ⊤
  have h : P.eval₂ C (rawTimePrefix a n) ∈ A := by
    refine MvPolynomial.eval₂_mem (fun e _ ↦ ?_) (fun j ↦ ?_)
    · apply mem_coefficientSubring_top.mpr
      intro k
      rw [coeff_C]
      split_ifs
      · exact mem_coefficientSubring_top.mpr (hP e)
      · exact (seriesOver E).zero_mem
    · apply mem_coefficientSubring_top.mpr
      intro k
      rw [rawTimePrefix, Polynomial.coeff_coe, coeff_trunc]
      split_ifs with hk
      · rw [rawSectorJets, coeff_mk, iterate_shiftedTime]
        refine (seriesOver E).sum_mem fun i _ ↦ (seriesOver E).mul_mem ?_
          (mem_coefficientSubring_top.mpr (iterate_timeDeriv_mem E (ha k hk) i.val))
        apply mem_coefficientSubring_top.mpr
        intro l
        rw [coeff_C]
        split_ifs
        · exact E.mul_mem (E.pow_mem (E.neg_mem (natCast_mem _ _)) _) (natCast_mem _ _)
        · exact E.zero_mem
      · exact (seriesOver E).zero_mem
  exact mem_coefficientSubring_top.mp (mem_coefficientSubring_top.mp h n)

/-- If a formal family of time sectors satisfies a polynomial equation with
nonzero linearization at sector zero, its coefficients belong to one finitely
generated field. The finitely many exceptional indicial roots each contribute
a finite initial segment to the field. -/
theorem exists_fg_field_of_rawSectorEquation {m : ℕ} (P : MvPolynomial (Fin m) ℂ⟦X⟧)
    (a : ℕ → ℂ⟦X⟧) (F : IntermediateField ℚ ℂ) (hF : F.FG)
    (hP : ∀ e l, coeff l (P.coeff e) ∈ F)
    (hsep : ∃ j, (MvPolynomial.pderiv j P).eval
      (fun i ↦ (rawSectorDeriv 0)^[i.val] (a 0)) ≠ 0)
    (heq : P.eval₂ C (rawSectorJets a) = 0) :
    ∃ E : IntermediateField ℚ ℂ, E.FG ∧ F ≤ E ∧ ∀ n l, coeff l (a n) ∈ E := by
  classical
  let b := timeSensitivity P (a 0)
  have hbase : P.eval (fun i ↦ (rawSectorDeriv 0)^[i.val] (a 0)) = 0 := by
    have h := congrArg (constantCoeff (R := ℂ⟦X⟧)) heq
    rw [MvPolynomial.hom_eval₂, map_zero] at h
    have hi : (constantCoeff (R := ℂ⟦X⟧)).comp C = RingHom.id _ := by ext; simp
    rw [hi] at h
    change P.eval₂ (RingHom.id _) (fun i ↦ (rawSectorDeriv 0)^[i.val] (a 0)) = 0
    simpa only [← coeff_zero_eq_constantCoeff_apply, rawSectorJets, coeff_mk] using h
  obtain ⟨N₀, hN₀⟩ := exists_prefix_of_polynomial_time_equation P (a 0) hsep hbase
  obtain ⟨d, hd, hI⟩ := exists_indicialPolynomialOf_ne_zero b hsep
  let bad := {n : ℕ | (indicialPolynomialOf b d).eval (-(n : ℂ)) = 0}
  have hbad : bad.Finite := (Polynomial.finite_setOfPred_isRoot hI).preimage
    (fun _ _ _ _ h ↦ Nat.cast_injective (neg_injective h))
  choose N hN using fun n ↦ exists_prefix_of_linear_time_equation (shiftTimeOperator n b)
    (shiftTimeOperator_ne_zero n b hsep)
  let data₀ := (fun l ↦ coeff l (a 0)) '' Set.Iio N₀
  let data := ⋃ n ∈ bad, (fun l ↦ coeff l (a n)) '' Set.Iio (N n)
  have hdata : (data₀ ∪ data).Finite := ((Set.finite_Iio N₀).image _).union
    (hbad.biUnion fun n _ ↦ (Set.finite_Iio (N n)).image _)
  let E := F ⊔ IntermediateField.adjoin ℚ (data₀ ∪ data)
  have hFE : F ≤ E := le_sup_left
  have hdataE (x : ℂ) (hx : x ∈ data₀ ∪ data) : x ∈ E :=
    (le_sup_right : IntermediateField.adjoin ℚ (data₀ ∪ data) ≤ E)
      (IntermediateField.subset_adjoin _ _ hx)
  have h0 : ∀ l, coeff l (a 0) ∈ E := hN₀ E.toSubfield (fun e _ l ↦ hFE (hP e l))
    (fun l hl ↦ hdataE _ (Or.inl ⟨l, hl, rfl⟩))
  have hb (j : Fin m) (l : ℕ) : coeff l (b j) ∈ E := by
    have hP' (e : Fin m →₀ ℕ) : ∀ l, coeff l ((MvPolynomial.pderiv j P).coeff e) ∈ E :=
      mem_coefficientSubring_top.mp (pderiv_coeff_mem (seriesOver E.toSubfield) P
        (fun a ↦ mem_coefficientSubring_top.mpr (fun k ↦ hFE (hP a k))) j e)
    exact eval_mem_seriesOver E.toSubfield _ _ (fun e _ l ↦ hP' e l)
      (fun j ↦ iterate_timeDeriv_mem E.toSubfield h0 j.val) l
  refine ⟨E, IntermediateField.fg_sup hF (IntermediateField.fg_adjoin_of_finite hdata), hFE, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h0
    let g := -coeff n (P.eval₂ C (rawTimePrefix a n))
    have hg (l : ℕ) : coeff l g ∈ E := by
      rw [show g = _ from rfl, map_neg]
      exact E.neg_mem (coeff_rawTimePrefix_mem E.toSubfield P a n (fun e l ↦ hFE (hP e l)) ih l)
    have hlin := coeff_rawTimeEquation P a hn heq
    rw [sum_shiftTimeOperator n b] at hlin
    have hs := shiftTimeOperator_mem E.toSubfield n b hb
    by_cases hnb : n ∈ bad
    · exact hN n E.toSubfield (a n) g hs hg
        (fun l hl ↦ hdataE _ (Or.inr (Set.mem_iUnion₂.mpr ⟨n, hnb, l, hl, rfl⟩))) hlin
    · refine coeff_mem_of_linear_time_equation (shiftTimeOperator n b) (d := d) (N := 0)
        (fun j l hl ↦ coeff_shiftTimeOperator_eq_zero_of_lt n b hd j (by omega))
        (fun k _ ↦ ?_) E.toSubfield (a n) g hs hg (fun _ hl ↦ (Nat.not_lt_zero _ hl).elim) hlin
      rwa [eval_timeOperatorPolynomial_shift n b d hd]

end AmericanPut.Formal
