import AmericanPut.Arithmetic.Obstruction
import AmericanPut.Formal.ShiftRecurrence
import AmericanPut.Formal.Indicial
import AmericanPut.Formal.MinimalEquation
import AmericanPut.Formal.SectorWeighting

/-!
# The obstruction for normalized formal sectors

The indicial restriction applies to one finite coefficient window of the equation
and of the zeroth sector. Adjoining the corresponding constants to a fixed base
field gives (15), which contradicts the verified arithmetic recurrence.
-/

namespace AmericanPut.Formal

open Arithmetic Finset PowerSeries
open scoped PowerSeries

variable {m : ℕ}

/-- The finite coefficient data used by the indicial argument at degree `d`. -/
private noncomputable def equationData (P : MvPolynomial (Fin m) ℂ⟦X⟧) (base : ℂ⟦X⟧) (d : ℕ) : Set ℂ :=
  (fun ek : (Fin m →₀ ℕ) × ℕ ↦ coeff ek.2 (P.coeff ek.1)) '' (↑P.support ×ˢ Set.Iic d) ∪
    Set.range fun j ↦ coeff d (sensitivity P base j)

/-- The base field includes the finite windows of the zeroth sector and equation. -/
private noncomputable def equationField (ρ : ℂ) (base : ℂ⟦X⟧)
    (P : MvPolynomial (Fin m) ℂ⟦X⟧) (d : ℕ) : IntermediateField ℚ ℂ :=
  shiftBaseField ρ base d ⊔ IntermediateField.adjoin ℚ (equationData P base d)

private theorem equationField_fg (ρ : ℂ) (base : ℂ⟦X⟧) (P : MvPolynomial (Fin m) ℂ⟦X⟧) (d : ℕ) :
    (equationField ρ base P d).FG := by
  refine IntermediateField.fg_sup (shiftBaseField_fg ρ base d)
    (IntermediateField.fg_adjoin_of_finite ?_)
  exact ((P.support.finite_toSet.prod (Set.finite_Iic d)).image _).union (Set.finite_range _)

private theorem equationData_mem {ρ : ℂ} {base : ℂ⟦X⟧} {P : MvPolynomial (Fin m) ℂ⟦X⟧}
    {d n : ℕ} {x : ℂ} (hx : x ∈ equationData P base d) :
    x ∈ radicalField (equationField ρ base P d) n := by
  have hle : IntermediateField.adjoin ℚ (equationData P base d) ≤ equationField ρ base P d :=
    le_sup_right
  exact le_radicalField _ _ (hle (IntermediateField.subset_adjoin _ _ hx))

/-- The formal sectors from (11) satisfy no polynomial differential equation whose
linearization has a nonzero partial derivative at the common zeroth sector. -/
theorem putDifferenceSector_equation_ne_zero (ρ : ℂ) (hsq : ρ ^ 2 ≠ 1)
    (base : ℂ⟦X⟧) (hbase : coeff 0 base = 1) (P : MvPolynomial (Fin m) ℂ⟦X⟧)
    (hsep : ∃ j, sensitivity P base j ≠ 0) :
    P.eval₂ C (sectorJets (putDifferenceSector ρ base)) ≠ 0 := by
  intro hEq
  have hzero : putDifferenceSector ρ base 0 = base := rfl
  let S (d n : ℕ) := (radicalField (equationField ρ base P d) n).toSubfield
  obtain ⟨d, N, hN⟩ := eventually_leading_sector_mem S P (putDifferenceSector ρ base)
    (by simpa only [hzero] using hsep) hEq
    (fun d n e he k hk ↦ equationData_mem (ρ := ρ) (base := base) (P := P) (d := d) (n := n)
      (Or.inl ⟨(e, k), ⟨he, hk⟩, rfl⟩))
    (fun d n i hi k hk ↦ radicalField_le (F := shiftBaseField ρ base d)
      ((le_sup_left : shiftBaseField ρ base d ≤ equationField ρ base P d).trans (le_radicalField _ _))
      (fun _ hx ↦ natSqrt_mem_radicalField _ hx)
      ((putSector_coefficientsIn_radicalField ρ base d hi).2 k hk))
    (fun d n j ↦ equationData_mem (ρ := ρ) (base := base) (P := P) (d := d) (n := n)
      (Or.inr ⟨j, by rw [hzero]⟩))
  let F := equationField ρ base P d
  have hle : shiftBaseField ρ base d ≤ F := le_sup_left
  have hρ : ρ ∈ F := hle (param_mem_shiftBaseField ρ base d)
  have hi : Complex.I ∈ F := hle (I_mem_shiftBaseField ρ base d)
  apply not_eventually_beta_mem_of_sq_ne_one F (equationField_fg ρ base P d) hρ hi hsq
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [← coeff_zero_putDifferenceSector ρ base hbase]
  exact hN n hn

/-- The same obstruction before dividing out the sector weights. -/
theorem rawPutDifferenceSector_equation_ne_zero (ρ : ℂ) (hsq : ρ ^ 2 ≠ 1)
    (base : ℂ⟦X⟧) (hbase : coeff 0 base = 1) {c : ℂ} (hc : c ≠ 0)
    (P : MvPolynomial (Fin m) ℂ⟦X⟧)
    (hsep : ∃ i, (MvPolynomial.pderiv i P).eval
      (fun j ↦ ((rawSectorDeriv 0)^[j.val]) ((C c * X ^ 3) * base)) ≠ 0) :
    P.eval₂ C (rawSectorJets (fun n ↦ (C c * X ^ 3) ^ (n + 1) *
      putDifferenceSector ρ base n)) ≠ 0 := by
  intro hEq
  let Q := weightPolynomial (C c * X ^ 3) P
  have hQEq : Q.eval₂ C (sectorJets (putDifferenceSector ρ base)) = 0 :=
    weightPolynomial_eval₂_sectorJets_eq_zero hc P (putDifferenceSector ρ base) hEq
  obtain ⟨i, hi⟩ := hsep
  have hc' : C c ≠ 0 := by simpa only [map_zero] using C_injective.ne hc
  have hQsep : sensitivity Q base i ≠ 0 := by
    rw [show Q = weightPolynomial (C c * X ^ 3) P from rfl, sensitivity_weightPolynomial]
    exact mul_ne_zero (mul_ne_zero hc' (pow_ne_zero _ X_ne_zero)) hi
  exact putDifferenceSector_equation_ne_zero ρ hsq base hbase Q ⟨i, hQsep⟩ hQEq

/-- Formal consequence of the transfer step in Section 8: if the identities at the zeroth
sector transfer to the full raw sector series, no nonzero polynomial relation at the zeroth
sector is possible. -/
theorem zerothSector_no_relation_of_transfer (ρ : ℂ) (hsq : ρ ^ 2 ≠ 1)
    (base : ℂ⟦X⟧) (hbase : coeff 0 base = 1) {c : ℂ} (hc : c ≠ 0)
    (htransfer : ∀ P : MvPolynomial (Fin m) ℂ⟦X⟧,
      P.eval (fun j ↦ ((rawSectorDeriv 0)^[j.val]) ((C c * X ^ 3) * base)) = 0 →
        P.eval₂ C (rawSectorJets (fun n ↦ (C c * X ^ 3) ^ (n + 1) *
          putDifferenceSector ρ base n)) = 0) :
    ¬ ∃ P : MvPolynomial (Fin m) ℂ⟦X⟧, P ≠ 0 ∧
      P.eval (fun j ↦ ((rawSectorDeriv 0)^[j.val]) ((C c * X ^ 3) * base)) = 0 := by
  intro h
  let v (j : Fin m) := ((rawSectorDeriv 0)^[j.val]) ((C c * X ^ 3) * base)
  have : CharZero ℂ⟦X⟧ := charZero_of_injective_ringHom (f := C) C_injective
  obtain ⟨Q, _, hQ, hsep⟩ := exists_relation_with_nonzero_partial (RingHom.id _) (fun _ _ h ↦ h) v h
  exact rawPutDifferenceSector_equation_ne_zero ρ hsq base hbase hc Q hsep (htransfer Q hQ)

/-- For analytic transfer it suffices to use polynomial coefficients divisible by `h^4`.
Multiplication by that power preserves the nonzero evaluated partial of a minimal relation
and gives coefficient kernels that extend continuously by zero on the cut. -/
theorem zerothSector_no_polynomial_relation_of_transfer (ρ : ℂ) (hsq : ρ ^ 2 ≠ 1)
    (base : ℂ⟦X⟧) (hbase : coeff 0 base = 1) {c : ℂ} (hc : c ≠ 0)
    (htransfer : ∀ P : MvPolynomial (Fin m) (Polynomial ℂ),
      (∀ e, Polynomial.X ^ 4 ∣ P.coeff e) →
      P.eval₂ Polynomial.coeToPowerSeries.ringHom
          (fun j ↦ ((rawSectorDeriv 0)^[j.val]) ((C c * X ^ 3) * base)) = 0 →
        P.eval₂ (C.comp Polynomial.coeToPowerSeries.ringHom)
          (rawSectorJets (fun n ↦ (C c * X ^ 3) ^ (n + 1) *
            putDifferenceSector ρ base n)) = 0) :
    ¬ ∃ P : MvPolynomial (Fin m) (Polynomial ℂ), P ≠ 0 ∧
      P.eval₂ Polynomial.coeToPowerSeries.ringHom
        (fun j ↦ ((rawSectorDeriv 0)^[j.val]) ((C c * X ^ 3) * base)) = 0 := by
  intro h
  let incl : Polynomial ℂ →+* ℂ⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  let v (j : Fin m) := ((rawSectorDeriv 0)^[j.val]) ((C c * X ^ 3) * base)
  have hi : Function.Injective incl := Polynomial.coe_injective ℂ
  obtain ⟨Q, _, hQ, i, hsep⟩ := exists_relation_with_nonzero_partial incl hi v h
  let R := MvPolynomial.C ((Polynomial.X : Polynomial ℂ) ^ 4) * Q
  have hRzero (e : Fin m →₀ ℕ) : Polynomial.X ^ 4 ∣ R.coeff e := by
    change Polynomial.X ^ 4 ∣ (MvPolynomial.C ((Polynomial.X : Polynomial ℂ) ^ 4) * Q).coeff e
    rw [MvPolynomial.coeff_C_mul]
    exact dvd_mul_right _ _
  have hRel : R.eval₂ incl v = 0 := by
    change (MvPolynomial.C ((Polynomial.X : Polynomial ℂ) ^ 4) * Q).eval₂ incl v = 0
    rw [MvPolynomial.eval₂_mul, hQ, mul_zero]
  have hRaw := htransfer R hRzero hRel
  let R' := MvPolynomial.map incl R
  have hSep : (MvPolynomial.pderiv i R').eval v ≠ 0 := by
    change (MvPolynomial.pderiv i (MvPolynomial.map incl
      (MvPolynomial.C ((Polynomial.X : Polynomial ℂ) ^ 4) * Q))).eval v ≠ 0
    rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_C, zero_mul, zero_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
    have hx : incl (Polynomial.X ^ 4) ≠ 0 := by
      change (((Polynomial.X : Polynomial ℂ) ^ 4 : Polynomial ℂ) : ℂ⟦X⟧) ≠ 0
      rw [Polynomial.coe_pow, Polynomial.coe_X]
      exact pow_ne_zero _ X_ne_zero
    exact mul_ne_zero hx hsep
  apply rawPutDifferenceSector_equation_ne_zero ρ hsq base hbase hc R' ⟨i, hSep⟩
  change (MvPolynomial.map incl R).eval₂ C _ = 0
  rw [MvPolynomial.eval₂_map]
  exact hRaw

end AmericanPut.Formal
