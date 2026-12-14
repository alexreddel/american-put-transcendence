import AmericanPut.Formal.MinimalEquation
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.Derivation.DifferentialRing

/-!
# Differentially algebraic elements

The finite jets of a differentially algebraic element generate a differential
field once the highest derivative in a minimal polynomial relation has been
solved for. Conversely, the jets in a finitely generated differential field
are algebraically dependent. The resulting criterion gives the closure rules
needed for the transformations of the exercise boundary.
-/

namespace AmericanPut.DifferentialAlgebra

open Finset IntermediateField
open scoped Differential

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Differential K] [Differential L]
  [DifferentialAlgebra K L]

/-- The `n`th differential jet of `x`. -/
def jet (x : L) (n : ℕ) : L := (Differential.deriv^[n]) x

@[simp] theorem jet_zero (x : L) : jet x 0 = x := rfl

@[simp] theorem deriv_jet (x : L) (n : ℕ) : (jet x n)′ = jet x (n + 1) := by
  rw [jet, jet, Function.iterate_succ_apply']

/-- A differential algebraic relation uses a finite tuple of consecutive jets. -/
def IsDA (K : Type*) [Field K] [Algebra K L] (x : L) : Prop :=
  ∃ m : ℕ, ∃ P : MvPolynomial (Fin m) K,
    P ≠ 0 ∧ P.eval₂ (algebraMap K L) (fun i ↦ jet x i.val) = 0

/-- A subfield is stable under the ambient derivation. -/
def DerivationStable (F : IntermediateField K L) : Prop :=
  ∀ ⦃a : L⦄, a ∈ F → a′ ∈ F

omit [Differential K] [DifferentialAlgebra K L] in
/-- A derivation-stable field inherits the ambient derivation. -/
@[instance_reducible]
noncomputable def DerivationStable.inducedDifferential {F : IntermediateField K L}
    (hF : DerivationStable F) : Differential F where
  deriv :=
    let d : F →+ F :=
      { toFun := fun x ↦ ⟨x.val′, hF x.prop⟩
        map_zero' := Subtype.ext (map_zero Differential.deriv)
        map_add' := fun a b ↦ Subtype.ext (map_add Differential.deriv a.val b.val) }
    Derivation.mk' d.toIntLinearMap (fun a b ↦ Subtype.ext
      (Differential.deriv.leibniz a.val b.val))

omit [Differential K] [DifferentialAlgebra K L] in
theorem DerivationStable.inducedDifferentialAlgebra {F : IntermediateField K L}
    (hF : DerivationStable F) :
    letI := hF.inducedDifferential
    DifferentialAlgebra F L := by
  let := hF.inducedDifferential
  exact ⟨fun _ ↦ rfl⟩

theorem DerivationStable.adjoin {s : Set L}
    (hs : ∀ a ∈ s, a′ ∈ adjoin K s) : DerivationStable (adjoin K s) := by
  intro a ha
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha => exact hs a ha
  | algebraMap a => rw [deriv_algebraMap]; exact IntermediateField.algebraMap_mem _ _
  | add a b ha hb hDa hDb => exact (map_add Differential.deriv a b).symm ▸ add_mem hDa hDb
  | inv a ha hDa =>
    rw [(Differential.deriv (R := L)).leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem ha) _)) hDa
  | mul a b ha hb hDa hDb =>
    rw [Differential.deriv.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha hDb) (mul_mem hb hDa)

theorem DerivationStable.sup {F G : IntermediateField K L}
    (hF : DerivationStable F) (hG : DerivationStable G) :
    DerivationStable (F ⊔ G) := by
  have h : IntermediateField.adjoin K ((F : Set L) ∪ (G : Set L)) = F ⊔ G := by
    simp only [adjoin_union, adjoin_self]
  rw [← h]
  refine DerivationStable.adjoin (fun a ha ↦ ?_)
  rw [h]
  exact ha.elim (fun ha ↦ (show F ≤ F ⊔ G from le_sup_left) (hF ha))
    (fun ha ↦ (show G ≤ F ⊔ G from le_sup_right) (hG ha))

theorem DerivationStable.bot : DerivationStable (⊥ : IntermediateField K L) := by
  intro a ha
  obtain ⟨k, rfl⟩ := mem_bot.mp ha
  rw [deriv_algebraMap]
  exact IntermediateField.algebraMap_mem _ _

omit [Differential K] [DifferentialAlgebra K L] in
theorem DerivationStable.jet_mem {F : IntermediateField K L}
    (hF : DerivationStable F) {x : L} (hx : x ∈ F) (n : ℕ) : jet x n ∈ F := by
  induction n with
  | zero => simpa only [jet_zero] using hx
  | succ n ih => rw [← deriv_jet]; exact hF ih

omit [Differential K] [DifferentialAlgebra K L] in
private theorem algebraicIndependent_fin_of_not_isDA {x : L} (hx : ¬ IsDA K x) (m : ℕ) :
    AlgebraicIndependent K (fun i : Fin m ↦ jet x i.val) := by
  intro p q heq
  by_contra hpq
  apply hx
  refine ⟨m, p - q, sub_ne_zero.mpr hpq, ?_⟩
  change MvPolynomial.aeval (fun i : Fin m ↦ jet x i.val) (p - q) = 0
  rw [map_sub, heq, sub_self]

omit [Differential K] [DifferentialAlgebra K L] in
theorem isDA_iff_not_algebraicIndependent {x : L} :
    IsDA K x ↔ ¬AlgebraicIndependent K (jet x) := by
  constructor
  · rintro ⟨m, P, hP, heq⟩ h
    have hfin := h.comp (fun i : Fin m ↦ i.val) Fin.val_injective
    have hz := hfin (show MvPolynomial.aeval (fun i : Fin m ↦ jet x i.val) P =
      MvPolynomial.aeval (fun i : Fin m ↦ jet x i.val) 0 by
        simpa only [MvPolynomial.aeval_def, map_zero] using heq)
    exact hP hz
  · intro hx
    by_contra h
    apply hx
    refine algebraicIndependent_of_finite_type (fun s hs ↦ ?_)
    obtain ⟨m, hm⟩ := hs.bddAbove
    let g (i : s) : Fin (m + 1) := ⟨i.val, Nat.lt_succ_of_le (hm i.prop)⟩
    exact (algebraicIndependent_fin_of_not_isDA h (m + 1)).comp g
      (fun i j hij ↦ Subtype.ext (congrArg Fin.val hij))

omit [Differential K] [DifferentialAlgebra K L] in
theorem IsDA.of_finitely_generated_stable_field
    {F : IntermediateField K L} (hFG : F.FG) (hF : DerivationStable F)
    {x : L} (hx : x ∈ F) : IsDA K x := by
  rw [isDA_iff_not_algebraicIndependent]
  intro h
  have : Algebra.EssFiniteType K F := essFiniteType_iff.mpr hFG
  let a (n : ℕ) : F := ⟨jet x n, hF.jet_mem hx n⟩
  have ha : AlgebraicIndependent K a := by
    intro p q hpq
    apply h
    have hpq' := congrArg F.val.toRingHom hpq
    have hcomp : F.val.toRingHom.comp (algebraMap K F) = algebraMap K L :=
      RingHom.ext F.val.commutes
    have hval (n : ℕ) : F.val.toRingHom (a n) = jet x n := rfl
    simpa only [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, hcomp,
      Function.comp_def, hval] using hpq'
  have := finite_of_algebraicIndependent ha
  exact not_finite ℕ

omit [Differential K] [DifferentialAlgebra K L] in
private theorem exists_highest_relation [CharZero K] {x : L} (hx : IsDA K x) :
    ∃ n : ℕ, ∃ P : MvPolynomial (Fin (n + 1)) K,
      P.eval₂ (algebraMap K L) (fun i ↦ jet x i.val) = 0 ∧
      (MvPolynomial.pderiv (Fin.last n) P).eval₂ (algebraMap K L)
        (fun i ↦ jet x i.val) ≠ 0 := by
  classical
  let rel (m : ℕ) := ∃ P : MvPolynomial (Fin m) K,
    P ≠ 0 ∧ P.eval₂ (algebraMap K L) (fun i ↦ jet x i.val) = 0
  change ∃ m, rel m at hx
  have hmin := Nat.find_spec hx
  have h0 : Nat.find hx ≠ 0 := by
    intro hz
    rw [hz] at hmin
    obtain ⟨P, hp, he⟩ := hmin
    have hi : AlgebraicIndependent K (fun i : Fin 0 ↦ jet x i.val) :=
      algebraicIndependent_empty_type_iff.mpr (algebraMap K L).injective
    apply hp
    apply hi
    simpa only [MvPolynomial.aeval_def, map_zero] using he
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [hn] at hmin
  have hprev : ¬ rel n := Nat.find_min hx (by omega)
  let v (i : Fin (n + 1)) := jet x i.val
  let relDegree (d : ℕ) := ∃ P : MvPolynomial (Fin (n + 1)) K,
    P.totalDegree = d ∧ P ≠ 0 ∧ P.eval₂ (algebraMap K L) v = 0
  have hrd : ∃ d, relDegree d := by
    obtain ⟨P, hp, he⟩ := hmin
    exact ⟨_, P, rfl, hp, he⟩
  obtain ⟨P, hdeg, hp, he⟩ := Nat.find_spec hrd
  have hlast : Fin.last n ∈ P.vars := by
    by_contra h
    have hs : (P.vars : Set (Fin (n + 1))) ⊆ Set.range (Fin.castSucc : Fin n → Fin (n + 1)) := by
      intro i hi
      have hiv : i.val < n := by
        by_contra! hil
        have hEq : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
        exact h (hEq ▸ hi)
      exact ⟨⟨i.val, hiv⟩, rfl⟩
    obtain ⟨Q, hQ⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P _
      (Fin.castSucc_injective n) hs
    apply hprev
    refine ⟨Q, ?_, ?_⟩
    · intro hz
      exact hp (by rw [← hQ, hz, map_zero])
    · rw [← hQ, MvPolynomial.eval₂_rename] at he
      exact he
  have hpd : MvPolynomial.pderiv (Fin.last n) P ≠ 0 := by
    obtain ⟨e, heP, he⟩ := (MvPolynomial.mem_vars_iff_mem_support (Fin.last n)).mp hlast
    let e' := e - Finsupp.single (Fin.last n) 1
    have hi : e (Fin.last n) ≠ 0 := Finsupp.mem_support_iff.mp he
    have hsum : e' + Finsupp.single (Fin.last n) 1 = e :=
      Finsupp.sub_add_single_one_cancel hi
    intro hz
    have hcoef := congrArg (fun Q : MvPolynomial (Fin (n + 1)) K ↦ Q.coeff e') hz
    simp only [MvPolynomial.coeff_pderiv, hsum, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hcoef
    exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp heP)
      (by exact_mod_cast Nat.succ_ne_zero (e' (Fin.last n)))) hcoef
  refine ⟨n, P, he, fun hz ↦ ?_⟩
  have hd := AmericanPut.Formal.pderiv_totalDegree_lt hpd
  rw [hdeg] at hd
  exact Nat.find_min hrd hd ⟨_, rfl, hpd, hz⟩

omit [Differential K] [Differential L] [DifferentialAlgebra K L] in
private theorem eval₂_mem {ι : Type*} (F : IntermediateField K L) {v : ι → L}
    (hv : ∀ i, v i ∈ F) (P : MvPolynomial ι K) :
    P.eval₂ (algebraMap K L) v ∈ F := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.eval₂_C]; exact F.algebraMap_mem _
  | add p q hp hq => rw [MvPolynomial.eval₂_add]; exact F.add_mem hp hq
  | mul_X p i hp => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact F.mul_mem hp (hv i)

private theorem deriv_eval₂_sub_partial_sum_mem {ι : Type*} [Fintype ι]
    (F : IntermediateField K L) {v : ι → L} (hv : ∀ i, v i ∈ F) (P : MvPolynomial ι K) :
    (P.eval₂ (algebraMap K L) v)′ -
      ∑ j : ι, (MvPolynomial.pderiv j P).eval₂ (algebraMap K L) v * (v j)′ ∈ F := by
  classical
  let ev := MvPolynomial.eval₂Hom (algebraMap K L) v
  change (ev P)′ - ∑ j : ι, ev (MvPolynomial.pderiv j P) * (v j)′ ∈ F
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [ev, MvPolynomial.eval₂Hom_C, deriv_algebraMap, MvPolynomial.pderiv_C,
      map_zero, zero_mul, sum_const_zero, sub_zero]
    exact F.algebraMap_mem r′
  | add p q hp hq =>
    convert F.add_mem hp hq using 1
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    have hXi : ev (MvPolynomial.X i) = v i := MvPolynomial.eval₂_X ..
    have hsingle : ∑ j : ι, ev p * ev (MvPolynomial.pderiv j (MvPolynomial.X i)) *
        (v j)′ = ev p * (v i)′ := by
      rw [sum_eq_single i]
      · simp
      · intro j _ h
        rw [MvPolynomial.pderiv_X_of_ne h.symm, map_zero, mul_zero, zero_mul]
      · simp
    convert F.mul_mem (hv i) hp using 1
    simp only [map_mul, hXi, Differential.deriv.leibniz, smul_eq_mul,
      MvPolynomial.pderiv_mul, map_add, add_mul, sum_add_distrib, hsingle]
    rw [mul_sub, mul_sum]
    have hsum : (∑ j : ι, ev (MvPolynomial.pderiv j p) * v i * (v j)′) =
        ∑ j : ι, v i * (ev (MvPolynomial.pderiv j p) * (v j)′) := by
      apply sum_congr rfl
      intro j _
      ring
    rw [hsum]
    ring

private theorem highest_jet_deriv_mem {n : ℕ} {x : L} (F : IntermediateField K L)
    (hv : ∀ i ≤ n, jet x i ∈ F) (P : MvPolynomial (Fin (n + 1)) K)
    (he : P.eval₂ (algebraMap K L) (fun i ↦ jet x i.val) = 0)
    (hs : (MvPolynomial.pderiv (Fin.last n) P).eval₂ (algebraMap K L)
      (fun i ↦ jet x i.val) ≠ 0) :
    jet x (n + 1) ∈ F := by
  classical
  let v (i : Fin (n + 1)) := jet x i.val
  let p (i : Fin (n + 1)) := (MvPolynomial.pderiv i P).eval₂ (algebraMap K L) v
  have hvals (i : Fin (n + 1)) : v i ∈ F := hv i (Nat.le_of_lt_succ i.isLt)
  have hpartial (i : Fin (n + 1)) : p i ∈ F := eval₂_mem F hvals _
  have hres := deriv_eval₂_sub_partial_sum_mem F hvals P
  rw [he, map_zero, zero_sub] at hres
  have hsum : (∑ j : Fin (n + 1), p j * (v j)′) ∈ F := by
    simpa only [neg_neg] using F.neg_mem hres
  let i := Fin.last n
  let u := Finset.univ.erase i
  have hlow : (∑ j ∈ u, p j * (v j)′) ∈ F := by
    apply F.sum_mem
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hval : j.val < n := by
      by_contra! h
      apply hne
      exact Fin.ext (by have := j.isLt; change j.val = n; omega)
    apply F.mul_mem (hpartial j)
    change (jet x j.val)′ ∈ F
    rw [deriv_jet]
    exact hv _ (by omega)
  have htop : p i * (v i)′ ∈ F := by
    have hh := F.sub_mem hsum hlow
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_left] at hh
    exact hh
  have hdiv := F.div_mem htop (hpartial i)
  rw [mul_comm, mul_div_cancel_right₀ _ hs] at hdiv
  change (jet x n)′ ∈ F at hdiv
  rwa [deriv_jet] at hdiv

/-- A differentially algebraic element in characteristic zero is contained in a finitely
generated differential subfield. -/
theorem IsDA.exists_finitely_generated_stable_field [CharZero K] {x : L} (hx : IsDA K x) :
    ∃ F : IntermediateField K L, F.FG ∧ DerivationStable F ∧ x ∈ F := by
  obtain ⟨n, P, he, hs⟩ := exists_highest_relation hx
  let s := Set.range (fun i : Fin (n + 1) ↦ jet x i.val)
  let F := adjoin K s
  have hFG : F.FG := fg_adjoin_of_finite (Set.finite_range _)
  have hv (i : ℕ) (hi : i ≤ n) : jet x i ∈ F :=
    subset_adjoin _ _ ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
  have htop : jet x (n + 1) ∈ F := highest_jet_deriv_mem F hv P he hs
  refine ⟨F, hFG, DerivationStable.adjoin ?_, hv 0 (Nat.zero_le n)⟩
  rintro _ ⟨i, rfl⟩
  rw [deriv_jet]
  by_cases hi : i.val < n
  · exact hv _ (by omega)
  · have heq : i.val = n := by have := i.isLt; omega
    rw [heq]
    exact htop

theorem isDA_iff_finitely_generated_stable_field [CharZero K] {x : L} :
    IsDA K x ↔ ∃ F : IntermediateField K L, F.FG ∧ DerivationStable F ∧ x ∈ F :=
  ⟨IsDA.exists_finitely_generated_stable_field,
    fun ⟨_, hFG, hF, hx⟩ ↦ IsDA.of_finitely_generated_stable_field hFG hF hx⟩

namespace IsDA

theorem algebraMap (a : K) : IsDA K (algebraMap K L a) :=
  of_finitely_generated_stable_field fg_bot DerivationStable.bot (mem_bot.mpr ⟨a, rfl⟩)

variable [CharZero K]

theorem map₂ {x y : L} (hx : IsDA K x) (hy : IsDA K y) (f : L → L → L)
    (hf : ∀ F : IntermediateField K L, ∀ a ∈ F, ∀ b ∈ F, f a b ∈ F) : IsDA K (f x y) := by
  obtain ⟨F, hFG, hF, hx⟩ := hx.exists_finitely_generated_stable_field
  obtain ⟨G, hGG, hG, hy⟩ := hy.exists_finitely_generated_stable_field
  apply of_finitely_generated_stable_field (fg_sup hFG hGG) (hF.sup hG)
  exact hf (F ⊔ G) x ((show F ≤ F ⊔ G from le_sup_left) hx)
    y ((show G ≤ F ⊔ G from le_sup_right) hy)

theorem add {x y : L} (hx : IsDA K x) (hy : IsDA K y) : IsDA K (x + y) :=
  hx.map₂ hy (· + ·) (fun F _ ha _ hb ↦ F.add_mem ha hb)

theorem sub {x y : L} (hx : IsDA K x) (hy : IsDA K y) : IsDA K (x - y) :=
  hx.map₂ hy (· - ·) (fun F _ ha _ hb ↦ F.sub_mem ha hb)

theorem mul {x y : L} (hx : IsDA K x) (hy : IsDA K y) : IsDA K (x * y) :=
  hx.map₂ hy (· * ·) (fun F _ ha _ hb ↦ F.mul_mem ha hb)

theorem div {x y : L} (hx : IsDA K x) (hy : IsDA K y) : IsDA K (x / y) :=
  hx.map₂ hy (· / ·) (fun F _ ha _ hb ↦ F.div_mem ha hb)

theorem map {x : L} (hx : IsDA K x) (f : L → L)
    (hf : ∀ F : IntermediateField K L, DerivationStable F → ∀ a ∈ F, f a ∈ F) :
    IsDA K (f x) := by
  obtain ⟨F, hFG, hF, hx⟩ := hx.exists_finitely_generated_stable_field
  exact of_finitely_generated_stable_field hFG hF (hf F hF x hx)

theorem inv {x : L} (hx : IsDA K x) : IsDA K x⁻¹ :=
  hx.map (·⁻¹) (fun F _ _ ha ↦ F.inv_mem ha)

theorem neg {x : L} (hx : IsDA K x) : IsDA K (-x) :=
  hx.map (-·) (fun F _ _ ha ↦ F.neg_mem ha)

theorem deriv {x : L} (hx : IsDA K x) : IsDA K x′ :=
  hx.map (Differential.deriv (R := L)) (fun _ hF _ ha ↦ hF ha)

/-- A solution of a first-order linear differential equation with differentially algebraic
coefficients is differentially algebraic. -/
theorem of_deriv_eq_mul_add {x a b : L} (ha : IsDA K a) (hb : IsDA K b)
    (hx : x′ = a * x + b) : IsDA K x := by
  obtain ⟨F, hFG, hF, ha⟩ := ha.exists_finitely_generated_stable_field
  obtain ⟨G, hGG, hG, hb⟩ := hb.exists_finitely_generated_stable_field
  let H := F ⊔ G
  have hH : DerivationStable H := hF.sup hG
  have hHFG : H.FG := fg_sup hFG hGG
  let J := IntermediateField.adjoin K ((H : Set L) ∪ {x})
  have hHJ : H ≤ J := by
    change H ≤ IntermediateField.adjoin K ((H : Set L) ∪ {x})
    rw [adjoin_union, adjoin_self]
    exact le_sup_left
  have hX : x ∈ J := subset_adjoin _ _ (Or.inr rfl)
  have hJFG : J.FG := by
    change (IntermediateField.adjoin K ((H : Set L) ∪ {x})).FG
    rw [adjoin_union, adjoin_self]
    exact fg_sup hHFG (fg_adjoin_of_finite (Set.finite_singleton x))
  apply of_finitely_generated_stable_field hJFG _ hX
  apply DerivationStable.adjoin
  intro k hk
  rcases hk with hk | (rfl : k = x)
  · exact hHJ (hH hk)
  · rw [hx]
    exact J.add_mem (J.mul_mem (hHJ ((show F ≤ H from le_sup_left) ha)) hX)
      (hHJ ((show G ≤ H from le_sup_right) hb))

theorem of_deriv_eq_mul {x a : L} (ha : IsDA K a) (hx : x′ = a * x) : IsDA K x := by
  have hzero : IsDA K (0 : L) := by
    simpa only [map_zero] using algebraMap (L := L) (0 : K)
  exact of_deriv_eq_mul_add ha hzero (by simpa only [add_zero] using hx)

omit [CharZero K] [Differential K] [DifferentialAlgebra K L] in
/-- A primitive of a differentially algebraic element is differentially algebraic.
This direction holds without a characteristic-zero assumption. -/
theorem primitive {x : L} (hx : IsDA K x′) : IsDA K x := by
  obtain ⟨m, P, hP, he⟩ := hx
  let s : Fin m → Fin (m + 1) := Fin.succ
  refine ⟨m + 1, MvPolynomial.rename s P, ?_, ?_⟩
  · intro hz
    apply hP
    apply MvPolynomial.rename_injective (R := K) s (Fin.succ_injective m)
    rw [hz, map_zero]
  · rw [MvPolynomial.eval₂_rename]
    have hval (i : Fin m) : jet x ((s i).val) = jet x′ i.val := by
      rw [jet, jet, Fin.val_succ, Function.iterate_succ_apply]
    simpa only [Function.comp_def, hval] using he

end IsDA

end AmericanPut.DifferentialAlgebra
