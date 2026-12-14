import AmericanPut.Arithmetic.Recurrence
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Nonvanishing by reduction at a prime

The proof works with a subring of the coefficient field and a reduction homomorphism
to a field in which the prime vanishes. Even though `α (p - 1)` can lie outside
the subring, `p * α (p - 1)` and `p * Bₚ` lie inside and have the same nonzero residue.
-/

open Finset

namespace AmericanPut.Arithmetic

section ReductionGraph

variable {F k : Type*} [CommRing F] [CommRing k] {A : Subring F}

private def residueGraph (χ : A →+* k) : Subring (F × k) := (A.subtype.prod χ).range

private abbrev Reduces (χ : A →+* k) (x : F) (y : k) : Prop := (x, y) ∈ residueGraph χ

private theorem Reduces.from_mem (χ : A →+* k) {x : F} (hx : x ∈ A) :
    Reduces χ x (χ ⟨x, hx⟩) := ⟨⟨x, hx⟩, rfl⟩

private theorem Reduces.exists_of_mem (χ : A →+* k) {x : F} (hx : x ∈ A) :
    ∃ y, Reduces χ x y := ⟨_, Reduces.from_mem χ hx⟩

private theorem Reduces.unique {χ : A →+* k} {x : F} {y z : k}
    (hy : Reduces χ x y) (hz : Reduces χ x z) : y = z := by
  obtain ⟨a, ha⟩ := hy
  obtain ⟨b, hb⟩ := hz
  have hab : a = b := Subtype.ext ((congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm)
  exact (congrArg Prod.snd ha).symm.trans ((congrArg χ hab).trans (congrArg Prod.snd hb))

private theorem Reduces.nat_cast (χ : A →+* k) (n : ℕ) : Reduces χ (n : F) (n : k) := by
  exact natCast_mem (residueGraph χ) n

private theorem Reduces.int_cast (χ : A →+* k) (n : ℤ) : Reduces χ (n : F) (n : k) := by
  exact intCast_mem (residueGraph χ) n

private theorem Reduces.add {χ : A →+* k} {a b : F} {x y : k}
    (ha : Reduces χ a x) (hb : Reduces χ b y) : Reduces χ (a + b) (x + y) := add_mem ha hb

private theorem Reduces.sub {χ : A →+* k} {a b : F} {x y : k}
    (ha : Reduces χ a x) (hb : Reduces χ b y) : Reduces χ (a - b) (x - y) := sub_mem ha hb

private theorem Reduces.mul {χ : A →+* k} {a b : F} {x y : k}
    (ha : Reduces χ a x) (hb : Reduces χ b y) : Reduces χ (a * b) (x * y) := mul_mem ha hb

private theorem Reduces.pow {χ : A →+* k} {a : F} {x : k}
    (ha : Reduces χ a x) (j : ℕ) : Reduces χ (a ^ j) (x ^ j) := pow_mem ha j

private theorem Reduces.power_difference {χ : A →+* k} {a b : F} {x y : k}
    (ha : Reduces χ a x) (hb : Reduces χ b y) (j : ℕ) :
    Reduces χ (powerDifference a b j) (powerDifference x y j) := by
  induction j using Nat.twoStepInduction with
  | zero => simpa only [powerDifference_zero, Nat.cast_zero] using Reduces.nat_cast χ 0
  | one => simpa only [powerDifference_one, Nat.cast_one] using Reduces.nat_cast χ 1
  | more j hj₀ hj₁ =>
    rw [powerDifference_succ_succ, powerDifference_succ_succ]
    exact (ha.mul hj₁).sub (hb.mul hj₀)

private theorem Reduces.sum {χ : A →+* k} {ι : Type*} {s : Finset ι} {f : ι → F} {g : ι → k}
    (h : ∀ i ∈ s, Reduces χ (f i) (g i)) : Reduces χ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty, Nat.cast_zero] using Reduces.nat_cast χ 0
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

end ReductionGraph

section Prime

variable {F k : Type*} [Field F] [CharZero F] [Field k]

omit [CharZero F] in
private theorem Reduces.ne_zero {A : Subring F} {χ : A →+* k} {a : F} {x : k}
    (ha : Reduces χ a x) (hai : a⁻¹ ∈ A) (h : a ≠ 0) : x ≠ 0 := by
  obtain ⟨y, hy⟩ := Reduces.exists_of_mem χ hai
  have hxy : Reduces χ 1 (x * y) := by simpa only [mul_inv_cancel₀ h] using ha.mul hy
  have he := hxy.unique (by simpa only [Nat.cast_one] using Reduces.nat_cast χ 1)
  exact left_ne_zero_of_mul (he ▸ one_ne_zero)

private theorem weight_two : weight F 2 = (2 : F)⁻¹ := by
  rw [weight_eq]
  norm_num [Nat.factorial, one_div]

private theorem mul_prime_weight {p : ℕ} (hp : Nat.Prime p) :
    (p : F) * weight F p = (-1) ^ p * ((p - 1).factorial : F)⁻¹ := by
  have hp' : p - 1 + 1 = p := by have := hp.pos; omega
  have hfac : p.factorial = p * (p - 1).factorial := by
    conv_lhs => rw [← hp', Nat.factorial_succ, hp']
  rw [weight_eq, hfac, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  have hn : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  calc
    _ = ((p : F) * (p : F)⁻¹) * ((-1) ^ p * ((p - 1).factorial : F)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]

private theorem mul_prime_weight_next {p : ℕ} (hp : Nat.Prime p) :
    (p : F) * weight F (p + 1) =
      (-1) ^ (p + 1) * ((p + 1 : ℕ) : F)⁻¹ * ((p - 1).factorial : F)⁻¹ := by
  have hp' : p - 1 + 1 = p := by have := hp.pos; omega
  have hfac : p.factorial = p * (p - 1).factorial := by
    conv_lhs => rw [← hp', Nat.factorial_succ, hp']
  rw [weight_eq, Nat.factorial_succ, hfac, Nat.cast_mul, Nat.cast_mul, div_eq_mul_inv,
    mul_inv_rev, mul_inv_rev]
  have hn : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  calc
    _ = ((p : F) * (p : F)⁻¹) *
        ((-1) ^ (p + 1) * ((p + 1 : ℕ) : F)⁻¹ * ((p - 1).factorial : F)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]

/-- Arithmetic part of the reduction argument, for any subring admitting the required reduction. -/
theorem primeQuotient_ne_zero_of_reduction {A : Subring F} (χ : A →+* k) {p : ℕ}
    (hp : Nat.Prime p) (hp₂ : 2 < p) (hpχ : (p : k) = 0)
    (hinv : ∀ d : ℕ, ¬ p ∣ d → (d : F)⁻¹ ∈ A) {ρ : F} {offset : ℕ → F}
    (hρ : ρ ∈ A) (ho : ∀ m, offset m ∈ A) (hosq : ∀ m, offset m ^ 2 = -(m : F))
    (hρsq : ρ ^ 2 - 1 ≠ 0) (hρinv : (ρ ^ 2 - 1)⁻¹ ∈ A) :
    primeQuotient ρ offset p ≠ 0 := by
  let a := alpha ρ offset
  obtain ⟨r, hr⟩ := Reduces.exists_of_mem χ hρ
  have hpR : Reduces χ (p : F) 0 := hpχ ▸ Reduces.nat_cast χ p
  have h1 : Reduces χ (1 : F) (1 : k) := by simpa only [Nat.cast_one] using Reduces.nat_cast χ 1
  have h2 : Reduces χ (2 : F) (2 : k) := Reduces.nat_cast χ 2
  have hneg : Reduces χ (-1 : F) (-1 : k) := by simpa using Reduces.int_cast χ (-1)
  have hweight (j : ℕ) (hj : j < p) : weight F j ∈ A := by
    rw [weight_eq, div_eq_mul_inv]
    exact mul_mem (pow_mem (neg_mem (one_mem A)) _) (hinv _ (fun h ↦ (hp.dvd_factorial.mp h).not_gt hj))
  have hlow (m : ℕ) (hm : m < p - 1) : a m ∈ A :=
    alpha_mem_of_weight A hρ m (fun i _ ↦ ho i) (fun j hj ↦ hweight j (by omega))
  have hp₁ : p - 1 + 1 = p := by omega
  have hfinv : ((p - 1).factorial : F)⁻¹ ∈ A :=
    hinv _ (fun h ↦ by have := hp.dvd_factorial.mp h; omega)
  obtain ⟨wf, hwf⟩ := Reduces.exists_of_mem χ hfinv
  have hwf_ne : wf ≠ 0 := hwf.ne_zero (by simp) (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (p - 1)))
  have hwp : Reduces χ ((p : F) * weight F p) ((-1) ^ p * wf) := by
    rw [mul_prime_weight hp]
    exact (hneg.pow p).mul hwf
  obtain ⟨wq, hwq⟩ := Reduces.exists_of_mem χ
    (hinv (p + 1) (fun h ↦ hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr h)))
  have hwp_succ : Reduces χ ((p : F) * weight F (p + 1)) ((-1) ^ (p + 1) * wq * wf) := by
    rw [mul_prime_weight_next hp]
    exact ((hneg.pow _).mul hwq).mul hwf
  obtain ⟨o, hor⟩ := Reduces.exists_of_mem χ (ho (p - 1))
  have hpn : (((p - 1 : ℕ) : k)) = -1 := by
    have hs : (p - 1 : ℕ) + 1 = p := hp₁
    have hc := congrArg (Nat.cast : ℕ → k) hs
    rw [Nat.cast_add, Nat.cast_one, hpχ] at hc
    exact eq_neg_of_add_eq_zero_left hc
  have hocomp : o ^ 2 = 1 := by
    have hl := hor.pow 2
    rw [hosq] at hl
    have hr' := (Reduces.nat_cast χ 0).sub (Reduces.nat_cast χ (p - 1))
    simp only [Nat.cast_zero, zero_sub, hpn, neg_neg] at hr'
    exact hl.unique hr'
  have hproduct : (r + o) * (r - o) = r ^ 2 - 1 := by
    calc
      _ = r ^ 2 - o ^ 2 := by ring
      _ = _ := by rw [hocomp]
  have hprod_ne : r ^ 2 - 1 ≠ 0 := ((hr.pow 2).sub h1).ne_zero hρinv hρsq
  have hr_ne : r + o ≠ 0 := left_ne_zero_of_mul (hproduct ▸ hprod_ne)
  let b := ((-1 : k) ^ p * wf) * (r + o) ^ (p - 1)
  have hb : b ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hwf_ne)
    (pow_ne_zero _ hr_ne)
  have ha : Reduces χ ((p : F) * a (p - 1)) b := by
    unfold a
    conv_lhs => rw [alpha_eq ρ offset (show 0 < p - 1 by omega), hp₁, mul_sum]
    let t (j : ℕ) := (p : F) * (weight F j * (ρ + offset (p - 1)) ^ (j - 1) *
      coeffAt a (p - 1) j)
    change Reduces χ (∑ j ∈ Icc 2 p, t j) b
    have hjp : p ∈ Icc 2 p := mem_Icc.mpr ⟨hp.two_le, le_rfl⟩
    rw [← sum_erase_add _ t hjp]
    have hregular : Reduces χ (∑ j ∈ (Icc 2 p).erase p, t j) 0 := by
      suffices h : Reduces χ (∑ j ∈ (Icc 2 p).erase p, t j) (∑ _j ∈ (Icc 2 p).erase p, 0) by
        simpa using h
      refine Reduces.sum fun j hj ↦ ?_
      have hne := (mem_erase.mp hj).1
      have hbounds := mem_Icc.mp (mem_erase.mp hj).2
      have hjlt : j < p := lt_of_le_of_ne hbounds.2 hne
      obtain ⟨v, hv⟩ := Reduces.exists_of_mem χ (hweight j hjlt)
      obtain ⟨c, hc⟩ := Reduces.exists_of_mem χ
        (coeffAt_mem A a (p - 1) j (fun m hm ↦ hlow m (by omega)))
      simpa [t] using hpR.mul ((hv.mul ((hr.add hor).pow (j - 1))).mul hc)
    have hleading : Reduces χ (t p) b := by
      have hc : coeffAt a (p - 1) p = 1 := by
        simpa only [hp₁] using coeffAt_top a (p - 1) (alpha_zero ρ offset)
      simpa only [t, b, hc, mul_one, mul_assoc] using hwp.mul ((hr.add hor).pow (p - 1))
    simpa only [zero_add] using hregular.add hleading
  have hD (j : ℕ) : Reduces χ (powerDifference (2 * ρ) (ρ ^ 2 + p) (j - 1))
      (powerDifference (2 * r) (r ^ 2) (j - 1)) := by
    simpa only [add_zero] using (h2.mul hr).power_difference ((hr.pow 2).add hpR) (j - 1)
  have hwp₂ : weight F 2 ∈ A := hweight 2 hp₂
  let u (j : ℕ) := (p : F) * (weight F j * powerDifference (2 * ρ) (ρ ^ 2 + p) (j - 1) *
    coeffAt a p j)
  have hB : Reduces χ ((p : F) * primeQuotient ρ offset p) b := by
    rw [primeQuotient, mul_sum]
    change Reduces χ (∑ j ∈ Icc 2 (p + 1), u j) b
    have htwo : 2 ∈ Icc 2 (p + 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [← sum_erase_add _ u htwo]
    have hregular : Reduces χ (∑ j ∈ (Icc 2 (p + 1)).erase 2, u j) 0 := by
      suffices h : Reduces χ (∑ j ∈ (Icc 2 (p + 1)).erase 2, u j)
          (∑ _j ∈ (Icc 2 (p + 1)).erase 2, 0) by simpa using h
      refine Reduces.sum fun j hj ↦ ?_
      have hne := (mem_erase.mp hj).1
      have hbounds := mem_Icc.mp (mem_erase.mp hj).2
      rcases lt_trichotomy j p with hjlt | he | hjgt
      · obtain ⟨v, hv⟩ := Reduces.exists_of_mem χ (hweight j hjlt)
        obtain ⟨c, hc⟩ := Reduces.exists_of_mem χ
          (coeffAt_mem A a p j (fun m hm ↦ hlow m (by omega)))
        simpa [u] using hpR.mul ((hv.mul (hD j)).mul hc)
      · subst j
        obtain ⟨c, hc⟩ := Reduces.exists_of_mem χ (hlow 1 (by omega))
        have hcoef : Reduces χ (coeffAt a p p) 0 := by
          rw [coeffAt_next a p (alpha_zero ρ offset)]
          simpa only [zero_mul] using hpR.mul hc
        simpa only [u, mul_assoc, mul_zero] using (hwp.mul (hD p)).mul hcoef
      · have hj' : j = p + 1 := by omega
        subst j
        have hDp : Reduces χ (powerDifference (2 * ρ) (ρ ^ 2 + p) (p + 1 - 1)) 0 := by
          have hDD : powerDifference (2 * r) (r ^ 2) p = 0 := by
            conv_lhs => rw [← hp₁, powerDifference_repeated]
            rw [hp₁, hpχ, zero_mul]
          simpa only [add_tsub_cancel_right, hDD] using hD (p + 1)
        simpa only [u, coeffAt_top a p (alpha_zero ρ offset), mul_one, mul_assoc, mul_zero]
          using hwp_succ.mul hDp
    have hleading : Reduces χ (u 2) b := by
      let c := coeffAt (fun m ↦ if m = p - 1 then 0 else a m) p 2
      have hcA : c ∈ A := by
        refine coeffAt_mem A _ p 2 fun m hm ↦ ?_
        by_cases he : m = p - 1
        · simp [he]
        · simpa only [ite_eq_right he] using hlow m (by omega)
      have hcoef : coeffAt a p 2 = 2 * a (p - 1) + c := by
        simpa only [hp₁, c] using coeffAt_two a (show 0 < p - 1 by omega) (alpha_zero ρ offset)
      have hwt : weight F 2 * 2 = 1 := by rw [weight_two]; norm_num
      have hu : u 2 = (p : F) * a (p - 1) + (p : F) * (weight F 2 * c) := by
        dsimp only [u]
        rw [powerDifference_one, mul_one, hcoef, mul_add, mul_add,
          ← mul_assoc (weight F 2), hwt, one_mul]
      obtain ⟨v, hv⟩ := Reduces.exists_of_mem χ (mul_mem hwp₂ hcA)
      rw [hu]
      simpa only [zero_mul, add_zero] using ha.add (hpR.mul hv)
    simpa only [zero_add] using hregular.add hleading
  intro hzero
  rw [hzero, mul_zero] at hB
  have he := hB.unique (by simpa only [Nat.cast_zero] using Reduces.nat_cast χ 0)
  exact hb he

end Prime

end AmericanPut.Arithmetic
