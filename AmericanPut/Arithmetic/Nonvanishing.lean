import AmericanPut.Arithmetic.Reduction
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Integral

/-!
# Eventual nonvanishing of the prime divided difference

For algebraic parameters, choose integer multiples of the parameter and of the
inverse of its squared difference from one that are algebraic integers. At any
prime greater than these denominators, localize the ring of algebraic integers at
a maximal ideal over the prime and reduce to its residue field. For transcendental
parameters, use polynomial evaluation over the relative algebraic closure of ℚ.
-/

namespace AmericanPut.Arithmetic

universe u

variable {F : Type u} [Field F] [CharZero F]

omit [CharZero F] in
private theorem offset_integral {x : F} {m : ℕ} (hx : x ^ 2 = -(m : F)) : IsIntegral ℤ x := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.C (m : ℤ), Polynomial.monic_X_pow_add_C _ (by decide), ?_⟩
  simp [hx]

private theorem exists_int_multiple {x : F} (hx : IsAlgebraic ℚ x) :
    ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : F) * x) := by
  have hx' := (IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr hx
  obtain ⟨d, hd, hxd⟩ := hx'.exists_integral_multiple
  exact ⟨d, hd, by simpa only [Algebra.smul_def, algebraMap_int_eq, Int.coe_castRingHom] using hxd⟩

private theorem exists_reduction (p : ℕ) (hp : Nat.Prime p) :
    ∃ (A : Subring F) (k : Type u) (_ : Field k) (_ : A →+* k),
      (p : k) = 0 ∧
      (∀ d : ℤ, ¬ (p : ℤ) ∣ d → (d : F)⁻¹ ∈ A) ∧
      (∀ x : F, IsIntegral ℤ x → x ∈ A) := by
  let O := integralClosure ℤ F
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpℤ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : P.IsPrime := (Ideal.span_singleton_prime hpℤ.ne_zero).mpr hpℤ
  have hker : RingHom.ker (algebraMap ℤ O) ≤ P := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ O)]
    exact bot_le
  obtain ⟨Q, hQ, hover⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := O) P hker
  let L := Localization.AtPrime Q
  have hu (x : Q.primeCompl) : IsUnit (O.val x : F) := by
    apply isUnit_iff_ne_zero.mpr
    intro he
    exact x.prop ((Subtype.ext he : x.val = 0) ▸ Q.zero_mem)
  let f : L →+* F := IsLocalization.lift hu
  have hf (x : O) : f (algebraMap O L x) = x := IsLocalization.lift_eq hu x
  have hfi : Function.Injective f := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    intro a b
    change _ ↔ (a : F) = (b : F)
    exact ⟨fun h ↦ by rw [← hf a, ← hf b, h], fun h ↦ congrArg (algebraMap O L) (Subtype.ext h)⟩
  let A := f.range
  let e : L ≃+* A := RingEquiv.ofBijective f.rangeRestrict
    ⟨RingHom.injective_codRestrict.mpr hfi, f.rangeRestrict_surjective⟩
  let J := IsLocalRing.maximalIdeal L
  let k := L ⧸ J
  let _ : Field k := Ideal.Quotient.field J
  let χ : A →+* k := (Ideal.Quotient.mk J).comp e.symm.toRingHom
  refine ⟨A, k, inferInstance, χ, ?_, ?_, ?_⟩
  · rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem,
      ← map_natCast (algebraMap O L)]
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff L Q _).mpr
    rw [← Int.cast_natCast]
    change (p : ℤ) ∈ Q.under ℤ
    rw [hover]
    exact Ideal.subset_span (Set.mem_singleton _)
  · intro d hd
    have hdQ : (d : O) ∉ Q := by
      change d ∉ Q.under ℤ
      rw [hover]
      exact fun h ↦ hd (Ideal.mem_span_singleton.mp h)
    let d' : Q.primeCompl := ⟨(d : O), hdQ⟩
    refine ⟨IsLocalization.mk' L 1 d', ?_⟩
    have h := congrArg f (IsLocalization.mk'_spec L 1 d')
    simp only [map_mul, hf, map_one] at h
    exact eq_inv_of_mul_eq_one_left h
  · intro x hx
    exact ⟨algebraMap O L ⟨x, hx⟩, hf _⟩

private theorem eventually_primeQuotient_ne_zero_of_algebraic (ρ : F) (offset : ℕ → F)
    (hosq : ∀ m, offset m ^ 2 = -(m : F)) (hρsq : ρ ^ 2 ≠ 1) (hρ : IsAlgebraic ℚ ρ) :
    ∃ N : ℕ, ∀ p : ℕ, Nat.Prime p → N ≤ p → primeQuotient ρ offset p ≠ 0 := by
  have hρinv : IsAlgebraic ℚ (ρ ^ 2 - 1)⁻¹ := ((hρ.pow 2).sub isAlgebraic_one).inv
  obtain ⟨d₁, hd₁, hi₁⟩ := exists_int_multiple hρ
  obtain ⟨d₂, hd₂, hi₂⟩ := exists_int_multiple hρinv
  refine ⟨max 3 (max d₁.natAbs d₂.natAbs + 1), fun p hp hN ↦ ?_⟩
  obtain ⟨A, k, _, χ, hpχ, hi, hint⟩ := exists_reduction (F := F) p hp
  have hd (d : ℤ) (hd : d ≠ 0) (hlt : d.natAbs < p) : ¬ (p : ℤ) ∣ d := by
    intro h
    exact hlt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Int.natCast_dvd.mp h))
  have h₁ : d₁.natAbs < p := by omega
  have h₂ : d₂.natAbs < p := by omega
  have hmem (x : F) (d : ℤ) (hd₀ : d ≠ 0) (hdp : ¬ (p : ℤ) ∣ d)
      (hx : IsIntegral ℤ ((d : F) * x)) : x ∈ A := by
    have h := mul_mem (hi d hdp) (hint _ hx)
    rwa [← mul_assoc, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hd₀), one_mul] at h
  refine primeQuotient_ne_zero_of_reduction χ hp (by omega) hpχ ?_
    (hmem ρ d₁ hd₁ (hd d₁ hd₁ h₁) hi₁)
    (fun m ↦ hint _ (offset_integral (hosq m))) hosq (sub_ne_zero.mpr hρsq)
    (hmem _ d₂ hd₂ (hd d₂ hd₂ h₂) hi₂)
  intro n hn
  simpa only [Int.cast_natCast] using hi (n : ℤ) (fun h ↦ hn (Int.natCast_dvd_natCast.mp h))

/-- For every parameter with `ρ ^ 2 ≠ 1`, the prime divided difference is nonzero at
all sufficiently large primes. The offsets only have to satisfy their square identities. -/
theorem eventually_primeQuotient_ne_zero (ρ : F) (offset : ℕ → F)
    (hosq : ∀ m, offset m ^ 2 = -(m : F)) (hρsq : ρ ^ 2 ≠ 1) :
    ∃ N : ℕ, ∀ p : ℕ, Nat.Prime p → N ≤ p → primeQuotient ρ offset p ≠ 0 := by
  by_cases hρ : IsAlgebraic ℚ ρ
  · exact eventually_primeQuotient_ne_zero_of_algebraic ρ offset hosq hρsq hρ
  · obtain ⟨N, hN⟩ := eventually_primeQuotient_ne_zero_of_algebraic (0 : F) offset hosq
      (by simp) isAlgebraic_zero
    refine ⟨N, fun p hp hNp hzero ↦ ?_⟩
    let E := algebraicClosure ℚ F
    let offE (m : ℕ) : E := ⟨offset m, mem_algebraicClosure_iff'.mpr
      ((offset_integral (hosq m)).tower_top (A := ℚ))⟩
    let P : Polynomial E := primeQuotient Polynomial.X (Polynomial.C ∘ offE) p
    have heval (x : F) : Polynomial.aeval x P = primeQuotient x offset p := by
      have h := map_primeQuotient ((Polynomial.aeval x : Polynomial E →ₐ[E] F).restrictScalars ℚ)
        Polynomial.X (Polynomial.C ∘ offE) p
      simpa [P, Function.comp_def, offE] using h
    have hP : P ≠ 0 := by
      intro hz
      apply hN p hp hNp
      rw [← heval 0, hz, map_zero]
    exact hρ ((show IsAlgebraic E ρ from ⟨P, hP, (heval ρ).trans hzero⟩).restrictScalars_of_isIntegral ℚ)

end AmericanPut.Arithmetic
