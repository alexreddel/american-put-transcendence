import AmericanPut.Formal.Indicial
import AmericanPut.Formal.ShiftRecurrence
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Weighting the outer formal variable

If the sector of index `n` is normalized by `(c h^3)^(n + 1)`, restoring its
original scale is the combination of multiplying by `c h^3` and rescaling the
outer variable by `c h^3`. The normalized derivative intertwines with the
derivative on the original sectors. This file proves that a formal polynomial
relation descends to the normalized sectors with correspondingly weighted
polynomial variables.
-/

namespace AmericanPut.Formal

open PowerSeries
open scoped PowerSeries

variable {K : Type*} [Field K]

/-- The action of `∂t` on an unnormalized sector at outer index `n` when `∂t q = -q`. -/
noncomputable def rawSectorDeriv (n : ℕ) (f : K⟦X⟧) : K⟦X⟧ :=
  C (-(n : K)) * f - C ((1 : K) / 2) * (X ^ 3 * derivative f)

theorem sectorDeriv_eq_sub (n : ℕ) (f : K⟦X⟧) :
    sectorDeriv n f = C (-(n : K)) * f - normalizedMinusDt (3 * (n + 1)) f := by
  ext m
  simp only [sectorDeriv, normalizedMinusDt, coeff_mk, map_sub, coeff_C_mul]

/-- Restoring the factor `(c h^3)^(n+1)` intertwines the normalized and raw derivatives. -/
theorem rawSectorDeriv_mul_weight (c : K) (n : ℕ) (f : K⟦X⟧) :
    rawSectorDeriv n ((C c * X ^ 3) ^ (n + 1) * f) =
      (C c * X ^ 3) ^ (n + 1) * sectorDeriv n f := by
  have h (a : K) (k : ℕ) :
      C ((1 : K) / 2) * (X ^ 3 * derivative (C a * X ^ k * f)) =
        C a * (X ^ k * normalizedMinusDt k f) := by
    rw [mul_assoc, derivative.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul,
      X_pow_mul_normalizedMinusDt]
    ring
  rw [rawSectorDeriv, sectorDeriv_eq_sub, mul_sub, mul_pow, ← map_pow, ← pow_mul, h]
  ring

theorem iterate_rawSectorDeriv_mul_weight (c : K) (n j : ℕ) (f : K⟦X⟧) :
    ((rawSectorDeriv n)^[j]) ((C c * X ^ 3) ^ (n + 1) * f) =
      (C c * X ^ 3) ^ (n + 1) * ((sectorDeriv n)^[j]) f := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      rawSectorDeriv_mul_weight]

/-- The outer series of raw derivative jets. -/
noncomputable def rawSectorJets {m : ℕ} (a : ℕ → K⟦X⟧) (j : Fin m) : PowerSeries K⟦X⟧ :=
  mk fun n ↦ (rawSectorDeriv n)^[j.val] (a n)

theorem rawSectorJets_eq_rescale {m : ℕ} (c : K) (a : ℕ → K⟦X⟧) (j : Fin m) :
    rawSectorJets (fun n ↦ (C c * X ^ 3) ^ (n + 1) * a n) j =
      C (C c * X ^ 3) * (rescale (C c * X ^ 3)) (sectorJets a j) := by
  ext n : 1
  simp only [rawSectorJets, sectorJets, coeff_mk, coeff_C_mul, coeff_rescale]
  rw [iterate_rawSectorDeriv_mul_weight, pow_succ', mul_assoc]

/-- The sector weights multiply to the same factor in each convolution term
of the recursion, regardless of its arity. -/
theorem coeffAt_sector_weights {R : Type*} [CommRing R] (w : R) (a : ℕ → R)
    {n j : ℕ} (hj : j ≤ n + 1) :
    Arithmetic.coeffAt (fun m ↦ w ^ (m + 1) * a m) n j =
      w ^ (n + 1) * Arithmetic.coeffAt a n j := by
  have hmk : mk (fun m ↦ w ^ (m + 1) * a m) = C w * rescale w (mk a) := by
    ext m
    simp only [coeff_mk, coeff_C_mul, coeff_rescale, pow_succ', mul_assoc]
  simp only [Arithmetic.coeffAt, hmk, mul_pow, ← map_pow, coeff_C_mul, coeff_rescale]
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj]

/-- Scaling each jet variable by the same series `w`. -/
noncomputable def weightPolynomial {R ι : Type*} [CommRing R] (w : R) :
    MvPolynomial ι R →+* MvPolynomial ι R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j ↦ MvPolynomial.C w * MvPolynomial.X j)

theorem eval₂_weightPolynomial {R A ι : Type*} [CommRing R] [CommRing A]
    (f : R →+* A) (v : ι → A) (w : R) (P : MvPolynomial ι R) :
    (weightPolynomial w P).eval₂ f v = P.eval₂ f (fun j ↦ f w * v j) := by
  simp only [weightPolynomial, MvPolynomial.coe_eval₂Hom]
  rw [← MvPolynomial.coe_eval₂Hom f v, MvPolynomial.hom_eval₂]
  congr 1
  · ext r
    exact MvPolynomial.eval₂_C _ _ _
  · funext j
    simp

@[simp] theorem weightPolynomial_C {R ι : Type*} [CommRing R] (w a : R) :
    weightPolynomial (ι := ι) w (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [weightPolynomial]

@[simp] theorem weightPolynomial_X {R ι : Type*} [CommRing R] (w : R) (j : ι) :
    weightPolynomial w (MvPolynomial.X j) = MvPolynomial.C w * MvPolynomial.X j := by
  simp [weightPolynomial]

theorem pderiv_weightPolynomial {R ι : Type*} [CommRing R] (w : R)
    (P : MvPolynomial ι R) (i : ι) :
    MvPolynomial.pderiv i (weightPolynomial w P) =
      MvPolynomial.C w * weightPolynomial w (MvPolynomial.pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg, mul_add]
  | mul_X f j hf =>
    by_cases h : j = i
    · subst j
      simp only [map_mul, weightPolynomial_X, MvPolynomial.pderiv_mul, hf,
        MvPolynomial.pderiv_C, zero_mul, MvPolynomial.pderiv_X_self, mul_one,
        zero_add, map_add]
      ring
    · simp only [map_mul, weightPolynomial_X, MvPolynomial.pderiv_mul, hf,
        MvPolynomial.pderiv_C, zero_mul, MvPolynomial.pderiv_X_of_ne h,
        mul_zero, add_zero]
      ring

theorem rescale_constant {R : Type*} [CommRing R] (w a : R) :
    rescale w (C a) = C a := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

theorem rescale_injective_of_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {w : R} (hw : w ≠ 0) : Function.Injective (rescale w) := by
  intro f g h
  ext i
  have hh := congrArg (coeff i) h
  simp only [coeff_rescale] at hh
  exact mul_left_cancel₀ (pow_ne_zero _ hw) hh

/-- Evaluating on the raw jets is the rescaling of the weighted polynomial evaluated on the
normalized jets. -/
theorem eval₂_rawSectorJets_eq_rescale {m : ℕ} (c : K)
    (P : MvPolynomial (Fin m) K⟦X⟧) (a : ℕ → K⟦X⟧) :
    P.eval₂ C (rawSectorJets (fun n ↦ (C c * X ^ 3) ^ (n + 1) * a n)) =
      rescale (C c * X ^ 3)
        ((weightPolynomial (C c * X ^ 3) P).eval₂ C (sectorJets a)) := by
  rw [eval₂_weightPolynomial, MvPolynomial.hom_eval₂]
  have hC : (rescale (C c * X ^ 3)).comp C = (C : K⟦X⟧ →+* PowerSeries K⟦X⟧) := by
    apply RingHom.ext
    intro f
    exact rescale_constant _ _
  rw [hC]
  congr 1
  funext j
  rw [rawSectorJets_eq_rescale, map_mul (rescale (C c * X ^ 3)), rescale_constant]

/-- A formal identity on the unnormalized jets gives the normalized outer identity required by
the indicial argument. -/
theorem weightPolynomial_eval₂_sectorJets_eq_zero {m : ℕ} {c : K} (hc : c ≠ 0)
    (P : MvPolynomial (Fin m) K⟦X⟧) (a : ℕ → K⟦X⟧)
    (hP : P.eval₂ C (rawSectorJets (fun n ↦ (C c * X ^ 3) ^ (n + 1) * a n)) = 0) :
    (weightPolynomial (C c * X ^ 3) P).eval₂ C (sectorJets a) = 0 := by
  have hc' : C c ≠ 0 := by simpa only [map_zero] using C_injective.ne hc
  have hw : C c * X ^ 3 ≠ 0 := mul_ne_zero hc' (pow_ne_zero _ X_ne_zero)
  apply rescale_injective_of_ne_zero hw
  rw [← eval₂_rawSectorJets_eq_rescale, hP, map_zero]

/-- Sensitivity of the weighted equation at the zeroth sector, in terms of the evaluation of
the raw equation's partial derivative at the zeroth raw sector. -/
theorem sensitivity_weightPolynomial {m : ℕ} (c : K) (P : MvPolynomial (Fin m) K⟦X⟧)
    (a₀ : K⟦X⟧) (i : Fin m) :
    sensitivity (weightPolynomial (C c * X ^ 3) P) a₀ i =
      (C c * X ^ 3) * (MvPolynomial.pderiv i P).eval
        (fun j ↦ ((rawSectorDeriv 0)^[j.val]) ((C c * X ^ 3) * a₀)) := by
  rw [sensitivity, pderiv_weightPolynomial, map_mul, MvPolynomial.eval_C]
  congr 1
  change (weightPolynomial _ (MvPolynomial.pderiv i P)).eval₂ (RingHom.id _)
    (fun j ↦ ((sectorDeriv 0)^[j.val]) a₀) = _
  rw [eval₂_weightPolynomial]
  congr 1
  funext j
  simpa only [Nat.zero_add, pow_one, RingHom.id_apply] using
    (iterate_rawSectorDeriv_mul_weight c 0 j.val a₀).symm

end AmericanPut.Formal
