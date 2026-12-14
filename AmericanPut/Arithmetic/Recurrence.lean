import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Leading coefficients of the shifted series

The index `n` records the integer shift. The input `offset n` is `i * √n` in the
manuscript. If `A` is the generating series with coefficients `α n` in degree
`n + 1`, then `coeffAt α n j` is the coefficient of degree `n + 1` in `A ^ j`.
-/

open Finset

namespace AmericanPut.Arithmetic

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The coefficient of `A ^ j` in degree `n + 1`, for `j ≤ n + 1`. -/
noncomputable def coeffAt (a : ℕ → R) (n j : ℕ) : R :=
  PowerSeries.coeff (n + 1 - j) (PowerSeries.mk a ^ j)

theorem coeffAt_eq_shifted (a : ℕ → R) {n j : ℕ} (hj : j ≤ n + 1) :
    coeffAt a n j = PowerSeries.coeff (n + 1) ((PowerSeries.X * PowerSeries.mk a) ^ j) := by
  rw [mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left hj, coeffAt]

private theorem coeff_pow_congr_low {f g : PowerSeries R} (j d : ℕ)
    (h : ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) :
    PowerSeries.coeff d (f ^ j) = PowerSeries.coeff d (g ^ j) := by
  induction j generalizing d with
  | zero => simp
  | succ j ih =>
    simp only [pow_succ, PowerSeries.coeff_mul]
    apply sum_congr rfl
    intro (a, b) hab
    have hab' := mem_antidiagonal.mp hab
    simp only [ih a (fun m hm ↦ h m (by omega)), h b (by omega)]

theorem coeffAt_congr {a b : ℕ → R} (n j : ℕ)
    (h : ∀ m ≤ n + 1 - j, a m = b m) : coeffAt a n j = coeffAt b n j := by
  apply coeff_pow_congr_low
  simpa only [PowerSeries.coeff_mk] using h

theorem map_coeffAt (f : R →+* S) (a : ℕ → R) (n j : ℕ) :
    f (coeffAt a n j) = coeffAt (f ∘ a) n j := by
  have hm : (PowerSeries.mk a).map f = PowerSeries.mk (f ∘ a) := by
    ext m
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, Function.comp_apply]
  simp only [coeffAt, ← PowerSeries.coeff_map, map_pow, hm]

theorem coeffAt_mem {T : Type*} [SetLike T R] [SubringClass T R] (t : T) (a : ℕ → R)
    (n j : ℕ) (h : ∀ m ≤ n + 1 - j, a m ∈ t) : coeffAt a n j ∈ t := by
  classical
  let b (m : ℕ) : t := if hm : m ≤ n + 1 - j then ⟨a m, h m hm⟩ else 0
  have hb : coeffAt (Subtype.val ∘ b : ℕ → R) n j = coeffAt a n j :=
    coeffAt_congr n j fun m hm ↦ by simp [b, hm]
  rw [← hb]
  change coeffAt ((SubringClass.subtype t) ∘ b) n j ∈ t
  rw [← map_coeffAt (SubringClass.subtype t)]
  exact (coeffAt b n j).prop

theorem coeffAt_top (a : ℕ → R) (n : ℕ) (h : a 0 = 1) : coeffAt a n (n + 1) = 1 := by
  unfold coeffAt
  simp only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, h, one_pow]

theorem coeffAt_next (a : ℕ → R) (n : ℕ) (h : a 0 = 1) : coeffAt a n n = n * a 1 := by
  unfold coeffAt
  have hd : n + 1 - n = 1 := by omega
  rw [hd, PowerSeries.coeff_one_pow, PowerSeries.coeff_mk,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, h, one_pow, mul_one]

theorem coeffAt_two (a : ℕ → R) {d : ℕ} (hd : 0 < d) (h : a 0 = 1) :
    coeffAt a (d + 1) 2 =
      2 * a d + coeffAt (fun m ↦ if m = d then 0 else a m) (d + 1) 2 := by
  let b (m : ℕ) := if m = d then 0 else a m
  let B := PowerSeries.mk b
  let Z := PowerSeries.C (a d) * PowerSeries.X ^ d
  have hA : PowerSeries.mk a = B + Z := by
    ext m
    by_cases hm : m = d <;> simp [B, Z, b, hm, PowerSeries.coeff_mk]
  have hBZ : PowerSeries.coeff d (B * Z) = a d := by
    unfold Z
    rw [← mul_assoc, PowerSeries.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_mul_C, show PowerSeries.coeff 0 B = 1 by
        simp [B, b, PowerSeries.coeff_mk, hd.ne, h], one_mul]
  have hZ : PowerSeries.coeff d (Z ^ 2) = 0 := by
    unfold Z
    rw [mul_pow, ← pow_mul, PowerSeries.coeff_mul_X_pow', ite_eq_right (by omega)]
  change PowerSeries.coeff (d + 1 + 1 - 2) (PowerSeries.mk a ^ 2) =
    2 * a d + PowerSeries.coeff (d + 1 + 1 - 2) (B ^ 2)
  rw [show d + 1 + 1 - 2 = d by omega, hA,
    show (B + Z) ^ 2 = B ^ 2 + 2 * (B * Z) + Z ^ 2 by ring]
  simp only [map_add, PowerSeries.coeff_ofNat_mul, hBZ, hZ, add_zero]
  exact add_comm _ _

/-- Divided differences of powers in terms of the sum and product of the two arguments. -/
def powerDifference (s t : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | k + 2 => s * powerDifference s t (k + 1) - t * powerDifference s t k

@[simp] theorem powerDifference_zero (s t : R) : powerDifference s t 0 = 0 := rfl

@[simp] theorem powerDifference_one (s t : R) : powerDifference s t 1 = 1 := rfl

theorem powerDifference_succ_succ (s t : R) (k : ℕ) :
    powerDifference s t (k + 2) = s * powerDifference s t (k + 1) -
      t * powerDifference s t k := rfl

theorem sub_mul_powerDifference (x y : R) (k : ℕ) :
    (x - y) * powerDifference (x + y) (x * y) k = x ^ k - y ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih₀ ih₁ =>
    have h : (x - y) * ((x + y) * powerDifference (x + y) (x * y) (k + 1) -
        x * y * powerDifference (x + y) (x * y) k) =
        (x + y) * ((x - y) * powerDifference (x + y) (x * y) (k + 1)) -
        x * y * ((x - y) * powerDifference (x + y) (x * y) k) := by ring
    rw [powerDifference_succ_succ, h, ih₀, ih₁]
    simp only [pow_succ]
    ring

@[simp] theorem map_powerDifference (f : R →+* S) (s t : R) (k : ℕ) :
    f (powerDifference s t k) = powerDifference (f s) (f t) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih₀ ih₁ => simp only [powerDifference_succ_succ, map_sub, map_mul, ih₀, ih₁]

theorem powerDifference_mem {T : Type*} [SetLike T R] [SubringClass T R] {t : T}
    {x y : R} (hx : x ∈ t) (hy : y ∈ t) (k : ℕ) : powerDifference x y k ∈ t := by
  induction k using Nat.twoStepInduction with
  | zero => simpa only [powerDifference_zero] using zero_mem t
  | one => simpa only [powerDifference_one] using one_mem t
  | more k ih₀ ih₁ =>
    exact sub_mem (mul_mem hx ih₁) (mul_mem hy ih₀)

theorem powerDifference_repeated (x : R) (k : ℕ) :
    powerDifference (2 * x) (x ^ 2) (k + 1) = (k + 1 : ℕ) * x ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [powerDifference_succ_succ]
  | more k ih₀ ih₁ =>
    rw [powerDifference_succ_succ (2 * x) (x ^ 2) (k + 1), ih₀, ih₁]
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

variable [Algebra ℚ R] [Algebra ℚ S]

/-- The rational coefficient in the exponential series. -/
noncomputable def weight (R : Type*) [CommRing R] [Algebra ℚ R] (j : ℕ) : R :=
  algebraMap ℚ R ((-1) ^ j / (Nat.factorial j : ℚ))

/-- Recursion (16), using only indices strictly less than `n` to define `alpha ρ offset n`. -/
noncomputable def alpha (ρ : R) (offset : ℕ → R) (n : ℕ) : R :=
  if n = 0 then 1
  else ∑ j ∈ Icc 2 (n + 1), weight R j * (ρ + offset n) ^ (j - 1) *
    coeffAt (fun m ↦ if _h : m < n then alpha ρ offset m else 0) n j
termination_by n

@[simp] theorem alpha_zero (ρ : R) (offset : ℕ → R) : alpha ρ offset 0 = 1 := by
  rw [alpha, ite_eq_left rfl]

theorem alpha_eq (ρ : R) (offset : ℕ → R) {n : ℕ} (hn : 0 < n) :
    alpha ρ offset n = ∑ j ∈ Icc 2 (n + 1), weight R j * (ρ + offset n) ^ (j - 1) *
      coeffAt (alpha ρ offset) n j := by
  conv_lhs => rw [alpha, ite_eq_right hn.ne']
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_Icc] at hj
  congr 1
  exact coeffAt_congr (R := R) n j fun m hm ↦ dite_eq_left (by omega)

/-- Formula (17), with the prescribed zeroth coefficient. -/
noncomputable def beta (ρ : R) (offset : ℕ → R) (n : ℕ) : R :=
  if n = 0 then 1
  else ∑ j ∈ Icc 2 (n + 1), weight R j *
    ((ρ + offset n) ^ (j - 1) - (ρ - offset n) ^ (j - 1)) * coeffAt (alpha ρ offset) n j

@[simp] theorem beta_zero (ρ : R) (offset : ℕ → R) : beta ρ offset 0 = 1 := rfl

theorem beta_eq (ρ : R) (offset : ℕ → R) {n : ℕ} (hn : 0 < n) :
    beta ρ offset n = ∑ j ∈ Icc 2 (n + 1), weight R j *
      ((ρ + offset n) ^ (j - 1) - (ρ - offset n) ^ (j - 1)) * coeffAt (alpha ρ offset) n j := by
  rw [beta, ite_eq_right hn.ne']

/-- The divided expression denoted `Bₚ` in the manuscript, defined also at other indices. -/
noncomputable def primeQuotient (ρ : R) (offset : ℕ → R) (n : ℕ) : R :=
  ∑ j ∈ Icc 2 (n + 1), weight R j * powerDifference (2 * ρ) (ρ ^ 2 + n) (j - 1) *
    coeffAt (alpha ρ offset) n j

theorem beta_eq_offset_mul_primeQuotient (ρ : R) (offset : ℕ → R) {n : ℕ} (hn : 0 < n)
    (hoffset : offset n ^ 2 = -(n : R)) :
    beta ρ offset n = (2 * offset n) * primeQuotient ρ offset n := by
  have hs : ρ + offset n + (ρ - offset n) = 2 * ρ := by ring
  have ht : (ρ + offset n) * (ρ - offset n) = ρ ^ 2 + n := by
    calc
      _ = ρ ^ 2 - offset n ^ 2 := by ring
      _ = _ := by rw [hoffset, sub_neg_eq_add]
  have hd : ρ + offset n - (ρ - offset n) = 2 * offset n := by ring
  rw [beta_eq ρ offset hn, primeQuotient, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sub_mul_powerDifference, hs, ht, hd]
  ring

theorem map_weight (f : R →ₐ[ℚ] S) (j : ℕ) : f (weight R j) = weight S j :=
  f.commutes _

theorem map_alpha (f : R →ₐ[ℚ] S) (ρ : R) (offset : ℕ → R) (n : ℕ) :
    f (alpha ρ offset n) = alpha (f ρ) (f ∘ offset) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [alpha_eq ρ offset hn, alpha_eq (f ρ) (f ∘ offset) hn, map_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    simp only [map_mul, map_weight, map_pow, map_add, Function.comp_apply]
    rw [show f (coeffAt (alpha ρ offset) n j) = coeffAt (f ∘ alpha ρ offset) n j from
      map_coeffAt f.toRingHom _ _ _]
    congr 1
    have hj' := mem_Icc.mp hj
    exact coeffAt_congr n j fun m hm ↦ ih m (by omega)

theorem map_primeQuotient (f : R →ₐ[ℚ] S) (ρ : R) (offset : ℕ → R) (n : ℕ) :
    f (primeQuotient ρ offset n) = primeQuotient (f ρ) (f ∘ offset) n := by
  unfold primeQuotient
  rw [map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_weight]
  rw [show f (powerDifference (2 * ρ) (ρ ^ 2 + ↑n) (j - 1)) =
      powerDifference (f (2 * ρ)) (f (ρ ^ 2 + ↑n)) (j - 1) from
      map_powerDifference f.toRingHom _ _ _,
    show f (coeffAt (alpha ρ offset) n j) = coeffAt (f ∘ alpha ρ offset) n j from
      map_coeffAt f.toRingHom _ _ _]
  simp only [map_mul, map_ofNat, map_pow, map_add, map_natCast]
  congr 1
  apply coeffAt_congr n j
  intro m _
  exact map_alpha f ρ offset m

section Membership

variable {F T : Type*} [Field F] [CharZero F] [SetLike T F]

theorem weight_eq (j : ℕ) : weight F j = (-1) ^ j / (Nat.factorial j : F) := by
  simp only [weight, map_div₀, map_pow, map_neg, map_one, map_natCast]

theorem alpha_mem_of_weight [SubringClass T F] (t : T) {ρ : F} {offset : ℕ → F} (hρ : ρ ∈ t) (n : ℕ)
    (ho : ∀ m ≤ n, offset m ∈ t) (hw : ∀ j ≤ n + 1, weight F j ∈ t) :
    alpha ρ offset n ∈ t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [alpha_zero] using one_mem t
    rw [alpha_eq ρ offset hn]
    refine sum_mem fun j hj ↦ mul_mem
      (mul_mem (hw j (mem_Icc.mp hj).2) (pow_mem (add_mem hρ (ho n le_rfl)) _)) ?_
    refine coeffAt_mem t _ n j fun m hm ↦ ?_
    have hj' := mem_Icc.mp hj
    exact ih m (by omega) (fun k hk ↦ ho k (by omega)) (fun k hk ↦ hw k (by omega))

theorem alpha_mem [SubfieldClass T F] (t : T) {ρ : F} {offset : ℕ → F} (hρ : ρ ∈ t)
    (n : ℕ) (ho : ∀ m ≤ n, offset m ∈ t) : alpha ρ offset n ∈ t :=
  alpha_mem_of_weight t hρ n ho fun j _ ↦ SubfieldClass.ratCast_mem t ((-1) ^ j / (Nat.factorial j : ℚ))

theorem beta_mem [SubfieldClass T F] (t : T) {ρ : F} {offset : ℕ → F} (hρ : ρ ∈ t)
    (n : ℕ) (ho : ∀ m ≤ n, offset m ∈ t) : beta ρ offset n ∈ t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [beta_zero] using one_mem t
  rw [beta_eq ρ offset hn]
  refine sum_mem fun j hj ↦ mul_mem (mul_mem (SubfieldClass.ratCast_mem t _) ?_) ?_
  · exact sub_mem (pow_mem (add_mem hρ (ho n le_rfl)) _) (pow_mem (sub_mem hρ (ho n le_rfl)) _)
  · have hj' := mem_Icc.mp hj
    exact coeffAt_mem t _ n j fun m hm ↦ alpha_mem t hρ m (fun k hk ↦ ho k (by omega))

theorem primeQuotient_mem [SubfieldClass T F] (t : T) {ρ : F} {offset : ℕ → F} (hρ : ρ ∈ t)
    (n : ℕ) (ho : ∀ m < n, offset m ∈ t) : primeQuotient ρ offset n ∈ t := by
  refine sum_mem fun j hj ↦ mul_mem (mul_mem (SubfieldClass.ratCast_mem t _) ?_) ?_
  · exact powerDifference_mem (mul_mem (ofNat_mem t 2) hρ) (add_mem (pow_mem hρ _) (natCast_mem _ _)) _
  · have hj' := mem_Icc.mp hj
    exact coeffAt_mem t _ n j fun m hm ↦ alpha_mem t hρ m (fun k hk ↦ ho k (by omega))

end Membership

end AmericanPut.Arithmetic
