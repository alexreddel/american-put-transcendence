import AmericanPut.Arithmetic.RadicalField
import AmericanPut.Arithmetic.Recurrence
import AmericanPut.Formal.CoefficientSubring
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Coefficient fields for the formal shift recursion

In the variable `h = t^(-1/2)`, a sector at shift `n` starts at degree `3 * (n + 1)`.
The series in this file have that power of `h` divided out, together with the
corresponding power of the common leading constant.

Multiplication by the Laplace variable `x` acts on a sector by `-∂t`. It is
represented below on the normalized coefficients and raises the degree in `h`
by two. Thus applying an analytic kernel to a sector uses finitely many terms
at each degree.
-/

namespace AmericanPut.Formal

open Arithmetic Finset PowerSeries
open scoped PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-- The first `d + 1` coefficients of a series belong to `F`. -/
def CoefficientsIn (F : IntermediateField ℚ K) (d : ℕ) (f : K⟦X⟧) : Prop :=
  ∀ m ≤ d, coeff m f ∈ F

namespace CoefficientsIn

variable {F : IntermediateField ℚ K} {d : ℕ} {f g : K⟦X⟧}

theorem mono {G : IntermediateField ℚ K} (h : CoefficientsIn F d f) (hle : F ≤ G) :
    CoefficientsIn G d f := fun m hm ↦ hle (h m hm)

theorem zero : CoefficientsIn F d 0 := by
  intro m _
  simpa only [map_zero] using F.zero_mem

theorem C {c : K} (hc : c ∈ F) : CoefficientsIn F d (C c) := by
  intro m _
  by_cases h : m = 0 <;> simp [coeff_C, h, hc]

theorem add (hf : CoefficientsIn F d f) (hg : CoefficientsIn F d g) :
    CoefficientsIn F d (f + g) :=
  fun _ hm ↦ (map_add (coeff _) f g).symm ▸ F.add_mem (hf _ hm) (hg _ hm)

theorem mul (hf : CoefficientsIn F d f) (hg : CoefficientsIn F d g) :
    CoefficientsIn F d (f * g) := by
  intro m hm
  rw [coeff_mul]
  refine sum_mem fun ij hij ↦ F.mul_mem (hf _ ?_) (hg _ ?_)
  all_goals
    have hh := mem_antidiagonal.mp hij
    omega

theorem pow (hf : CoefficientsIn F d f) (n : ℕ) : CoefficientsIn F d (f ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, map_one] using (C (d := d) F.one_mem)
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) (f : ι → K⟦X⟧)
    (hf : ∀ i ∈ s, CoefficientsIn F d (f i)) : CoefficientsIn F d (∑ i ∈ s, f i) := by
  intro m hm
  rw [map_sum]
  exact sum_mem fun i hi ↦ hf i hi m hm

end CoefficientsIn

/-- A coefficient in a power of a series whose entries are themselves power series preserves a
finite window of the inner coefficients, using only the lower relevant outer coefficients. -/
theorem coefficientsIn_coeffAt (F : IntermediateField ℚ K) (d : ℕ)
    (a : ℕ → K⟦X⟧) (n j : ℕ)
    (ha : ∀ m ≤ n + 1 - j, CoefficientsIn F d (a m)) :
    CoefficientsIn F d (coeffAt a n j) := by
  exact mem_coefficientSubring_coe.mp
    (coeffAt_mem (coefficientSubring F.toSubring d) a n j
      (fun m hm ↦ mem_coefficientSubring_coe.mpr (ha m hm)))

/-- The operation `-∂t` on the normalized coefficients of a sector whose base degree is `k`.
It follows from `-∂t = (h^3 / 2) ∂h` and factoring out `h^k`. -/
noncomputable def normalizedMinusDt (k : ℕ) (f : K⟦X⟧) : K⟦X⟧ :=
  mk fun m ↦ if 2 ≤ m then (((k + (m - 2) : ℕ) : K) / 2) * coeff (m - 2) f else 0

omit [CharZero K] in
theorem X_pow_mul_normalizedMinusDt (k : ℕ) (f : K⟦X⟧) :
    X ^ k * normalizedMinusDt k f =
      C ((1 : K) / 2) * (X ^ 3 * derivative (X ^ k * f)) := by
  ext d
  simp only [normalizedMinusDt, coeff_C_mul, coeff_X_pow_mul', coeff_derivative, coeff_mk]
  split_ifs with hkd h₂ h₃ h'
  all_goals try omega
  · have h₁ : d - k - 2 = d - 3 + 1 - k := by omega
    have h₂ : k + (d - 3 + 1 - k) = d - 3 + 1 := by omega
    rw [h₁, h₂, Nat.cast_add, Nat.cast_one]
    ring
  · have hk : k = 0 := by omega
    have hd : d = 2 := by omega
    simp [hk, hd]
  · simp
  · simp
  · simp
  · simp

theorem coefficientsIn_normalizedMinusDt
    {F : IntermediateField ℚ K} {d k : ℕ} {f : K⟦X⟧}
    (hf : CoefficientsIn F d f) : CoefficientsIn F d (normalizedMinusDt k f) := by
  intro m hm
  rw [normalizedMinusDt, coeff_mk]
  split
  · exact F.mul_mem (F.div_mem (natCast_mem F _) (ofNat_mem F _)) (hf _ (by omega))
  · exact F.zero_mem

theorem coefficientsIn_iterate_normalizedMinusDt
    {F : IntermediateField ℚ K} {d k : ℕ} {f : K⟦X⟧}
    (hf : CoefficientsIn F d f) (ℓ : ℕ) :
    CoefficientsIn F d (((normalizedMinusDt k)^[ℓ]) f) := by
  induction ℓ with
  | zero => exact hf
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply']
    exact coefficientsIn_normalizedMinusDt ih

omit [CharZero K] in
theorem coeff_iterate_normalizedMinusDt_eq_zero {k d ℓ : ℕ} (f : K⟦X⟧)
    (hd : d < 2 * ℓ) : coeff d (((normalizedMinusDt k)^[ℓ]) f) = 0 := by
  induction ℓ generalizing d with
  | zero => omega
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply', normalizedMinusDt, coeff_mk]
    split
    · rw [ih (by omega), mul_zero]
    · rfl

/-- Replace the monomial `x^ℓ` of an analytic kernel by the corresponding iterate of
`normalizedMinusDt`. Iterates past `d` make no contribution to coefficient `d`. -/
noncomputable def kernelAction (k : ℕ) (c : ℕ → K) (f : K⟦X⟧) : K⟦X⟧ :=
  mk fun d ↦ ∑ ℓ ∈ range (d + 1), c ℓ * coeff d (((normalizedMinusDt k)^[ℓ]) f)

omit [CharZero K] in
theorem kernelAction_zero_kernel (k : ℕ) (f : K⟦X⟧) :
    kernelAction k (fun _ ↦ 0) f = 0 := by
  ext d
  simp [kernelAction]

omit [CharZero K] in
/-- Scaling the Taylor coefficients scales the induced kernel action. -/
theorem kernelAction_const_mul_kernel (k : ℕ) (a : K) (c : ℕ → K) (f : K⟦X⟧) :
    kernelAction k (fun j ↦ a * c j) f = C a * kernelAction k c f := by
  ext d
  simp only [kernelAction, coeff_mk, coeff_C_mul, mul_sum, mul_assoc]

theorem coefficientsIn_kernelAction
    {F : IntermediateField ℚ K} {d k : ℕ} {f : K⟦X⟧} {c : ℕ → K}
    (hf : CoefficientsIn F d f) (hc : ∀ ℓ ≤ d, c ℓ ∈ F) :
    CoefficientsIn F d (kernelAction k c f) := by
  intro m hm
  rw [kernelAction, coeff_mk]
  exact sum_mem fun ℓ hℓ ↦ F.mul_mem (hc ℓ (by have := mem_range.mp hℓ; omega))
    (coefficientsIn_iterate_normalizedMinusDt hf ℓ m hm)

omit [CharZero K] in
@[simp] theorem coeff_zero_kernelAction (k : ℕ) (c : ℕ → K) (f : K⟦X⟧) :
    coeff 0 (kernelAction k c f) = c 0 * coeff 0 f := by
  simp [kernelAction]

omit [CharZero K] in
theorem coeff_one_kernelAction (k : ℕ) (c : ℕ → K) (f : K⟦X⟧) :
    coeff 1 (kernelAction k c f) = c 0 * coeff 1 f := by
  simp only [kernelAction, coeff_mk, sum_range_succ, sum_range_zero, zero_add,
    Function.iterate_zero_apply, coeff_iterate_normalizedMinusDt_eq_zero f (show 1 < 2 * 1 by decide),
    mul_zero, add_zero]

omit [CharZero K] in
theorem coeff_two_kernelAction (k : ℕ) (c : ℕ → K) (f : K⟦X⟧) :
    coeff 2 (kernelAction k c f) = c 0 * coeff 2 f + ((k : K) / 2) * c 1 * coeff 0 f := by
  simp only [kernelAction, coeff_mk, sum_range_succ, sum_range_zero, zero_add,
    Function.iterate_zero_apply, coeff_iterate_normalizedMinusDt_eq_zero f (show 2 < 2 * 2 by decide),
    Function.iterate_one, normalizedMinusDt, ite_true, le_refl, Nat.sub_self, mul_zero, add_zero]
  ring

/-- The normalized sectors `u_n` of (11) for a family of upper continuation kernels. -/
noncomputable def upperSector (base : K⟦X⟧) (kernel : ℕ → ℕ → ℕ → K) (n : ℕ) : K⟦X⟧ :=
  if n = 0 then base
  else ∑ j ∈ Icc 2 (n + 1), kernelAction (3 * (n + 1)) (kernel n j)
    (coeffAt (fun m ↦ if _h : m < n then upperSector base kernel m else 0) n j)
termination_by n

omit [CharZero K] in
@[simp] theorem upperSector_zero (base : K⟦X⟧) (kernel : ℕ → ℕ → ℕ → K) :
    upperSector base kernel 0 = base := by rw [upperSector, ite_eq_left rfl]

omit [CharZero K] in
theorem upperSector_eq {base : K⟦X⟧} {kernel : ℕ → ℕ → ℕ → K}
    {n : ℕ} (hn : 0 < n) :
    upperSector base kernel n = ∑ j ∈ Icc 2 (n + 1), kernelAction (3 * (n + 1)) (kernel n j)
      (coeffAt (upperSector base kernel) n j) := by
  conv_lhs => rw [upperSector, ite_eq_right hn.ne']
  refine sum_congr rfl fun j hj ↦ ?_
  congr 1
  exact coeffAt_congr n j fun m hm ↦ dite_eq_left (by have := mem_Icc.mp hj; omega)

/-- The normalized sectors `y_n` of (11) use the differences of the kernels and the same
convolution products of the upper sectors. -/
noncomputable def differenceSector (base : K⟦X⟧) (upper difference : ℕ → ℕ → ℕ → K)
    (n : ℕ) : K⟦X⟧ :=
  if n = 0 then base
  else ∑ j ∈ Icc 2 (n + 1), kernelAction (3 * (n + 1)) (difference n j)
    (coeffAt (upperSector base upper) n j)

theorem coefficientsIn_upperSector {F : IntermediateField ℚ K} {d n : ℕ}
    {base : K⟦X⟧} {kernel : ℕ → ℕ → ℕ → K}
    (hbase : CoefficientsIn F d base)
    (hkernel : ∀ m ≤ n, ∀ j ℓ, ℓ ≤ d → kernel m j ℓ ∈ F) :
    CoefficientsIn F d (upperSector base kernel n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [upperSector_zero]; exact hbase
    rw [upperSector_eq hn]
    refine CoefficientsIn.sum _ _ fun j hj ↦ coefficientsIn_kernelAction ?_ ?_
    · refine coefficientsIn_coeffAt F d _ n j fun m hm ↦ ?_
      have hh := mem_Icc.mp hj
      exact ih m (by omega) fun k hk ↦ hkernel k (by omega)
    · exact fun ℓ hℓ ↦ hkernel n le_rfl j ℓ hℓ

theorem coefficientsIn_differenceSector {F : IntermediateField ℚ K} {d n : ℕ}
    {base : K⟦X⟧} {upper difference : ℕ → ℕ → ℕ → K}
    (hbase : CoefficientsIn F d base)
    (hupper : ∀ m < n, ∀ j ℓ, ℓ ≤ d → upper m j ℓ ∈ F)
    (hminus : ∀ j ℓ, ℓ ≤ d → difference n j ℓ ∈ F) :
    CoefficientsIn F d (differenceSector base upper difference n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [differenceSector, ite_true]
    exact hbase
  rw [differenceSector, ite_eq_right hn.ne']
  refine CoefficientsIn.sum _ _ fun j hj ↦ coefficientsIn_kernelAction ?_ (hminus j)
  refine coefficientsIn_coeffAt F d _ n j fun m hm ↦ coefficientsIn_upperSector hbase ?_
  have hh := mem_Icc.mp hj
  exact fun k hk ↦ hupper k (by omega)

/-- The rational series of `(1 + x / n)^(1/2)` at the origin, with coefficients viewed in `K`. -/
noncomputable def squareRootFactor (n : ℕ) : K⟦X⟧ :=
  (binomialSeries K ((1 : ℚ) / 2)).rescale ((n : K)⁻¹)

theorem coefficientsIn_squareRootFactor (F : IntermediateField ℚ K) (d n : ℕ) :
    CoefficientsIn F d (squareRootFactor n) := by
  intro m _
  rw [squareRootFactor, coeff_rescale, binomialSeries_coeff, Algebra.smul_def, mul_one]
  exact F.mul_mem (pow_mem (F.inv_mem (natCast_mem F n)) m) (F.algebraMap_mem _)

theorem coeff_zero_squareRootFactor (n : ℕ) : coeff 0 (squareRootFactor (K := K) n) = 1 := by
  simp [squareRootFactor, coeff_rescale]

theorem squareRootFactor_sq (n : ℕ) :
    squareRootFactor (K := K) n ^ 2 = 1 + C ((n : K)⁻¹) * X := by
  rw [squareRootFactor, ← map_pow, sq, ← binomialSeries_add,
    show (1 : ℚ) / 2 + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num, binomialSeries_nat]
  simp [rescale_X]

/-- The coefficient of `x^ℓ` in the kernel `((-1)^j / j!) (ρ + offset(n + x))^(j-1)`.
Here `offset n` is the chosen square root at the integer index, including its imaginary unit. -/
noncomputable def continuationKernel (ρ : K) (offset : ℕ → K) (n j ℓ : ℕ) : K :=
  coeff ℓ (C (weight K j) * (C ρ + C (offset n) * squareRootFactor n) ^ (j - 1))

theorem continuationKernel_mem (F : IntermediateField ℚ K) {ρ : K} {offset : ℕ → K}
    {n j ℓ : ℕ} (hρ : ρ ∈ F) (ho : offset n ∈ F) :
    continuationKernel ρ offset n j ℓ ∈ F := by
  have ha := (CoefficientsIn.C hρ).add
    ((CoefficientsIn.C ho).mul (coefficientsIn_squareRootFactor F ℓ n))
  exact ((CoefficientsIn.C (F.algebraMap_mem _)).mul (ha.pow (j - 1))) ℓ le_rfl

theorem continuationKernel_zero (ρ : K) (offset : ℕ → K) (n j : ℕ) :
    continuationKernel ρ offset n j 0 = weight K j * (ρ + offset n) ^ (j - 1) := by
  have h : constantCoeff (squareRootFactor (K := K) n) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_squareRootFactor]
  simp only [continuationKernel, coeff_zero_eq_constantCoeff, map_mul, map_pow, map_add,
    constantCoeff_C, h, mul_one]

omit [CharZero K] in
private theorem coeff_zero_coeffAt (a : ℕ → K⟦X⟧) (n j : ℕ) :
    coeff 0 (coeffAt a n j) = coeffAt (fun m ↦ coeff 0 (a m)) n j := by
  simpa only [coeff_zero_eq_constantCoeff, Function.comp_def] using
    map_coeffAt constantCoeff a n j

/-- Formula (16) is the constant coefficient of the normalized upper-sector recursion. -/
theorem coeff_zero_upperSector (ρ : K) (offset : ℕ → K)
    (base : K⟦X⟧) (hb : coeff 0 base = 1) (n : ℕ) :
    coeff 0 (upperSector base (continuationKernel ρ offset) n) = alpha ρ offset n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [upperSector_zero, alpha_zero] using hb
    rw [upperSector_eq hn, alpha_eq ρ offset hn, map_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [coeff_zero_kernelAction, continuationKernel_zero, coeff_zero_coeffAt]
    congr 1
    have hj' := mem_Icc.mp hj
    exact coeffAt_congr n j fun m hm ↦ ih m (by omega)

/-- Formula (17) is the constant coefficient of the normalized difference-sector recursion. -/
theorem coeff_zero_differenceSector (ρ : K) (offset : ℕ → K)
    (base : K⟦X⟧) (hb : coeff 0 base = 1) (n : ℕ) :
    coeff 0 (differenceSector base (continuationKernel ρ offset)
      (fun i j ℓ ↦ continuationKernel ρ offset i j ℓ -
        continuationKernel ρ (fun k ↦ -offset k) i j ℓ) n) = beta ρ offset n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [differenceSector, ite_true, beta_zero] using hb
  rw [differenceSector, ite_eq_right hn.ne', beta_eq ρ offset hn, map_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [coeff_zero_kernelAction, continuationKernel_zero, continuationKernel_zero,
    coeff_zero_coeffAt, show ρ + -(offset n) = ρ - offset n by ring, ← mul_sub]
  congr 1
  exact coeffAt_congr n j fun m _ ↦ coeff_zero_upperSector ρ offset base hb m

/-- A finite base field containing the parameter, the imaginary unit, and the prescribed
window of the zeroth sector. -/
noncomputable def shiftBaseField (ρ : ℂ) (base : ℂ⟦X⟧) (d : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (insert ρ (insert Complex.I ((fun m ↦ coeff m base) '' Set.Iic d)))

theorem shiftBaseField_fg (ρ : ℂ) (base : ℂ⟦X⟧) (d : ℕ) :
    (shiftBaseField ρ base d).FG :=
  IntermediateField.fg_adjoin_of_finite (((Set.finite_Iic d).image _).insert _ |>.insert _)

theorem param_mem_shiftBaseField (ρ : ℂ) (base : ℂ⟦X⟧) (d : ℕ) :
    ρ ∈ shiftBaseField ρ base d :=
  IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)

theorem I_mem_shiftBaseField (ρ : ℂ) (base : ℂ⟦X⟧) (d : ℕ) :
    Complex.I ∈ shiftBaseField ρ base d :=
  IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem coefficientsIn_shiftBaseField (ρ : ℂ) (base : ℂ⟦X⟧) (d : ℕ) :
    CoefficientsIn (shiftBaseField ρ base d) d base := by
  intro m hm
  exact IntermediateField.subset_adjoin _ _
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨m, hm, rfl⟩))

/-- The normalized upper sector from (11). -/
noncomputable def putUpperSector (ρ : ℂ) (base : ℂ⟦X⟧) : ℕ → ℂ⟦X⟧ :=
  upperSector base (continuationKernel ρ complexOffset)

/-- The normalized difference sector from (11). -/
noncomputable def putDifferenceSector (ρ : ℂ) (base : ℂ⟦X⟧) : ℕ → ℂ⟦X⟧ :=
  differenceSector base (continuationKernel ρ complexOffset)
    (fun n j ℓ ↦ continuationKernel ρ complexOffset n j ℓ -
      continuationKernel ρ (fun m ↦ -complexOffset m) n j ℓ)

theorem coeff_zero_putDifferenceSector (ρ : ℂ) (base : ℂ⟦X⟧) (hb : coeff 0 base = 1)
    (n : ℕ) : coeff 0 (putDifferenceSector ρ base n) = beta ρ complexOffset n :=
  coeff_zero_differenceSector ρ complexOffset base hb n

/-- All earlier upper and difference sectors through degree `d` lie in the same finitely
generated base field with square roots adjoined through index `n-1`. -/
theorem putSector_coefficientsIn_radicalField (ρ : ℂ) (base : ℂ⟦X⟧) (d : ℕ)
    {m n : ℕ} (hm : m < n) :
    CoefficientsIn (radicalField (shiftBaseField ρ base d) n) d (putUpperSector ρ base m) ∧
    CoefficientsIn (radicalField (shiftBaseField ρ base d) n) d (putDifferenceSector ρ base m) := by
  let F := shiftBaseField ρ base d
  let G := radicalField F n
  have hFG : F ≤ G := le_radicalField F n
  have hbase : CoefficientsIn G d base := (coefficientsIn_shiftBaseField ρ base d).mono hFG
  have hρ : ρ ∈ G := hFG (param_mem_shiftBaseField ρ base d)
  have hoff (k : ℕ) (hk : k < n) : complexOffset k ∈ G :=
    G.mul_mem (hFG (I_mem_shiftBaseField ρ base d)) (natSqrt_mem_radicalField F hk)
  refine ⟨coefficientsIn_upperSector hbase (fun k hk _ _ _ ↦
    continuationKernel_mem G hρ (hoff k (hk.trans_lt hm))), ?_⟩
  refine coefficientsIn_differenceSector hbase (fun k hk _ _ _ ↦
    continuationKernel_mem G hρ (hoff k (hk.trans hm))) (fun _ _ _ ↦ ?_)
  exact G.sub_mem (continuationKernel_mem G hρ (hoff m hm))
    (continuationKernel_mem G hρ (G.neg_mem (hoff m hm)))

end AmericanPut.Formal
