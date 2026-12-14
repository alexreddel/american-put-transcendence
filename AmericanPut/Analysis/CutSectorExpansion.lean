import AmericanPut.Analysis.JumpRecursion
import AmericanPut.Formal.CutRecurrence

/-!
# Local expansions of the two cut-sector families

With the unshifted trace and the translated continuation kernels given by convergent
local expansions, both recursively defined ray families have convergent local
expansions on the same initial interval. Their coefficients obey the Beta recursion.
-/

open Finset PowerSeries
open scoped PowerSeries

namespace AmericanPut.Formal

private theorem jumpCoefficient_eq_sum_Icc {C : ℕ → ℝ → ℂ} (hC₀ : ∀ x, C 0 x = 0)
    (f : ℕ → ℝ → ℂ) (n : ℕ) (x : ℝ) :
    AmericanPut.jumpCoefficient C f n x = ∑ j ∈ Icc 2 (n + 1),
      C (j - 1) (x + n) * AmericanPut.shiftConvolutionPower f (j - 1) (n + 1 - j) x := by
  rw [AmericanPut.jumpCoefficient, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let term (s k : ℕ) := C s (x + n) * AmericanPut.shiftConvolutionPower f s k x
  have hs : Icc 1 n ⊆ range (n + 1) := fun i hi ↦ mem_range.mpr (by have := mem_Icc.mp hi; omega)
  have he : (∑ s ∈ Icc 1 n, term s (n - s)) = ∑ s ∈ range (n + 1), term s (n - s) := by
    refine sum_subset hs fun s hs' hnot ↦ ?_
    have hsz : s = 0 := by have := mem_range.mp hs'; simp only [mem_Icc] at hnot; omega
    simp [term, hsz, hC₀]
  change (∑ s ∈ range (n + 1), term s (n - s)) = ∑ j ∈ Icc 2 (n + 1), term (j - 1) (n + 1 - j)
  rw [← he]
  refine sum_bij (fun s _ ↦ s + 1) (fun s hs' ↦ mem_Icc.mpr (by have := mem_Icc.mp hs'; omega))
    (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ ?_) (fun s _ ↦ ?_)
  · have hj' := mem_Icc.mp hj
    exact ⟨j - 1, mem_Icc.mpr (by omega), by omega⟩
  · rw [show s + 1 - 1 = s by omega, show n + 1 - (s + 1) = n - s by omega]

theorem jumpCoefficient_hasHalfPowerExpansion {C : ℕ → ℝ → ℂ} (hC₀ : ∀ x, C 0 x = 0)
    {f : ℕ → ℝ → ℂ} {U : ℕ → ℂ⟦X⟧} {r : ℝ} {kernel : ℕ → ℕ → ℕ → ℂ}
    (hU : ∀ n, HasHalfPowerExpansion (f n) (U n) r) (n : ℕ)
    (hK : ∀ j ∈ Icc 2 (n + 1), HasHalfPowerExpansion (fun x ↦ C (j - 1) (x + n))
      (X ^ 2 * evenKernel (kernel n j)) r) :
    HasHalfPowerExpansion (AmericanPut.jumpCoefficient C f n) (betaSectorSum kernel U n) r := by
  have he := funext (jumpCoefficient_eq_sum_Icc hC₀ f n)
  rw [he, betaSectorSum]
  exact HasHalfPowerExpansion.finset_sum _ fun j hj ↦ (hK j hj).pointwise_mul
    (shiftConvolutionPower_hasHalfPowerExpansion hU (j - 1) (n + 1 - j))

private theorem betaShiftConvolutionPower_congr {U V : ℕ → ℂ⟦X⟧} {n : ℕ}
    (h : ∀ m ≤ n, U m = V m) (s : ℕ) :
    betaShiftConvolutionPower U s n = betaShiftConvolutionPower V s n := by
  induction s generalizing n with
  | zero => exact h n le_rfl
  | succ s ih =>
    simp only [betaShiftConvolutionPower]
    refine sum_congr rfl fun ij hij ↦ ?_
    have hij' := mem_antidiagonal.mp hij
    rw [h ij.1 (by omega), ih (fun m hm ↦ h m (by omega))]

private theorem betaSectorSum_congr (kernel : ℕ → ℕ → ℕ → ℂ) {U V : ℕ → ℂ⟦X⟧} {n : ℕ}
    (h : ∀ m < n, U m = V m) : betaSectorSum kernel U n = betaSectorSum kernel V n := by
  unfold betaSectorSum
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := mem_Icc.mp hj
  rw [betaShiftConvolutionPower_congr (fun m hm ↦ h m (by omega))]

/-- The upper-bank family of half-power coefficients. -/
noncomputable def betaJumpShiftFamily (kernel : ℕ → ℕ → ℕ → ℂ) (A : ℂ⟦X⟧) (n : ℕ) : ℂ⟦X⟧ :=
  if n = 0 then A else betaSectorSum kernel (fun m ↦ if _h : m < n then betaJumpShiftFamily kernel A m else 0) n
termination_by n

theorem betaJumpShiftFamily_eq (kernel : ℕ → ℕ → ℕ → ℂ) (A : ℂ⟦X⟧) (n : ℕ) :
    betaJumpShiftFamily kernel A n = if n = 0 then A else betaSectorSum kernel (betaJumpShiftFamily kernel A) n := by
  conv_lhs => rw [betaJumpShiftFamily]
  by_cases hn : n = 0
  · simp only [ite_eq_left hn]
  · simp only [ite_eq_right hn]
    exact betaSectorSum_congr kernel fun m hm ↦ dite_eq_left hm

/-- The opposite-bank family of half-power coefficients. -/
noncomputable def betaOppositeTraceFamily (upper difference : ℕ → ℕ → ℕ → ℂ) (A : ℂ⟦X⟧)
    (n : ℕ) : ℂ⟦X⟧ := if n = 0 then A else betaSectorSum difference (betaJumpShiftFamily upper A) n

/-- Analytic expansions of all upper sectors follow from those of the base and kernels. -/
theorem jumpShiftFamily_hasHalfPowerExpansion {C : ℕ → ℝ → ℂ} (hC₀ : ∀ x, C 0 x = 0)
    {Y : ℝ → ℂ} {A : ℂ⟦X⟧} {r : ℝ} {kernel : ℕ → ℕ → ℕ → ℂ}
    (hY : HasHalfPowerExpansion Y A r)
    (hK : ∀ n : ℕ, ∀ j ∈ Icc 2 (n + 1), HasHalfPowerExpansion (fun x ↦ C (j - 1) (x + n))
      (X ^ 2 * evenKernel (kernel n j)) r) (n : ℕ) :
    HasHalfPowerExpansion (AmericanPut.jumpShiftFamily C Y n) (betaJumpShiftFamily kernel A n) r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [AmericanPut.jumpShiftFamily_eq hC₀, betaJumpShiftFamily_eq]
      have hzero : AmericanPut.jumpCoefficient C (AmericanPut.jumpShiftFamily C Y) 0 = 0 := by
        ext x
        rw [jumpCoefficient_eq_sum_Icc hC₀]
        simp
      simpa only [ite_true, hzero, add_zero] using hY
    · rw [AmericanPut.jumpShiftFamily, betaJumpShiftFamily]
      simp only [ite_eq_right hn.ne', zero_add]
      refine jumpCoefficient_hasHalfPowerExpansion hC₀ (fun m ↦ ?_) n (hK n)
      by_cases hm : m < n
      · simpa only [dite_eq_left hm] using ih m hm
      · simp only [dite_eq_right hm]
        exact HasHalfPowerExpansion.zero r

/-- Analytic expansions of all difference sectors follow from the same upper family and
the Taylor series of the difference of the translated kernels. -/
theorem oppositeTraceFamily_hasHalfPowerExpansion {Cplus Cminus : ℕ → ℝ → ℂ}
    (hCplus : ∀ x, Cplus 0 x = 0) (hCminus : ∀ x, Cminus 0 x = 0)
    {Y : ℝ → ℂ} {A : ℂ⟦X⟧} {r : ℝ} {upper difference : ℕ → ℕ → ℕ → ℂ}
    (hY : HasHalfPowerExpansion Y A r)
    (hKplus : ∀ n : ℕ, ∀ j ∈ Icc 2 (n + 1), HasHalfPowerExpansion (fun x ↦ Cplus (j - 1) (x + n))
      (X ^ 2 * evenKernel (upper n j)) r)
    (hKdiff : ∀ n : ℕ, ∀ j ∈ Icc 2 (n + 1),
      HasHalfPowerExpansion (fun x ↦ Cplus (j - 1) (x + n) - Cminus (j - 1) (x + n))
        (X ^ 2 * evenKernel (difference n j)) r) (n : ℕ) :
    HasHalfPowerExpansion (AmericanPut.oppositeTraceFamily Cplus Cminus Y n)
      (betaOppositeTraceFamily upper difference A n) r := by
  have hCdiff (x : ℝ) : (fun s v ↦ Cplus s v - Cminus s v) 0 x = 0 := by
    simp only [hCplus, hCminus, sub_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [AmericanPut.oppositeTraceFamily, betaOppositeTraceFamily]
    have hzero : AmericanPut.jumpCoefficient (fun s v ↦ Cplus s v - Cminus s v)
        (AmericanPut.jumpShiftFamily Cplus Y) 0 = 0 := by
      ext x
      rw [jumpCoefficient_eq_sum_Icc hCdiff]
      simp
    simpa only [ite_true, hzero, add_zero] using hY
  · rw [AmericanPut.oppositeTraceFamily, betaOppositeTraceFamily]
    simp only [ite_eq_right hn.ne', zero_add]
    exact jumpCoefficient_hasHalfPowerExpansion hCdiff
      (fun m ↦ jumpShiftFamily_hasHalfPowerExpansion hCplus hY hKplus m) n (hKdiff n)

/-- Under the base and translated-kernel expansion conditions, the opposite-bank ray sectors
give the normalized formal difference sectors after applying `L₀` and dividing out the
known weight. -/
theorem oppositeTraceFamily_formalLaplace {Cplus : ℕ → ℝ → ℂ}
    (hCplus : ∀ x, Cplus 0 x = 0) {Y : ℝ → ℂ} {A : ℂ⟦X⟧} {r : ℝ}
    {upper difference : ℕ → ℕ → ℕ → ℂ} {c : ℂ} {base : ℂ⟦X⟧}
    (hY : HasHalfPowerExpansion Y A r) (hA : formalLaplace A = C c * X ^ 3 * base)
    (hKplus : ∀ n : ℕ, ∀ j ∈ Icc 2 (n + 1), HasHalfPowerExpansion (fun x ↦ Cplus (j - 1) (x + n))
      (X ^ 2 * evenKernel (upper n j)) r) (n : ℕ) :
    formalLaplace (betaOppositeTraceFamily upper difference A n) =
      (C c * X ^ 3) ^ (n + 1) * differenceSector base upper difference n := by
  refine formalLaplace_differenceSector_of_betaRecurrences c base upper difference
    (betaJumpShiftFamily upper A) (betaOppositeTraceFamily upper difference A) ?_ ?_ ?_ ?_ ?_ n
  · simpa only [betaJumpShiftFamily_eq, ite_true] using hA
  · simpa only [betaOppositeTraceFamily, ite_true] using hA
  · intro m
    exact (jumpShiftFamily_hasHalfPowerExpansion hCplus hY hKplus m).1 0 (by decide)
  · intro m hm
    rw [betaJumpShiftFamily_eq, ite_eq_right hm.ne']
  · intro m hm
    rw [betaOppositeTraceFamily, ite_eq_right hm.ne']

end AmericanPut.Formal
