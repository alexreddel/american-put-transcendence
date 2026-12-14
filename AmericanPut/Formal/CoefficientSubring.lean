import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Power series over a coefficient subring

The bounded version records only the coefficients used by finite
truncations. The unbounded version records every coefficient.
-/

namespace AmericanPut.Formal

open PowerSeries
open scoped PowerSeries

variable {R : Type*} [CommRing R]

/-- Series whose coefficients through degree `d` lie in `S`. For `d = ⊤`,
this means all coefficients. -/
def coefficientSubring (S : Subring R) (d : WithTop ℕ) : Subring R⟦X⟧ where
  carrier := {f | ∀ n : ℕ, (n : WithTop ℕ) ≤ d → coeff n f ∈ S}
  zero_mem' := fun n _ ↦ by simp
  one_mem' := fun n _ ↦ by rw [coeff_one]; split_ifs <;> simp
  add_mem' := fun hf hg n hn ↦ by
    rw [map_add]
    exact S.add_mem (hf n hn) (hg n hn)
  neg_mem' := fun hf n hn ↦ by
    rw [map_neg]
    exact S.neg_mem (hf n hn)
  mul_mem' := fun hf hg n hn ↦ by
    rw [coeff_mul]
    refine S.sum_mem fun ij hij ↦ ?_
    have h := Finset.mem_antidiagonal.mp hij
    have h₁ : ij.1 ≤ n := by omega
    have h₂ : ij.2 ≤ n := by omega
    exact S.mul_mem (hf ij.1 (le_trans (WithTop.coe_le_coe.mpr h₁) hn))
      (hg ij.2 (le_trans (WithTop.coe_le_coe.mpr h₂) hn))

@[simp]
theorem mem_coefficientSubring_coe {S : Subring R} {d : ℕ} {f : R⟦X⟧} :
    f ∈ coefficientSubring S d ↔ ∀ n ≤ d, coeff n f ∈ S := by
  change (∀ n : ℕ, (n : WithTop ℕ) ≤ (d : WithTop ℕ) → coeff n f ∈ S) ↔ _
  exact ⟨fun hf n hn ↦ hf n (WithTop.coe_le_coe.mpr hn),
    fun hf n hn ↦ hf n (WithTop.coe_le_coe.mp hn)⟩

@[simp]
theorem mem_coefficientSubring_top {S : Subring R} {f : R⟦X⟧} :
    f ∈ coefficientSubring S ⊤ ↔ ∀ n, coeff n f ∈ S := by
  change (∀ n : ℕ, (n : WithTop ℕ) ≤ ⊤ → coeff n f ∈ S) ↔ _
  simp only [le_top, true_implies]

end AmericanPut.Formal
