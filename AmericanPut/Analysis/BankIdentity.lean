import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Difference between a jump and same-bank continuation

The actual jump uses opposite banks of each transform. In a same-bank
continuation the bank that changes contributes its transform jump times
the coefficient at that bank.
-/

namespace AmericanPut

/-- The two versions of (10), given the individual transform jumps. -/
theorem oppositeBankJump_eq_sameBank_add {ι : Type*} (S : Finset ι) {k : ℂ}
    (hk : k ≠ 0) (g : ℂ) (Cminus Cplus Fminus Fplus J : ι → ℂ)
    (hJ : ∀ j ∈ S, Fminus j - Fplus j = k * J j) :
    (g + ∑ j ∈ S, (Cminus j * Fminus j - Cplus j * Fplus j)) / k =
        (g + ∑ j ∈ S, (Cminus j - Cplus j) * Fminus j) / k +
          ∑ j ∈ S, Cplus j * J j
    ∧
    (g + ∑ j ∈ S, (Cminus j * Fminus j - Cplus j * Fplus j)) / k =
        (g + ∑ j ∈ S, (Cminus j - Cplus j) * Fplus j) / k +
          ∑ j ∈ S, Cminus j * J j := by
  have hm (j : ι) (hj : j ∈ S) :
      Cminus j * Fminus j - Cplus j * Fplus j =
        (Cminus j - Cplus j) * Fminus j + k * (Cplus j * J j) := by
    linear_combination Cplus j * hJ j hj
  have hp (j : ι) (hj : j ∈ S) :
      Cminus j * Fminus j - Cplus j * Fplus j =
        (Cminus j - Cplus j) * Fplus j + k * (Cminus j * J j) := by
    linear_combination Cminus j * hJ j hj
  constructor
  · rw [Finset.sum_congr rfl hm, Finset.sum_add_distrib, ← Finset.mul_sum, ← add_assoc,
      add_div, mul_div_cancel_left₀ _ hk]
  · rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib, ← Finset.mul_sum, ← add_assoc,
      add_div, mul_div_cancel_left₀ _ hk]

end AmericanPut
