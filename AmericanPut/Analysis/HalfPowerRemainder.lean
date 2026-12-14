import AmericanPut.Analysis.HalfPowerExpansion

/-!
# Quantitative truncation of the initial jump expansion

Absolute convergence at a positive endpoint bounds the Taylor remainder
uniformly on the smaller interval. The first omitted half-power is retained
explicitly for Laplace integration in Watson's lemma.
-/

open Finset PowerSeries Set
open scoped PowerSeries

namespace AmericanPut.Formal

theorem HasHalfPowerExpansion.truncation_remainder_sqrt {f : ℝ → ℂ} {a : ℂ⟦X⟧} {r R : ℝ}
    (h : HasHalfPowerExpansion f a r) (hR : R ∈ Ioo 0 r) (N : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ x ∈ Icc 0 R,
      ‖f x - ∑ j ∈ range (N + 1), coeff (j + 2) a * (Real.sqrt x : ℂ) ^ j‖ ≤
        M * (Real.sqrt x) ^ (N + 1) := by
  let d := N + 1
  let b (k : ℕ) := ‖coeff (k + d + 2) a‖ * (Real.sqrt R) ^ k
  let M := ∑' k, b k
  have hR₀ : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR.1
  have htR := (summable_nat_add_iff (f := fun j ↦ ‖coeff (j + 2) a‖ * (Real.sqrt R) ^ j) d).mpr
    (h.2 R ⟨hR.1.le, hR.2⟩).2
  have hb : Summable b := by
    have hb' := htR.mul_right (((Real.sqrt R) ^ d)⁻¹)
    simpa only [b, pow_add, ← mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero d hR₀.ne')] using hb'
  refine ⟨M, tsum_nonneg (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)), ?_⟩
  intro x hx
  let v (j : ℕ) := coeff (j + 2) a * (Real.sqrt x : ℂ) ^ j
  have hx' : x ∈ Ico 0 r := ⟨hx.1, hx.2.trans_lt hR.2⟩
  have hs : HasSum v (f x) := (h.2 x hx').1
  have ht : HasSum (fun k ↦ v (k + d)) (f x - ∑ j ∈ range d, v j) :=
    (hasSum_nat_add_iff (f := v) d).mpr (by rw [sub_add_cancel]; exact hs)
  have htAbs : Summable (fun k ↦ ‖v (k + d)‖) := by
    apply (summable_nat_add_iff (f := fun j ↦ ‖v j‖) d).mpr
    simpa only [v, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x)] using
      (h.2 x hx').2
  change ‖f x - ∑ j ∈ range d, v j‖ ≤ M * (Real.sqrt x) ^ d
  rw [← ht.tsum_eq]
  calc
    _ ≤ ∑' k, ‖v (k + d)‖ := norm_tsum_le_tsum_norm htAbs
    _ ≤ ∑' k, b k * (Real.sqrt x) ^ d := by
      refine htAbs.tsum_le_tsum (fun k ↦ ?_) (hb.mul_right _)
      simp only [v, b, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg x), pow_add, mul_assoc]
      gcongr
      exact hx.2
    _ = _ := tsum_mul_right

/-- After terms indexed `0` through `N`, the remainder is bounded by the first
omitted half-power on every smaller positive interval. -/
theorem HasHalfPowerExpansion.truncation_remainder {f : ℝ → ℂ} {a : ℂ⟦X⟧} {r R : ℝ}
    (h : HasHalfPowerExpansion f a r) (hR : R ∈ Ioo 0 r) (N : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ x ∈ Icc 0 R,
      ‖f x - ∑ j ∈ range (N + 1), coeff (j + 2) a * (Real.sqrt x : ℂ) ^ j‖ ≤
        M * x ^ (((N + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨M, hM, hbound⟩ := h.truncation_remainder_sqrt hR N
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  have hxexp : 1 / 2 * ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) / 2 := by ring
  rw [← hxexp, Real.rpow_mul_natCast hx.1, ← Real.sqrt_eq_rpow]
  exact hbound x hx

end AmericanPut.Formal
