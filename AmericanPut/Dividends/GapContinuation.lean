import AmericanPut.Analysis.RemainderContinuation

/-! # Taylor remainders for the dividend-weighted gap transform -/

namespace AmericanPut.Dividends

open Set

/-- The two exponential terms of the normalized heat source contribute
linearly to the Taylor remainder of the gap transform. -/
noncomputable def dividendGapRemainder (u : ℝ → ℝ) (J : ℕ) (A D ρ ℓ z : ℂ) : ℂ :=
  A * continuedGapRemainder u J ρ z - D * continuedGapRemainder u J (ρ - ℓ) z

theorem analyticOnNhd_dividendGapRemainder {u : ℝ → ℝ} (J : ℕ) (A D ρ ℓ : ℂ)
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    AnalyticOnNhd ℂ (dividendGapRemainder u J A D ρ ℓ) {z | -(J : ℝ) < (z ^ 2).re} :=
  (analyticOnNhd_const.mul (analyticOnNhd_continuedGapRemainder J ρ hu hM hdecay)).sub
    (analyticOnNhd_const.mul (analyticOnNhd_continuedGapRemainder J (ρ - ℓ) hu hM hdecay))

/-- Isolating the second transformed power leaves a remainder holomorphic
across the first singularity. -/
theorem dividendGapRemainder_one_sub_two {u : ℝ → ℝ} (A D ρ ℓ z : ℂ)
    (hu : Measurable u) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hz : 0 < (z ^ 2).re + 1) (hρ : ρ + z ≠ 0) (hℓ : ρ - ℓ + z ≠ 0) :
    dividendGapRemainder u 1 A D ρ ℓ z - dividendGapRemainder u 2 A D ρ ℓ z =
      ((A * (ρ + z) - D * (ρ - ℓ + z)) / 2) * gapTransform u 2 (z ^ 2) := by
  have h₁ := continuedGapRemainder_sub_succ (J := 1) le_rfl hu hM hdecay hz hρ
  have h₂ := continuedGapRemainder_sub_succ (J := 1) le_rfl hu hM hdecay hz hℓ
  norm_num [gapTaylorWeight] at h₁ h₂
  unfold dividendGapRemainder
  linear_combination A * h₁ - D * h₂

/-- The odd part of the quadratic term is independent of both exponents
when the source is normalized by A - D = 1. -/
theorem dividendGapRemainder_quadratic_odd {u : ℝ → ℝ} (A D ρ ℓ z : ℂ)
    (hAD : A - D = 1) (hu : Measurable u) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hz : 0 < (z ^ 2).re + 1)
    (hρ : ρ + z ≠ 0) (hℓ : ρ - ℓ + z ≠ 0)
    (hρ' : ρ + -z ≠ 0) (hℓ' : ρ - ℓ + -z ≠ 0) :
    (dividendGapRemainder u 1 A D ρ ℓ z - dividendGapRemainder u 2 A D ρ ℓ z) -
      (dividendGapRemainder u 1 A D ρ ℓ (-z) - dividendGapRemainder u 2 A D ρ ℓ (-z)) =
      z * gapTransform u 2 (z ^ 2) := by
  rw [dividendGapRemainder_one_sub_two A D ρ ℓ z hu hM hdecay hz hρ hℓ,
    dividendGapRemainder_one_sub_two A D ρ ℓ (-z) hu hM hdecay
      (by simpa only [neg_sq] using hz) hρ' hℓ', neg_sq]
  linear_combination z * gapTransform u 2 (z ^ 2) * hAD

end AmericanPut.Dividends
