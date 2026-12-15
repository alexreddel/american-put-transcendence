import AmericanPut.Analysis.PriceJump

/-! # The first jump for a dividend-weighted heat source

After normalisation the source is a difference of exponentials. Each
exponential contributes its own delayed kernel. Their amplitudes differ by
one, so the quadratic jump is independent of the dividend yield.
-/

namespace AmericanPut.Dividends

open Set

/-- The delayed kernel of the source with amplitudes A and D and exponents
minus ρ and minus (ρ - ℓ). -/
noncomputable def dividendBankKernel (A D ρ ℓ ω : ℂ) (s : ℕ) (x : ℝ) : ℂ :=
  A * bankKernel ρ ω s x - D * bankKernel (ρ - ℓ) ω s x

@[simp]
theorem dividendBankKernel_zero (A D ρ ℓ ω : ℂ) (x : ℝ) :
    dividendBankKernel A D ρ ℓ ω 0 x = 0 := by
  simp [dividendBankKernel]

theorem dividendBankKernel_one_sub (A D ρ ℓ : ℂ) (hAD : A - D = 1) (x : ℝ) :
    dividendBankKernel A D ρ ℓ Complex.I 1 x -
      dividendBankKernel A D ρ ℓ (-Complex.I) 1 x = Complex.I * (Real.sqrt x : ℂ) := by
  simp only [dividendBankKernel, bankKernel, Nat.one_ne_zero, ite_false, gapTaylorWeight]
  norm_num
  linear_combination (Complex.I * (Real.sqrt x : ℂ)) * hAD

/-- The quadratic jump used by the formal obstruction follows from the
two weighted bank identities for every pair of amplitudes with A - D = 1. -/
theorem first_boundary_jump_from_dividend_bank_identities (A D ρ ℓ : ℂ) (hAD : A - D = 1)
    {Yplus Yminus J : ℝ → ℂ}
    (hY : EqOn Yplus Yminus (Iio (1 : ℝ))) (hY₀ : ∀ x ≤ 0, Yminus x = 0)
    (hJ₀ : ∀ x ≤ 0, J x = 0)
    (hplus : ∀ x > 0, J x =
      Yplus x + jumpOperator (dividendBankKernel A D ρ ℓ Complex.I) J x)
    (hminus : ∀ x > 0, J x =
      Yminus x + jumpOperator (dividendBankKernel A D ρ ℓ (-Complex.I)) J x)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Yminus (x + 1) - Yplus (x + 1) =
      Complex.I * (Real.sqrt (x + 1) : ℂ) * rayConvolution Yplus Yplus x := by
  rw [first_boundary_jump_from_kernels (dividendBankKernel_zero A D ρ ℓ Complex.I)
    (dividendBankKernel_zero A D ρ ℓ (-Complex.I)) hY hY₀ hJ₀ hplus hminus hx,
    dividendBankKernel_one_sub A D ρ ℓ hAD]

end AmericanPut.Dividends
