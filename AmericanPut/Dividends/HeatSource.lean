import AmericanPut.Dividends.BankKernel
import AmericanPut.Dividends.Model

/-! # Heat normalization of the dividend-paying exercise source -/

namespace AmericanPut.Dividends

/-- Scale for time to maturity in the heat equation. -/
noncomputable def heatTimeScale (p : Parameters) : ℝ :=
  p.rate + drift p ^ 2 / (4 * diffusionTimeScale p)

theorem heatTimeScale_pos (p : Parameters) : 0 < heatTimeScale p :=
  add_pos_of_pos_of_nonneg p.rate_pos
    (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (diffusionTimeScale_pos p).le))

/-- Scale for log spot relative to the perpetual boundary. -/
noncomputable def heatLengthScale (p : Parameters) : ℝ :=
  Real.sqrt (diffusionTimeScale p / heatTimeScale p)

theorem heatLengthScale_pos (p : Parameters) : 0 < heatLengthScale p :=
  Real.sqrt_pos.mpr (div_pos (diffusionTimeScale_pos p) (heatTimeScale_pos p))

noncomputable def heatDrift (p : Parameters) : ℝ :=
  -drift p / (2 * Real.sqrt (diffusionTimeScale p * heatTimeScale p))

private theorem heat_scale_identity (p : Parameters) :
    4 * diffusionTimeScale p * heatTimeScale p =
      4 * diffusionTimeScale p * p.rate + drift p ^ 2 := by
  unfold heatTimeScale
  field_simp [(diffusionTimeScale_pos p).ne']

theorem rate_div_heatTimeScale (p : Parameters) :
    p.rate / heatTimeScale p = 1 - heatDrift p ^ 2 := by
  have ha := diffusionTimeScale_pos p
  have ht := heatTimeScale_pos p
  have hden : 0 < 4 * diffusionTimeScale p * heatTimeScale p := by positivity
  have hdenEq : (2 * Real.sqrt (diffusionTimeScale p * heatTimeScale p)) ^ 2 =
      4 * diffusionTimeScale p * heatTimeScale p := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha.le ht.le)]
    ring
  rw [heatDrift, div_pow, neg_sq, hdenEq]
  calc
    p.rate / heatTimeScale p =
        (4 * diffusionTimeScale p * p.rate) / (4 * diffusionTimeScale p * heatTimeScale p) := by
          field_simp [ha.ne', ht.ne']
    _ = 1 - drift p ^ 2 / (4 * diffusionTimeScale p * heatTimeScale p) := by
          rw [← div_self hden.ne', ← sub_div]
          congr 1
          linarith only [heat_scale_identity p]

theorem heatLengthScale_mul_perpetualExponent (p : Parameters) :
    heatLengthScale p * perpetualExponent p = 1 - heatDrift p := by
  have ha := diffusionTimeScale_pos p
  have ht := heatTimeScale_pos p
  let s := Real.sqrt (diffusionTimeScale p * heatTimeScale p)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos ha ht)
  have hprod : heatLengthScale p * s = diffusionTimeScale p := by
    rw [heatLengthScale, Real.sqrt_div ha.le]
    dsimp only [s]
    rw [Real.sqrt_mul ha.le, mul_comm (Real.sqrt (diffusionTimeScale p))
      (Real.sqrt (heatTimeScale p)), ← mul_assoc,
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr ht).ne', ← sq, Real.sq_sqrt ha.le]
  have hdisc : Real.sqrt (drift p ^ 2 + 4 * diffusionTimeScale p * p.rate) = 2 * s := by
    rw [show drift p ^ 2 + 4 * diffusionTimeScale p * p.rate =
        2 ^ 2 * (diffusionTimeScale p * heatTimeScale p) by
      nlinarith only [heat_scale_identity p],
      Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq (by norm_num)]
  have hlen : heatLengthScale p = diffusionTimeScale p / s :=
    (eq_div_iff hs.ne').mpr hprod
  rw [hlen, perpetualExponent, hdisc]
  change (diffusionTimeScale p / s) * ((drift p + 2 * s) / (2 * diffusionTimeScale p)) =
    1 - (-drift p / (2 * s))
  field_simp [ha.ne', hs.ne']
  <;> ring

/-- The normalized log distance from the perpetual boundary. -/
noncomputable def heatSpot (p : Parameters) (stock : ℝ) : ℝ :=
  Real.log (stock / perpetualBoundary p) / heatLengthScale p

theorem heatSpot_pos (p : Parameters) {stock : ℝ} (hs : perpetualBoundary p < stock) :
    0 < heatSpot p stock :=
  div_pos (Real.log_pos ((one_lt_div (perpetualBoundary_pos p)).2 hs)) (heatLengthScale_pos p)

/-- The log boundary gap in heat coordinates, multiplied by the time exponential. -/
noncomputable def heatBoundaryGap (p : Parameters) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp t * heatSpot p (b ((heatTimeScale p)⁻¹ * t))

/-- The exercise source rK - qS is strictly positive at the perpetual threshold. -/
theorem perpetualExerciseSource_pos (p : Parameters) :
    0 < p.rate * p.strike - p.dividend * perpetualBoundary p := by
  rw [perpetualBoundary_discountedExerciseRate]
  exact mul_pos (mul_pos (diffusionTimeScale_pos p) (perpetualExponent_pos p)) p.strike_pos

noncomputable def cashSourceAmplitude (p : Parameters) : ℝ :=
  p.rate * p.strike / (p.rate * p.strike - p.dividend * perpetualBoundary p)

noncomputable def stockSourceAmplitude (p : Parameters) : ℝ :=
  p.dividend * perpetualBoundary p / (p.rate * p.strike - p.dividend * perpetualBoundary p)

theorem cashSourceAmplitude_sub_stockSourceAmplitude (p : Parameters) :
    cashSourceAmplitude p - stockSourceAmplitude p = 1 := by
  rw [cashSourceAmplitude, stockSourceAmplitude, ← sub_div,
    div_self (perpetualExerciseSource_pos p).ne']

/-- The exercise source in heat coordinates, divided by its value at the
perpetual exercise threshold. -/
noncomputable def heatSourceWeight (p : Parameters) (y : ℝ) : ℝ :=
  Real.exp (-heatDrift p * y) *
    (p.rate * p.strike - p.dividend * (perpetualBoundary p * Real.exp (heatLengthScale p * y))) /
      (p.rate * p.strike - p.dividend * perpetualBoundary p)

theorem heatSourceWeight_eq_exponentials (p : Parameters) (y : ℝ) :
    heatSourceWeight p y =
      cashSourceAmplitude p * Real.exp (-heatDrift p * y) -
        stockSourceAmplitude p * Real.exp (-(heatDrift p - heatLengthScale p) * y) := by
  rw [show -(heatDrift p - heatLengthScale p) * y =
      -heatDrift p * y + heatLengthScale p * y by ring, Real.exp_add]
  unfold heatSourceWeight cashSourceAmplitude stockSourceAmplitude
  field_simp [(perpetualExerciseSource_pos p).ne']

@[simp]
theorem heatSourceWeight_zero (p : Parameters) : heatSourceWeight p 0 = 1 := by
  simp [heatSourceWeight, (perpetualExerciseSource_pos p).ne']

/-- The stationary solution used when subtracting the perpetual put price. -/
noncomputable def perpetualPut (p : Parameters) (stock : ℝ) : ℝ :=
  if stock ≤ perpetualBoundary p then p.strike - stock else
    (p.strike - perpetualBoundary p) *
      Real.rpow (stock / perpetualBoundary p) (-perpetualExponent p)

noncomputable def heatPriceFactor (p : Parameters) (stock : ℝ) : ℝ :=
  Real.exp (-heatDrift p * heatSpot p stock) /
    ((p.rate * p.strike - p.dividend * perpetualBoundary p) / heatTimeScale p)

/-- The difference between the stationary and finite-maturity prices in
heat coordinates at a fixed physical stock price. -/
noncomputable def heatPriceGap (p : Parameters) (V : ℝ → ℝ → ℝ) (stock t : ℝ) : ℝ :=
  Real.exp t * (heatPriceFactor p stock * perpetualPut p stock -
    heatPriceFactor p stock * V stock ((heatTimeScale p)⁻¹ * t))

/-- In Black–Scholes heat coordinates, the quadratic difference of the bank
coefficients is independent of the dividend yield. -/
theorem heatSource_quadratic_bank_difference (p : Parameters) (x : ℝ) :
    dividendBankKernel (cashSourceAmplitude p) (stockSourceAmplitude p)
        (heatDrift p) (heatLengthScale p) Complex.I 1 x -
      dividendBankKernel (cashSourceAmplitude p) (stockSourceAmplitude p)
        (heatDrift p) (heatLengthScale p) (-Complex.I) 1 x =
          Complex.I * (Real.sqrt x : ℂ) := by
  apply dividendBankKernel_one_sub
  exact_mod_cast cashSourceAmplitude_sub_stockSourceAmplitude p

end AmericanPut.Dividends
