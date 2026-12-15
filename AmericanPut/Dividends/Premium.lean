import AmericanPut.Analysis.HeatGaussian
import AmericanPut.Dividends.Model
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Exercise-premium prices with a continuous dividend yield

The stock term in the truncated lognormal moment is discounted at the dividend
yield. Its contribution to the exercise premium has a minus sign.
-/

namespace AmericanPut.Dividends

open MeasureTheory Set

/-- The lower Black–Scholes normal argument at the exercise level. -/
noncomputable def d₂ (p : Parameters) (stock level time : ℝ) : ℝ :=
  (Real.log (stock / level) + drift p * time) / (p.volatility * Real.sqrt time)

/-- The upper Black–Scholes normal argument at the exercise level. -/
noncomputable def d₁ (p : Parameters) (stock level time : ℝ) : ℝ :=
  d₂ p stock level time + p.volatility * Real.sqrt time

/-- The European put price at a positive stock price and maturity. -/
noncomputable def europeanPut (p : Parameters) (stock time : ℝ) : ℝ :=
  p.strike * (Real.exp (-p.rate * time) * normalCDF (-d₂ p stock p.strike time)) -
    stock * (Real.exp (-p.dividend * time) * normalCDF (-d₁ p stock p.strike time))

/-- The expected discounted exercise source for an exercise region capped at a level. -/
noncomputable def exercisePremiumDensity (p : Parameters) (stock level time : ℝ) : ℝ :=
  p.rate * p.strike * (Real.exp (-p.rate * time) * normalCDF (-d₂ p stock level time)) -
    p.dividend * stock *
      (Real.exp (-p.dividend * time) * normalCDF (-d₁ p stock level time))

/-- The European value plus the premium associated with a candidate boundary. -/
noncomputable def premiumPut (p : Parameters) (b : ℝ → ℝ) (stock time : ℝ) : ℝ :=
  if 0 < time then
    europeanPut p stock time + (∫ u in (0 : ℝ)..time,
      exercisePremiumDensity p stock (b (time - u)) u)
  else max (p.strike - stock) 0

@[simp] theorem premiumPut_at_expiry (p : Parameters) (b : ℝ → ℝ) (stock : ℝ) :
    premiumPut p b stock 0 = max (p.strike - stock) 0 := by
  simp [premiumPut]

/-- The mean of the log stock-to-strike ratio after the given elapsed time. -/
noncomputable def logStockMean (p : Parameters) (stock time : ℝ) : ℝ :=
  Real.log (stock / p.strike) + drift p * time

private theorem sqrt_diffusionTime (p : Parameters) (time : ℝ) :
    Real.sqrt (2 * (diffusionTimeScale p * time)) = p.volatility * Real.sqrt time := by
  rw [show 2 * (diffusionTimeScale p * time) = p.volatility ^ 2 * time by
    unfold diffusionTimeScale
    ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq p.volatility_pos.le]

private theorem neg_d₂_eq_logStockMean (p : Parameters) {stock level time : ℝ}
    (hstock : 0 < stock) (hlevel : 0 < level) :
    -d₂ p stock level time = (Real.log (level / p.strike) - logStockMean p stock time) /
      Real.sqrt (2 * (diffusionTimeScale p * time)) := by
  rw [d₂, sqrt_diffusionTime, ← neg_div, logStockMean,
    Real.log_div hstock.ne' hlevel.ne', Real.log_div hstock.ne' p.strike_pos.ne',
    Real.log_div hlevel.ne' p.strike_pos.ne']
  congr 1
  ring

private theorem neg_d₁_eq_tiltedLogStockMean (p : Parameters) {stock level time : ℝ}
    (hstock : 0 < stock) (hlevel : 0 < level) (htime : 0 < time) :
    -d₁ p stock level time =
      (Real.log (level / p.strike) - (logStockMean p stock time + 2 * (diffusionTimeScale p * time))) /
        Real.sqrt (2 * (diffusionTimeScale p * time)) := by
  have hscale : 0 < 2 * (diffusionTimeScale p * time) := by
    unfold diffusionTimeScale
    positivity [p.volatility_pos]
  rw [d₁, neg_add, neg_d₂_eq_logStockMean p hstock hlevel, ← sqrt_diffusionTime]
  field_simp [(Real.sqrt_pos.mpr hscale).ne']
  rw [Real.sq_sqrt (by simpa only [mul_assoc] using hscale.le :
    0 ≤ 2 * diffusionTimeScale p * time)]
  ring

private theorem discountedStockMoment (p : Parameters) {stock : ℝ}
    (hstock : 0 < stock) (time : ℝ) :
    p.strike * (Real.exp (-p.rate * time) *
      Real.exp (logStockMean p stock time + diffusionTimeScale p * time)) =
        stock * Real.exp (-p.dividend * time) := by
  rw [← Real.exp_add, show -p.rate * time + (logStockMean p stock time +
      diffusionTimeScale p * time) = Real.log (stock / p.strike) + -p.dividend * time by
    unfold logStockMean drift diffusionTimeScale
    ring, Real.exp_add, Real.exp_log (div_pos hstock p.strike_pos)]
  field_simp [p.strike_pos.ne']

private theorem integral_heatGaussian_Iic {time : ℝ} (htime : 0 < time) (mean level : ℝ) :
    (∫ y in Iic level, heatGaussian time (y - mean)) =
      normalCDF ((level - mean) / Real.sqrt (2 * time)) := by
  calc
    (∫ y in Iic level, heatGaussian time (y - mean)) =
        ∫ y in Iic level, heatGaussian time (-y - -mean) := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [show -y - -mean = -(y - mean) by ring, heatGaussian_neg]
    _ = ∫ y in Ioi (-level), heatGaussian time (y - -mean) :=
      integral_comp_neg_Iic level (fun y ↦ heatGaussian time (y - -mean))
    _ = _ := by
      rw [← integral_Ici_eq_integral_Ioi, integral_heatGaussian_Ici htime]
      ring_nf

/-- A lower tail of the log-stock distribution, tilted by the stock price. -/
private theorem integral_exp_mul_heatGaussian_Iic {time : ℝ} (htime : 0 < time)
    (mean level : ℝ) :
    (∫ y in Iic level, Real.exp y * heatGaussian time (y - mean)) =
      Real.exp (mean + time) *
        normalCDF ((level - (mean + 2 * time)) / Real.sqrt (2 * time)) := by
  have htilt (y : ℝ) := heatGaussian_exp_mul htime 1 y mean
  simp only [one_mul, one_pow, mul_one] at htilt
  simp_rw [htilt, integral_const_mul, integral_heatGaussian_Iic htime]

/-- Truncating a cash payment and a stock payment at the same spot gives the
two Black–Scholes normal terms with their respective discount factors. -/
private theorem discountedCashStock_eq_heatIntegral (p : Parameters)
    (cash quantity : ℝ) {stock level time : ℝ}
    (hstock : 0 < stock) (hlevel : 0 < level) (htime : 0 < time) :
    Real.exp (-p.rate * time) *
      (∫ y in Iic (Real.log (level / p.strike)),
        (cash - quantity * p.strike * Real.exp y) *
          heatGaussian (diffusionTimeScale p * time) (y - logStockMean p stock time)) =
      cash * (Real.exp (-p.rate * time) * normalCDF (-d₂ p stock level time)) -
        quantity * stock *
          (Real.exp (-p.dividend * time) * normalCDF (-d₁ p stock level time)) := by
  let s := diffusionTimeScale p * time
  let mean := logStockMean p stock time
  let bound := Real.log (level / p.strike)
  have hs : 0 < s := by
    dsimp [s, diffusionTimeScale]
    positivity [p.volatility_pos]
  change Real.exp (-p.rate * time) *
      (∫ y in Iic bound, (cash - quantity * p.strike * Real.exp y) *
        heatGaussian s (y - mean)) = _
  have hkernel : Integrable (fun y ↦ heatGaussian s (y - mean)) := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using integrable_exp_mul_heatGaussian hs 0 mean
  have htiltedKernel : Integrable (fun y ↦ Real.exp y * heatGaussian s (y - mean)) := by
    simpa only [one_mul] using integrable_exp_mul_heatGaussian hs 1 mean
  have hcash := (hkernel.const_mul cash).restrict (s := Iic bound)
  have hstockKernel := (htiltedKernel.const_mul (quantity * p.strike)).restrict (s := Iic bound)
  simp_rw [sub_mul, mul_assoc (quantity * p.strike)]
  rw [integral_sub hcash hstockKernel]
  simp_rw [integral_const_mul, integral_heatGaussian_Iic hs,
    integral_exp_mul_heatGaussian_Iic hs]
  change Real.exp (-p.rate * time) * (cash * normalCDF
      ((bound - mean) / Real.sqrt (2 * s)) -
    (quantity * p.strike) * (Real.exp (mean + s) *
      normalCDF ((bound - (mean + 2 * s)) / Real.sqrt (2 * s)))) = _
  rw [← neg_d₂_eq_logStockMean p hstock hlevel, ← neg_d₁_eq_tiltedLogStockMean p hstock hlevel htime]
  have hmoment := discountedStockMoment p hstock time
  change p.strike * (Real.exp (-p.rate * time) * Real.exp (mean + s)) = _ at hmoment
  calc
    _ = cash * (Real.exp (-p.rate * time) * normalCDF (-d₂ p stock level time)) -
        quantity * (p.strike * (Real.exp (-p.rate * time) * Real.exp (mean + s))) *
          normalCDF (-d₁ p stock level time) := by ring
    _ = _ := by rw [hmoment]; ring

/-- The exercise source is rK − qS on the exercise region. Its heat evolution
contains both the cash and the stock terms. -/
theorem exercisePremiumDensity_eq_heatIntegral (p : Parameters) {stock level time : ℝ}
    (hstock : 0 < stock) (hlevel : 0 < level) (htime : 0 < time) :
    exercisePremiumDensity p stock level time =
      Real.exp (-p.rate * time) *
        (∫ y in Iic (Real.log (level / p.strike)),
          (p.rate * p.strike - p.dividend * p.strike * Real.exp y) *
            heatGaussian (diffusionTimeScale p * time) (y - logStockMean p stock time)) :=
  (discountedCashStock_eq_heatIntegral p (p.rate * p.strike) p.dividend hstock hlevel htime).symm

/-- The premium source contributes a nonnegative amount when the exercise
level is below the zero of rK − qS. -/
theorem exercisePremiumDensity_nonneg (p : Parameters) {stock level time : ℝ}
    (hstock : 0 < stock) (hlevel : 0 < level) (htime : 0 < time)
    (hcap : p.dividend * level ≤ p.rate * p.strike) :
    0 ≤ exercisePremiumDensity p stock level time := by
  rw [exercisePremiumDensity_eq_heatIntegral p hstock hlevel htime]
  refine mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Iic ?_)
  intro y hy
  have hstockBound : p.strike * Real.exp y ≤ level := by
    have h := Real.exp_le_exp.mpr (show y ≤ Real.log (level / p.strike) from hy)
    rw [Real.exp_log (div_pos hlevel p.strike_pos)] at h
    exact (le_div_iff₀' p.strike_pos).mp h
  apply mul_nonneg _ (heatGaussian_nonneg _ _)
  rw [mul_assoc, sub_nonneg]
  exact (mul_le_mul_of_nonneg_left hstockBound p.dividend_nonneg).trans hcap

/-- The source below an admissible boundary is nonnegative for every yield. -/
theorem exercisePremiumDensity_at_boundary_nonneg (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {stock elapsed remaining : ℝ}
    (hstock : 0 < stock) (helapsed : 0 < elapsed) (hremaining : 0 < remaining) :
    0 ≤ exercisePremiumDensity p stock (b remaining) elapsed := by
  have hcap : p.dividend * expiryBoundaryLimit p ≤ p.rate * p.strike := by
    unfold expiryBoundaryLimit
    split
    · exact mul_le_mul_of_nonneg_right ‹p.dividend ≤ p.rate› p.strike_pos.le
    · rename_i h
      have hq : 0 < p.dividend := p.rate_pos.trans (lt_of_not_ge h)
      rw [mul_comm p.dividend, div_mul_cancel₀ _ hq.ne']
  exact exercisePremiumDensity_nonneg p hstock (hb.interior remaining hremaining).1
    helapsed ((mul_le_mul_of_nonneg_left
      (hb.upper hremaining) p.dividend_nonneg).trans hcap)

/-- The discounted strike term bounds the premium source from above. -/
theorem exercisePremiumDensity_le_discountedStrike (p : Parameters) {stock : ℝ}
    (hstock : 0 ≤ stock) (level time : ℝ) :
    exercisePremiumDensity p stock level time ≤ p.rate * p.strike * Real.exp (-p.rate * time) := by
  have h₁ : 0 ≤ normalCDF (-d₁ p stock level time) :=
    ProbabilityTheory.cdf_nonneg _ _
  have h₂ : normalCDF (-d₂ p stock level time) ≤ 1 :=
    ProbabilityTheory.cdf_le_one _ _
  have hstockTerm : 0 ≤ p.dividend * stock *
      (Real.exp (-p.dividend * time) * normalCDF (-d₁ p stock level time)) :=
    mul_nonneg (mul_nonneg p.dividend_nonneg hstock) (mul_nonneg (Real.exp_pos _).le h₁)
  unfold exercisePremiumDensity
  calc
    _ ≤ p.rate * p.strike * (Real.exp (-p.rate * time) * normalCDF (-d₂ p stock level time)) :=
      sub_le_self _ hstockTerm
    _ ≤ _ := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le)
          (mul_nonneg p.rate_pos.le p.strike_pos.le)

/-- The candidate price formed with an admissible boundary lies above the
European value because its exercise source is nonnegative. -/
theorem europeanPut_le_premiumPut_at_boundary (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {stock time : ℝ}
    (hstock : 0 < stock) (htime : 0 < time) :
    europeanPut p stock time ≤ premiumPut p b stock time := by
  rw [premiumPut, ite_eq_left htime]
  refine le_add_of_nonneg_right ?_
  rw [intervalIntegral.integral_of_le htime.le]
  apply setIntegral_nonneg_ae measurableSet_Ioc
  filter_upwards [(volume : Measure ℝ).ae_ne time] with u hne hu
  exact exercisePremiumDensity_at_boundary_nonneg p hb hstock hu.1
    (sub_pos.mpr (lt_of_le_of_ne hu.2 hne))

/-- The European put equals the heat evolution of the payoff. -/
theorem europeanPut_eq_heatIntegral (p : Parameters) {stock time : ℝ}
    (hstock : 0 < stock) (htime : 0 < time) :
    europeanPut p stock time = Real.exp (-p.rate * time) *
      (∫ y : ℝ, max (p.strike - p.strike * Real.exp y) 0 *
        heatGaussian (diffusionTimeScale p * time) (y - logStockMean p stock time)) := by
  have h := discountedCashStock_eq_heatIntegral p p.strike 1 hstock p.strike_pos htime
  simp only [div_self p.strike_pos.ne', Real.log_one, one_mul] at h
  rw [europeanPut, ← h]
  congr 1
  have hpayoff (y : ℝ) : max (p.strike - p.strike * Real.exp y) 0 *
      heatGaussian (diffusionTimeScale p * time) (y - logStockMean p stock time) =
    (Iic (0 : ℝ)).indicator (fun z ↦ (p.strike - p.strike * Real.exp z) *
      heatGaussian (diffusionTimeScale p * time) (z - logStockMean p stock time)) y := by
    by_cases hy : y ≤ 0
    · rw [indicator_of_mem (show y ∈ Iic (0 : ℝ) from hy),
        max_eq_left (sub_nonneg.mpr ?_)]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hy) p.strike_pos.le
    · rw [indicator_of_notMem (show y ∉ Iic (0 : ℝ) from hy),
        max_eq_right (sub_nonpos.mpr ?_), zero_mul]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr (le_of_not_ge hy)) p.strike_pos.le
  simp_rw [hpayoff, integral_indicator measurableSet_Iic]

/-- Heat evolution of the payoff and exercise source gives the candidate price
in physical time and log-stock coordinates. -/
theorem premiumPut_eq_heatIntegral (p : Parameters) {b : ℝ → ℝ}
    (hb : ∀ time > 0, 0 < b time) {stock time : ℝ}
    (hstock : 0 < stock) (htime : 0 < time) :
    premiumPut p b stock time =
      Real.exp (-p.rate * time) *
        (∫ y : ℝ, max (p.strike - p.strike * Real.exp y) 0 *
          heatGaussian (diffusionTimeScale p * time) (y - logStockMean p stock time)) +
      (∫ u in (0 : ℝ)..time, Real.exp (-p.rate * u) *
        (∫ y in Iic (Real.log (b (time - u) / p.strike)),
          (p.rate * p.strike - p.dividend * p.strike * Real.exp y) *
            heatGaussian (diffusionTimeScale p * u) (y - logStockMean p stock u))) := by
  rw [premiumPut, ite_eq_left htime, europeanPut_eq_heatIntegral p hstock htime]
  congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le htime.le (fun u hu ↦ ?_)
  exact exercisePremiumDensity_eq_heatIntegral p hstock (hb _ (sub_pos.mpr hu.2)) hu.1

@[simp] theorem d₂_of_dividend_eq_zero (p : Parameters) (hq : p.dividend = 0)
    (stock level time : ℝ) :
    d₂ p stock level time = AmericanPut.d₂ p.toParameters stock level time := by
  simp [d₂, AmericanPut.d₂, drift, diffusionTimeScale, hq]

@[simp] theorem d₁_of_dividend_eq_zero (p : Parameters) (hq : p.dividend = 0)
    (stock level time : ℝ) :
    d₁ p stock level time = AmericanPut.d₁ p.toParameters stock level time := by
  simp only [d₁, AmericanPut.d₁, d₂_of_dividend_eq_zero p hq]

@[simp] theorem europeanPut_of_dividend_eq_zero (p : Parameters) (hq : p.dividend = 0)
    (stock time : ℝ) :
    europeanPut p stock time = AmericanPut.europeanPut p.toParameters stock time := by
  simp [europeanPut, AmericanPut.europeanPut, hq, mul_assoc]

@[simp] theorem premiumPut_of_dividend_eq_zero (p : Parameters) (hq : p.dividend = 0)
    (b : ℝ → ℝ) (stock : ℝ) {time : ℝ} (htime : 0 < time) :
    premiumPut p b stock time = AmericanPut.premiumPut p.toParameters b stock time := by
  simp [premiumPut, AmericanPut.premiumPut, exercisePremiumDensity, hq, htime,
    intervalIntegral.integral_const_mul]

end AmericanPut.Dividends
