import AmericanPut.Analysis.MildHeatBalance
import AmericanPut.Dividends.BoundaryCoordinates
import AmericanPut.Dividends.InitialHeat
import AmericanPut.Dividends.Premium

/-! # The dividend premium in heat coordinates -/

namespace AmericanPut.Dividends

open MeasureTheory Set

private theorem heatLengthScale_sq (p : Parameters) :
    heatLengthScale p ^ 2 = diffusionTimeScale p / heatTimeScale p :=
  Real.sq_sqrt (div_nonneg (diffusionTimeScale_pos p).le (heatTimeScale_pos p).le)

theorem heatDrift_mul_lengthScale (p : Parameters) :
    -2 * heatDrift p * heatLengthScale p = drift p / heatTimeScale p := by
  have ha := diffusionTimeScale_pos p
  have hk := heatTimeScale_pos p
  rw [heatDrift, heatLengthScale, Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
  field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hk).ne', hk.ne']
  rw [Real.sq_sqrt hk.le]

theorem dividend_div_heatTimeScale (p : Parameters) :
    p.dividend / heatTimeScale p = 1 - (heatLengthScale p - heatDrift p) ^ 2 := by
  have hs := heatLengthScale_sq p
  have hρ := rate_div_heatTimeScale p
  have hℓ := heatDrift_mul_lengthScale p
  unfold drift at hℓ
  rw [sub_div, sub_div] at hℓ
  linear_combination hℓ + hρ + hs

theorem heatSpot_stockAtHeatCoordinate (p : Parameters) (x : ℝ) :
    heatSpot p (stockAtHeatCoordinate p x) = x := by
  rw [heatSpot, stockAtHeatCoordinate, mul_div_cancel_left₀ _ (perpetualBoundary_pos p).ne',
    Real.log_exp, mul_div_cancel_left₀ _ (heatLengthScale_pos p).ne']

theorem stockAtHeatCoordinate_heatSpot (p : Parameters) {stock : ℝ} (hstock : 0 < stock) :
    stockAtHeatCoordinate p (heatSpot p stock) = stock := by
  rw [stockAtHeatCoordinate, heatSpot,
    show heatLengthScale p * (Real.log (stock / perpetualBoundary p) / heatLengthScale p) =
      Real.log (stock / perpetualBoundary p) by field_simp [(heatLengthScale_pos p).ne'],
    Real.exp_log (div_pos hstock (perpetualBoundary_pos p))]
  field_simp [(perpetualBoundary_pos p).ne']

private noncomputable def logCoordinate (p : Parameters) (y : ℝ) : ℝ :=
  heatLengthScale p * y + Real.log (perpetualBoundary p / p.strike)

private theorem logCoordinate_eq_logStock (p : Parameters) (y : ℝ) :
    logCoordinate p y = Real.log (stockAtHeatCoordinate p y / p.strike) := by
  rw [stockAtHeatCoordinate, show ∀ (a b c : ℝ), a * b / c = b * (a / c) by intros; ring,
    Real.log_mul (Real.exp_pos _).ne' (div_pos (perpetualBoundary_pos p) p.strike_pos).ne',
    Real.log_exp]
  rfl

private theorem stockAtHeatCoordinate_eq_exp_logCoordinate (p : Parameters) (y : ℝ) :
    p.strike * Real.exp (logCoordinate p y) = stockAtHeatCoordinate p y := by
  rw [logCoordinate_eq_logStock, Real.exp_log (div_pos (stockAtHeatCoordinate_pos p y) p.strike_pos)]
  field_simp [p.strike_pos.ne']

private theorem heatGaussian_scale {a : ℝ} (ha : 0 < a) (t x : ℝ) :
    a * heatGaussian (a ^ 2 * t) (a * x) = heatGaussian t x := by
  rw [heatGaussian, heatGaussian, show 4 * Real.pi * (a ^ 2 * t) = a ^ 2 * (4 * Real.pi * t) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le, mul_inv_rev,
    show -(a * x) ^ 2 / (4 * (a ^ 2 * t)) = -(x ^ 2) / (4 * t) by
      rw [mul_pow, show 4 * (a ^ 2 * t) = a ^ 2 * (4 * t) by ring, ← mul_neg,
        mul_div_mul_left _ _ (pow_ne_zero _ ha.ne')]]
  field_simp [ha.ne']

private theorem integral_logCoordinate (p : Parameters) (F : ℝ → ℝ) :
    (∫ z : ℝ, F z) = heatLengthScale p * ∫ y : ℝ, F (logCoordinate p y) := by
  have h := Measure.integral_comp_mul_left
    (fun z ↦ F (z + Real.log (perpetualBoundary p / p.strike))) (heatLengthScale p)
  rw [integral_add_right_eq_self, abs_of_pos (inv_pos.mpr (heatLengthScale_pos p)), smul_eq_mul] at h
  change (∫ y : ℝ, F (logCoordinate p y)) = _ at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (heatLengthScale_pos p).ne', one_mul]

private theorem normalized_discountedGaussian (p : Parameters) {t : ℝ} (ht : 0 < t)
    (x y : ℝ) :
    Real.exp (t - heatDrift p * x - p.rate * ((heatTimeScale p)⁻¹ * t)) *
      (heatLengthScale p * heatGaussian (diffusionTimeScale p * ((heatTimeScale p)⁻¹ * t))
        (logCoordinate p y - logStockMean p (stockAtHeatCoordinate p x) ((heatTimeScale p)⁻¹ * t))) =
      Real.exp (-heatDrift p * y) * heatGaussian t (x - y) := by
  have hv : diffusionTimeScale p * ((heatTimeScale p)⁻¹ * t) = heatLengthScale p ^ 2 * t := by
    rw [heatLengthScale_sq, div_eq_mul_inv, mul_assoc]
  have hx : logCoordinate p y -
      logStockMean p (stockAtHeatCoordinate p x) ((heatTimeScale p)⁻¹ * t) =
        heatLengthScale p * (y - (x + 2 * (-heatDrift p) * t)) := by
    rw [logStockMean, ← logCoordinate_eq_logStock]
    have hm : drift p * (heatTimeScale p)⁻¹ = -2 * heatDrift p * heatLengthScale p := by
      rw [heatDrift_mul_lengthScale, div_eq_mul_inv]
    rw [← mul_assoc (drift p), hm]
    unfold logCoordinate
    ring
  have hexp : t - heatDrift p * x - p.rate * ((heatTimeScale p)⁻¹ * t) =
      -heatDrift p * x + (-heatDrift p) ^ 2 * t := by
    rw [← mul_assoc, ← div_eq_mul_inv, rate_div_heatTimeScale]
    ring
  rw [hv, hx, heatGaussian_scale (heatLengthScale_pos p), hexp, ← heatGaussian_exp_mul ht]
  rw [show x - y = -(y - x) by ring, heatGaussian_neg, neg_mul]

private theorem normalized_discountedHeatIntegral (p : Parameters) {t : ℝ} (ht : 0 < t)
    (x : ℝ) (F : ℝ → ℝ) :
    Real.exp (t - heatDrift p * x - p.rate * ((heatTimeScale p)⁻¹ * t)) *
      (∫ z : ℝ, F z * heatGaussian (diffusionTimeScale p * ((heatTimeScale p)⁻¹ * t))
        (z - logStockMean p (stockAtHeatCoordinate p x) ((heatTimeScale p)⁻¹ * t))) =
    heatFlow t (fun y ↦ Real.exp (-heatDrift p * y) * F (logCoordinate p y)) x := by
  rw [integral_logCoordinate p, ← mul_assoc, ← integral_const_mul, heatFlow]
  apply integral_congr_ae
  filter_upwards with y
  linear_combination F (logCoordinate p y) * normalized_discountedGaussian p ht x y

/-- The expiry payoff in dividend-adjusted heat coordinates. -/
noncomputable def heatExpiryPayoff (p : Parameters) (y : ℝ) : ℝ :=
  Real.exp (-heatDrift p * y) * max (p.strike - stockAtHeatCoordinate p y) 0 / initialHeatScale p

/-- The full-line early exercise source in dividend-adjusted heat coordinates. -/
noncomputable def heatPremiumSource (p : Parameters) (u : ℝ → ℝ) (t : ℝ) : ℝ → ℝ :=
  (Iic (u t)).indicator (fun y ↦ Real.exp t * heatSourceWeight p y)

/-- The Gaussian evolution of the expiry payoff is the normalized European price. -/
theorem europeanPut_eq_heatFlow (p : Parameters) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Real.exp t * (heatPriceFactor p (stockAtHeatCoordinate p x) *
      europeanPut p (stockAtHeatCoordinate p x) ((heatTimeScale p)⁻¹ * t)) =
      heatFlow t (heatExpiryPayoff p) x := by
  rw [europeanPut_eq_heatIntegral p (stockAtHeatCoordinate_pos p x)
    (mul_pos (inv_pos.mpr (heatTimeScale_pos p)) ht),
    heatPriceFactor, heatSpot_stockAtHeatCoordinate]
  change Real.exp t * (Real.exp (-heatDrift p * x) / initialHeatScale p * _) = _
  rw [show ∀ (a b c d e : ℝ), a * (b / c * (d * e)) = (a * b * d * e) / c by intros; ring]
  rw [← Real.exp_add, ← Real.exp_add]
  simp only [neg_mul, ← sub_eq_add_neg]
  rw [normalized_discountedHeatIntegral p ht x]
  unfold heatFlow heatExpiryPayoff
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  rw [stockAtHeatCoordinate_eq_exp_logCoordinate]
  ring

private theorem logCoordinate_le_log (p : Parameters) {level : ℝ} (hlevel : 0 < level) (y : ℝ) :
    logCoordinate p y ≤ Real.log (level / p.strike) ↔ y ≤ heatSpot p level := by
  rw [logCoordinate, heatSpot, le_div_iff₀ (heatLengthScale_pos p),
    Real.log_div (perpetualBoundary_pos p).ne' p.strike_pos.ne',
    Real.log_div hlevel.ne' p.strike_pos.ne',
    Real.log_div hlevel.ne' (perpetualBoundary_pos p).ne']
  constructor <;> intro h <;> linarith

/-- At a positive elapsed maturity the exercise rate is the heat kernel
applied to the normalized, truncated cash-minus-stock source. -/
theorem exercisePremiumDensity_eq_heatFlow (p : Parameters) {t level : ℝ} (ht : 0 < t)
    (hl : 0 < level) (x : ℝ) :
    Real.exp t * (heatPriceFactor p (stockAtHeatCoordinate p x) *
      exercisePremiumDensity p (stockAtHeatCoordinate p x) level ((heatTimeScale p)⁻¹ * t)) =
      heatTimeScale p * heatFlow t ((Iic (heatSpot p level)).indicator (heatSourceWeight p)) x := by
  rw [exercisePremiumDensity_eq_heatIntegral p (stockAtHeatCoordinate_pos p x) hl
    (mul_pos (inv_pos.mpr (heatTimeScale_pos p)) ht),
    heatPriceFactor, heatSpot_stockAtHeatCoordinate]
  change Real.exp t * (Real.exp (-heatDrift p * x) / initialHeatScale p * _) = _
  rw [show ∀ (a b c d e : ℝ), a * (b / c * (d * e)) = (a * b * d * e) / c by intros; ring,
    ← Real.exp_add, ← Real.exp_add]
  simp only [neg_mul, ← sub_eq_add_neg]
  let F := (Iic (Real.log (level / p.strike))).indicator
    (fun z ↦ p.rate * p.strike - p.dividend * p.strike * Real.exp z)
  have hF :
      (∫ y in Iic (Real.log (level / p.strike)),
        (p.rate * p.strike - p.dividend * p.strike * Real.exp y) *
          heatGaussian (diffusionTimeScale p * ((heatTimeScale p)⁻¹ * t))
            (y - logStockMean p (stockAtHeatCoordinate p x) ((heatTimeScale p)⁻¹ * t))) =
        ∫ y : ℝ, F y * heatGaussian (diffusionTimeScale p * ((heatTimeScale p)⁻¹ * t))
          (y - logStockMean p (stockAtHeatCoordinate p x) ((heatTimeScale p)⁻¹ * t)) := by
    rw [← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [F]
    by_cases hy : y ∈ Iic (Real.log (level / p.strike))
    · simp only [indicator_of_mem hy]
    · simp only [indicator_of_notMem hy, zero_mul]
  rw [hF, normalized_discountedHeatIntegral p ht x F]
  unfold heatFlow
  rw [← integral_div, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hy : logCoordinate p y ∈ Iic (Real.log (level / p.strike)) ↔ y ∈ Iic (heatSpot p level) :=
    logCoordinate_le_log p hl y
  by_cases hm : y ∈ Iic (heatSpot p level)
  · simp only [F, indicator_of_mem (hy.mpr hm), indicator_of_mem hm]
    rw [mul_assoc p.dividend, stockAtHeatCoordinate_eq_exp_logCoordinate]
    unfold heatSourceWeight initialHeatScale stockAtHeatCoordinate
    rw [div_div_eq_mul_div]
    ring
  · have hml : logCoordinate p y ∉ Iic (Real.log (level / p.strike)) := fun h ↦ hm (hy.mp h)
    simp only [F, indicator_of_notMem hml, indicator_of_notMem hm, mul_zero, zero_div]

/-- The normalized dividend premium is the full-line evolution of the payoff
and the moving exercise source. -/
theorem premiumPut_eq_heatPotential_of_boundary_pos (p : Parameters) {b : ℝ → ℝ}
    (hb : ∀ t > 0, 0 < b t)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Real.exp t * (heatPriceFactor p (stockAtHeatCoordinate p x) *
      premiumPut p b (stockAtHeatCoordinate p x) ((heatTimeScale p)⁻¹ * t)) =
      heatFlow t (heatExpiryPayoff p) x +
        ∫ v in Ioo 0 t, heatFlow (t - v) (heatPremiumSource p (normalizedBoundaryGap p b) v) x := by
  let a := (heatTimeScale p)⁻¹
  have ha : 0 < a := inv_pos.mpr (heatTimeScale_pos p)
  let stock := stockAtHeatCoordinate p x
  let f (u : ℝ) := exercisePremiumDensity p stock (b (a * t - u)) u
  change Real.exp t * (heatPriceFactor p stock * premiumPut p b stock (a * t)) = _
  rw [premiumPut, ite_eq_left (mul_pos ha ht), mul_add, mul_add, europeanPut_eq_heatFlow p ht x]
  congr 1
  change Real.exp t * (heatPriceFactor p stock * (∫ u in (0 : ℝ)..a * t, f u)) = _
  have hchange : (∫ u in (0 : ℝ)..a * t, f u) = a * ∫ u in (0 : ℝ)..t, f (a * u) := by
    simpa only [mul_zero, smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := t) f a).symm
  rw [hchange, ← mul_assoc, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  let g (v : ℝ) := heatFlow (t - v) (heatPremiumSource p (normalizedBoundaryGap p b) v) x
  have hreflect : (∫ u in (0 : ℝ)..t, g (t - u)) = ∫ v in Ioo 0 t, g v := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero,
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  change _ = ∫ v in Ioo 0 t, g v
  rw [← hreflect]
  apply intervalIntegral.integral_congr_Ioo_of_le ht.le
  intro u hu
  have hrem : 0 < t - u := sub_pos.mpr hu.2
  have hlevel : 0 < b (a * (t - u)) := hb _ (mul_pos ha hrem)
  have hden := exercisePremiumDensity_eq_heatFlow p hu.1 hlevel x
  have he : Real.exp t = Real.exp (t - u) * Real.exp u := by
    rw [← Real.exp_add, sub_add_cancel]
  have hκ : a * heatTimeScale p = 1 := inv_mul_cancel₀ (heatTimeScale_pos p).ne'
  have hSource :
      heatPremiumSource p (normalizedBoundaryGap p b) (t - u) =
        fun y ↦ Real.exp (t - u) *
          (Iic (heatSpot p (b (a * (t - u))))).indicator (heatSourceWeight p) y := by
    funext y
    simp only [heatPremiumSource, normalizedBoundaryGap, hrem, ite_true, a]
    by_cases hy : y ∈ Iic (heatSpot p (b ((heatTimeScale p)⁻¹ * (t - u)))) <;> simp [hy]
  dsimp only [f, g, stock, Pi.mul_apply]
  rw [show a * t - a * u = a * (t - u) by ring, he,
    show ∀ (E R N B X : ℝ), (E * R * N * B) * X = E * B * (R * (N * X)) by intros; ring]
  change Real.exp (t - u) * a * _ = _
  rw [hden, mul_assoc (Real.exp _) a, ← mul_assoc a, hκ, one_mul, sub_sub_cancel, hSource]
  unfold heatFlow
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

theorem premiumPut_eq_heatPotential (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Real.exp t * (heatPriceFactor p (stockAtHeatCoordinate p x) *
      premiumPut p b (stockAtHeatCoordinate p x) ((heatTimeScale p)⁻¹ * t)) =
      heatFlow t (heatExpiryPayoff p) x +
        ∫ v in Ioo 0 t, heatFlow (t - v) (heatPremiumSource p (normalizedBoundaryGap p b) v) x :=
  premiumPut_eq_heatPotential_of_boundary_pos p (fun t ht ↦ (hb.interior t ht).1) ht x

end AmericanPut.Dividends
