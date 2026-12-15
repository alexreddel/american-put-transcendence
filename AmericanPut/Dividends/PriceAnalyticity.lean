import AmericanPut.Analysis.NormalPremiumAnalyticity
import AmericanPut.Dividends.HeatGap

/-! # Analyticity of the dividend premium in continuation -/

namespace AmericanPut.Dividends

open Analysis Filter MeasureTheory Set
open scoped Topology

private noncomputable def cashTailParameters (p : Parameters) : NormalPremiumParameters where
  volatility := p.volatility
  volatility_pos := p.volatility_pos
  drift := drift p
  rate := p.rate
  rate_nonneg := p.rate_pos.le

private noncomputable def stockTailParameters (p : Parameters) : NormalPremiumParameters where
  volatility := p.volatility
  volatility_pos := p.volatility_pos
  drift := drift p + p.volatility ^ 2
  rate := p.dividend
  rate_nonneg := p.dividend_nonneg

private theorem discountedNormalTail_cash (p : Parameters) {stock level t : ℝ}
    (hstock : 0 < stock) (hlevel : 0 < level) :
    discountedNormalTail (cashTailParameters p) stock (Real.log level) t =
      Real.exp (-p.rate * t) * normalCDF (-d₂ p stock level t) := by
  unfold discountedNormalTail normalPremiumArgument d₂
  rw [Real.log_div hstock.ne' hlevel.ne', ← neg_div]
  dsimp only [cashTailParameters]
  congr 2
  ring

private theorem discountedNormalTail_stock (p : Parameters) {stock level t : ℝ}
    (hstock : 0 < stock) (hlevel : 0 < level) (ht : 0 < t) :
    discountedNormalTail (stockTailParameters p) stock (Real.log level) t =
      Real.exp (-p.dividend * t) * normalCDF (-d₁ p stock level t) := by
  unfold discountedNormalTail normalPremiumArgument d₁ d₂
  rw [Real.log_div hstock.ne' hlevel.ne']
  dsimp only [stockTailParameters]
  congr 2
  field_simp [p.volatility_pos.ne', (Real.sqrt_pos.mpr ht).ne']
  rw [Real.sq_sqrt ht.le]
  ring

private theorem analyticAt_dividendEuropeanPut (p : Parameters) {stock t : ℝ}
    (hstock : 0 < stock) (ht : 0 < t) : AnalyticAt ℝ (europeanPut p stock) t := by
  have hCash := analyticAt_discountedNormalTail (cashTailParameters p) stock (Real.log p.strike) ht
  have hStock := analyticAt_discountedNormalTail (stockTailParameters p) stock (Real.log p.strike) ht
  refine ((analyticAt_const (v := p.strike) |>.fun_mul hCash).fun_sub
    (analyticAt_const (v := stock) |>.fun_mul hStock)).congr ?_
  filter_upwards [Ioi_mem_nhds ht] with t ht'
  simp only [europeanPut, discountedNormalTail_cash p hstock p.strike_pos,
    discountedNormalTail_stock p hstock p.strike_pos ht']

private noncomputable def extendedLogLevel (p : Parameters) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  heatLengthScale p * normalizedBoundaryGap p b (heatTimeScale p * t) +
    Real.log (perpetualBoundary p)

private theorem continuous_extendedLogLevel (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : Continuous (extendedLogLevel p b) := by
  unfold extendedLogLevel
  exact (continuous_const.mul ((continuous_normalizedGap p hb).comp
    (continuous_const.mul continuous_id))).add continuous_const

private theorem extendedLogLevel_eq (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) :
    extendedLogLevel p b t = Real.log (b t) := by
  rw [extendedLogLevel, normalizedBoundaryGap, ite_eq_left (mul_pos (heatTimeScale_pos p) ht),
    ← mul_assoc, inv_mul_cancel₀ (heatTimeScale_pos p).ne', one_mul, heatSpot,
    show heatLengthScale p * (Real.log (b t / perpetualBoundary p) / heatLengthScale p) =
        Real.log (b t / perpetualBoundary p) by field_simp [(heatLengthScale_pos p).ne'],
    Real.log_div (hb.interior _ ht).1.ne' (perpetualBoundary_pos p).ne', sub_add_cancel]

private theorem analyticAt_extendedLogLevel (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (hA : AnalyticAt ℝ b t) :
    AnalyticAt ℝ (extendedLogLevel p b) t := by
  apply (hA.log (hb.interior _ ht).1).congr
  filter_upwards [Ioi_mem_nhds ht] with v hv
  exact (extendedLogLevel_eq p hb hv).symm

/-- At each continuation point where the boundary is analytic, the
dividend-adjusted fixed-stock premium is analytic in maturity. -/
theorem analyticAt_premiumPut_of_boundary (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {stock t : ℝ} (ht : t ∈ continuationMaturities b stock)
    (hbA : AnalyticAt ℝ b t) : AnalyticAt ℝ (premiumPut p b stock) t := by
  have hstock : 0 < stock := (hb.interior _ ht.1).1.trans ht.2
  let ℓ := extendedLogLevel p b
  have hℓ : Continuous ℓ := continuous_extendedLogLevel p hb
  have hlt : ℓ t < Real.log stock := by
    rw [show ℓ t = Real.log (b t) from extendedLogLevel_eq p hb ht.1]
    exact Real.log_lt_log (hb.interior _ ht.1).1 ht.2
  have hℓA : AnalyticAt ℝ ℓ t := analyticAt_extendedLogLevel p hb ht.1 hbA
  let F (s : ℝ) := p.rate * p.strike * (∫ v in (0 : ℝ)..s,
      discountedNormalTail (cashTailParameters p) stock (ℓ (s - v)) v) -
    p.dividend * stock * (∫ v in (0 : ℝ)..s,
      discountedNormalTail (stockTailParameters p) stock (ℓ (s - v)) v)
  have hF : AnalyticAt ℝ F t :=
    (analyticAt_const.fun_mul (analyticAt_discountedNormalPremium
      (cashTailParameters p) hℓ ht.1 hlt hℓA)).fun_sub
        (analyticAt_const.fun_mul (analyticAt_discountedNormalPremium
          (stockTailParameters p) hℓ ht.1 hlt hℓA))
  apply ((analyticAt_dividendEuropeanPut p hstock ht.1).fun_add hF).congr
  filter_upwards [Ioi_mem_nhds ht.1] with s hs
  symm
  change premiumPut p b stock s = europeanPut p stock s + F s
  rw [premiumPut, ite_eq_left (show 0 < s from hs)]
  let A (v : ℝ) := discountedNormalTail (cashTailParameters p) stock (ℓ (s - v)) v
  let B (v : ℝ) := discountedNormalTail (stockTailParameters p) stock (ℓ (s - v)) v
  have hAi : IntervalIntegrable A volume 0 s := normalPremiumIntegrand_intervalIntegrable hℓ stock hs
  have hBi : IntervalIntegrable B volume 0 s := normalPremiumIntegrand_intervalIntegrable hℓ stock hs
  congr 1
  change (∫ v in (0 : ℝ)..s, exercisePremiumDensity p stock (b (s - v)) v) =
    p.rate * p.strike * (∫ v in (0 : ℝ)..s, A v) - p.dividend * stock * (∫ v in (0 : ℝ)..s, B v)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hAi.const_mul _) (hBi.const_mul _)]
  apply intervalIntegral.integral_congr_Ioo_of_le hs.le
  intro v hv
  have hrem : 0 < s - v := sub_pos.mpr hv.2
  have hlog : ℓ (s - v) = Real.log (b (s - v)) := extendedLogLevel_eq p hb hrem
  dsimp only [A, B]
  rw [hlog, discountedNormalTail_cash p hstock (hb.interior _ hrem).1,
    discountedNormalTail_stock p hstock (hb.interior _ hrem).1 hv.1]
  rfl

/-- An analytic boundary gives an analytic fixed-stock dividend premium
throughout the continuation maturities. -/
theorem analyticOnNhd_premiumPut_continuation (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hbA : AnalyticOnNhd ℝ b (Ioi 0)) (stock : ℝ) :
    AnalyticOnNhd ℝ (premiumPut p b stock) (continuationMaturities b stock) :=
  fun t ht ↦ analyticAt_premiumPut_of_boundary p hb ht (hbA t ht.1)

end AmericanPut.Dividends
