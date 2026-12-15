import AmericanPut.Stochastic.ExerciseRate
import AmericanPut.Dividends.Premium

/-! # Deterministic Gaussian expectations for dividend put pricing -/

namespace AmericanPut.Stochastic

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def logStockRatio (p : Dividends.Parameters) (W : ℝ≥0 → Ω → ℝ)
    (stock : ℝ) (time : ℝ≥0) (ω : Ω) : ℝ :=
  Dividends.logStockMean p stock time + p.volatility * W time ω

private theorem stockProcess_eq_exp_logStockRatio (p : Dividends.Parameters) (W : ℝ≥0 → Ω → ℝ)
    {stock : ℝ} (hstock : 0 < stock) (time : ℝ≥0) (ω : Ω) :
    stockProcess p W stock time ω = p.strike * Real.exp (logStockRatio p W stock time ω) := by
  unfold stockProcess logStockRatio Dividends.logStockMean
  rw [add_assoc, Real.exp_add (Real.log _), Real.exp_log (div_pos hstock p.strike_pos)]
  field_simp [p.strike_pos.ne']

private theorem hasLaw_logStockRatio (p : Dividends.Parameters) {μ : Measure Ω}
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) (stock : ℝ) (time : ℝ≥0) :
    HasLaw (logStockRatio p W stock time)
      (gaussianReal (Dividends.logStockMean p stock time)
        (Real.toNNReal (2 * (Dividends.diffusionTimeScale p * time)))) μ := by
  have h := gaussianReal_const_add (gaussianReal_const_mul (hW.hasLaw_eval time) p.volatility)
    (Dividends.logStockMean p stock time)
  have hv : NNReal.mk (p.volatility ^ 2) (sq_nonneg _) * time =
      Real.toNNReal (2 * (Dividends.diffusionTimeScale p * time)) := by
    apply NNReal.eq
    have hs : 0 ≤ Dividends.diffusionTimeScale p * (time : ℝ) :=
      mul_nonneg (Dividends.diffusionTimeScale_pos p).le time.2
    rw [Real.coe_toNNReal _ (mul_nonneg (by norm_num) hs)]
    unfold Dividends.diffusionTimeScale
    change p.volatility ^ 2 * (time : ℝ) = _
    ring
  change HasLaw (fun ω ↦ Dividends.logStockMean p stock time + p.volatility * W time ω) _ μ
  simpa only [mul_zero, zero_add, hv] using h

private theorem integral_logStockRatio_eq_heatIntegral (p : Dividends.Parameters) (μ : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) (stock : ℝ)
    {time : ℝ≥0} (htime : 0 < time) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ ω, f (logStockRatio p W stock time ω) ∂μ) =
      ∫ y : ℝ, f y * heatGaussian (Dividends.diffusionTimeScale p * time)
        (y - Dividends.logStockMean p stock time) := by
  have hS := mul_pos (Dividends.diffusionTimeScale_pos p) (show 0 < (time : ℝ) from htime)
  have hv := (Real.toNNReal_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) hS)).ne'
  change ∫ ω, (f ∘ logStockRatio p W stock time) ω ∂μ = _
  rw [(hasLaw_logStockRatio p W hW stock time).integral_comp hf.aestronglyMeasurable,
    integral_gaussianReal_eq_integral_smul hv]
  simp_rw [heatGaussian_eq_gaussianPDFReal hS.le, smul_eq_mul, mul_comm]

theorem integral_discountedPutPayoff_eq_europeanPut (p : Dividends.Parameters) (μ : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) {stock : ℝ} (hstock : 0 < stock)
    {time : ℝ≥0} (htime : 0 < time) :
    (∫ ω, discountedPutPayoff p W stock (fun _ ↦ time) ω ∂μ) =
      Dividends.europeanPut p stock time := by
  let f (y : ℝ) := max (p.strike - p.strike * Real.exp y) 0
  have hf : Measurable f := by unfold f; fun_prop
  have htime' : 0 < (time : ℝ) := htime
  simp_rw [discountedPutPayoff, stockProcess_eq_exp_logStockRatio p W hstock]
  change (∫ ω, Real.exp (-p.rate * time) * f (logStockRatio p W stock time ω) ∂μ) = _
  rw [integral_const_mul, integral_logStockRatio_eq_heatIntegral p μ W hW stock htime hf,
    Dividends.europeanPut_eq_heatIntegral p hstock htime']

theorem integral_discountedExerciseSource_eq_exercisePremiumDensity (p : Dividends.Parameters) (μ : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) {stock level : ℝ}
    (hstock : 0 < stock) (hlevel : 0 < level) {time : ℝ≥0} (htime : 0 < time) :
    (∫ ω, if stockProcess p W stock time ω ≤ level then Real.exp (-p.rate * time) *
      (p.rate * p.strike - p.dividend * stockProcess p W stock time ω) else 0 ∂μ) =
      Dividends.exercisePremiumDensity p stock level time := by
  let c := Real.log (level / p.strike)
  let g (y : ℝ) := p.rate * p.strike - p.dividend * p.strike * Real.exp y
  let f := (Iic c).indicator g
  have hf : Measurable f := (show Measurable g from by unfold g; fun_prop).indicator measurableSet_Iic
  have htime' : 0 < (time : ℝ) := htime
  have hcut (ω : Ω) : stockProcess p W stock time ω ≤ level ↔ logStockRatio p W stock time ω ≤ c := by
    rw [stockProcess_eq_exp_logStockRatio p W hstock, mul_comm,
      ← le_div_iff₀ p.strike_pos, ← Real.exp_log (div_pos hlevel p.strike_pos), Real.exp_le_exp]
  have he (ω : Ω) : (if stockProcess p W stock time ω ≤ level then Real.exp (-p.rate * time) *
      (p.rate * p.strike - p.dividend * stockProcess p W stock time ω) else 0) =
      Real.exp (-p.rate * time) * f (logStockRatio p W stock time ω) := by
    dsimp only [f, g]
    by_cases h : logStockRatio p W stock time ω ≤ c
    · rw [ite_eq_left ((hcut ω).mpr h), indicator_of_mem (show logStockRatio p W stock time ω ∈ Iic c from h),
        stockProcess_eq_exp_logStockRatio p W hstock, mul_assoc]
    · rw [ite_eq_right (fun hs ↦ h ((hcut ω).mp hs)),
        indicator_of_notMem (show logStockRatio p W stock time ω ∉ Iic c from h), mul_zero]
  simp_rw [he]
  rw [integral_const_mul, integral_logStockRatio_eq_heatIntegral p μ W hW stock htime hf,
    Dividends.exercisePremiumDensity_eq_heatIntegral p hstock hlevel htime']
  congr 1
  have hi (y : ℝ) : f y * heatGaussian (Dividends.diffusionTimeScale p * time)
        (y - Dividends.logStockMean p stock time) =
      (Iic c).indicator (fun z ↦ g z * heatGaussian (Dividends.diffusionTimeScale p * time)
        (z - Dividends.logStockMean p stock time)) y := by
    dsimp only [f]
    exact (indicator_mul_left (i := y) (Iic c) g (fun z ↦ heatGaussian (Dividends.diffusionTimeScale p * time)
      (z - Dividends.logStockMean p stock time))).symm
  simp_rw [hi, integral_indicator measurableSet_Iic]
  rfl

end AmericanPut.Stochastic
