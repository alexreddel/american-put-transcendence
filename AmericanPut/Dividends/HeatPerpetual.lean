import AmericanPut.Analysis.HeatGaussianTail
import AmericanPut.Dividends.HeatPremium

/-! # Gaussian evolution of the perpetual dividend put -/

namespace AmericanPut.Dividends

open Filter MeasureTheory Set
open scoped Topology

/-- Time-zero perpetual price in dividend-adjusted heat coordinates. -/
noncomputable def heatPerpetualProfile (p : Parameters) (y : ℝ) : ℝ :=
  heatPriceFactor p (stockAtHeatCoordinate p y) * perpetualPut p (stockAtHeatCoordinate p y)

private noncomputable def cashCoeff (p : Parameters) : ℝ := p.strike / initialHeatScale p

private noncomputable def stockCoeff (p : Parameters) : ℝ := perpetualBoundary p / initialHeatScale p

private theorem initialHeatBound_eq_coeff_sub (p : Parameters) :
    initialHeatBound p = cashCoeff p - stockCoeff p := by
  rw [initialHeatBound, cashCoeff, stockCoeff, sub_div]

private theorem stockAtHeatCoordinate_le_perpetual (p : Parameters) {y : ℝ} (hy : y ≤ 0) :
    stockAtHeatCoordinate p y ≤ perpetualBoundary p := by
  simpa only [stockAtHeatCoordinate, mul_one] using mul_le_mul_of_nonneg_left
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (heatLengthScale_pos p).le hy))
    (perpetualBoundary_pos p).le

theorem heatPerpetualProfile_of_nonpos (p : Parameters) {y : ℝ} (hy : y ≤ 0) :
    heatPerpetualProfile p y = cashCoeff p * Real.exp (-heatDrift p * y) -
      stockCoeff p * Real.exp ((heatLengthScale p - heatDrift p) * y) := by
  unfold heatPerpetualProfile
  rw [perpetualPut, ite_eq_left (stockAtHeatCoordinate_le_perpetual p hy),
    heatPriceFactor, heatSpot_stockAtHeatCoordinate]
  change Real.exp (-heatDrift p * y) / initialHeatScale p *
    (p.strike - stockAtHeatCoordinate p y) = _
  rw [show (heatLengthScale p - heatDrift p) * y = -heatDrift p * y + heatLengthScale p * y by ring,
    Real.exp_add]
  unfold cashCoeff stockCoeff stockAtHeatCoordinate
  ring

theorem heatPerpetualProfile_of_nonneg (p : Parameters) {y : ℝ} (hy : 0 ≤ y) :
    heatPerpetualProfile p y = initialHeatBound p * Real.exp (-y) := by
  have he := initialHeatProfile_eq p hy
  unfold initialHeatProfile at he
  rw [mul_sub, sub_div] at he
  unfold heatPerpetualProfile
  rw [heatPriceFactor, heatSpot_stockAtHeatCoordinate]
  change Real.exp (-heatDrift p * y) / initialHeatScale p * perpetualPut p (stockAtHeatCoordinate p y) = _
  rw [div_mul_eq_mul_div]
  linarith only [he]

private theorem perpetual_coeff_fit (p : Parameters) :
    cashCoeff p * (-heatDrift p) - stockCoeff p * (heatLengthScale p - heatDrift p) =
      -initialHeatBound p := by
  have hd : 0 < 1 + perpetualExponent p := by positivity [perpetualExponent_pos p]
  have hN : 0 < initialHeatScale p := div_pos (perpetualExerciseSource_pos p) (heatTimeScale_pos p)
  have hfit : perpetualBoundary p = (p.strike - perpetualBoundary p) * perpetualExponent p := by
    unfold perpetualBoundary
    field_simp [hd.ne']
    ring
  have h : heatLengthScale p * perpetualBoundary p =
      (p.strike - perpetualBoundary p) * (1 - heatDrift p) := by
    nth_rw 1 [hfit]
    rw [mul_left_comm, heatLengthScale_mul_perpetualExponent]
  unfold cashCoeff stockCoeff initialHeatBound
  field_simp [hN.ne']
  linear_combination -h

private theorem heatSourceWeight_eq_coeff (p : Parameters) (y : ℝ) :
    heatSourceWeight p y =
      (cashCoeff p * (1 - (-heatDrift p) ^ 2)) * Real.exp (-heatDrift p * y) -
        (stockCoeff p * (1 - (heatLengthScale p - heatDrift p) ^ 2)) *
          Real.exp ((heatLengthScale p - heatDrift p) * y) := by
  rw [heatSourceWeight_eq_exponentials, neg_sub, neg_sq, ← rate_div_heatTimeScale,
    ← dividend_div_heatTimeScale]
  unfold cashCoeff stockCoeff initialHeatScale cashSourceAmplitude stockSourceAmplitude
  field_simp [(heatTimeScale_pos p).ne', (perpetualExerciseSource_pos p).ne']

private noncomputable def lowerTail (k t x : ℝ) : ℝ :=
  heatGaussianTail (-k) 0 t (-x)

private theorem lowerTail_eq_integral {t : ℝ} (ht : 0 < t) (k x : ℝ) :
    lowerTail k t x = ∫ y in Iic (0 : ℝ), Real.exp (k * y) * heatGaussian t (x - y) := by
  have he := integral_comp_neg_Iic (0 : ℝ) (fun y ↦ Real.exp (-k * y) * heatGaussian t (-x - y))
  simp only [neg_zero] at he
  rw [lowerTail, heatGaussianTail_eq_integral ht, integral_Ici_eq_integral_Ioi, ← he]
  apply integral_congr_ae
  filter_upwards with y
  simp only [neg_mul, mul_neg, neg_neg, sub_neg_eq_add]
  rw [show -x + y = -(x - y) by ring, heatGaussian_neg]

private theorem hasDerivAt_lowerTail {t : ℝ} (ht : 0 < t) (k x : ℝ) :
    HasDerivAt (fun t ↦ lowerTail k t x)
      (k ^ 2 * lowerTail k t x + (-k + x / (2 * t)) * heatGaussian t x) t := by
  simpa only [lowerTail, neg_sq, neg_sub, sub_zero, mul_zero, Real.exp_zero, one_mul,
    neg_div, sub_neg_eq_add, heatGaussian_neg] using hasDerivAt_heatGaussianTail_time ht (-k) 0 (-x)

private noncomputable def perpetualTailFormula (p : Parameters) (t x : ℝ) : ℝ :=
  initialHeatBound p * (Real.exp (-x + t) - lowerTail (-1) t x) +
    cashCoeff p * lowerTail (-heatDrift p) t x -
    stockCoeff p * lowerTail (heatLengthScale p - heatDrift p) t x

private theorem heatFlow_perpetualProfile_eq_tail (p : Parameters) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatFlow t (heatPerpetualProfile p) x = perpetualTailFormula p t x := by
  let F (k y : ℝ) := Real.exp (k * y) * heatGaussian t (x - y)
  have hI (k : ℝ) : Integrable (F k) := by
    simpa only [F, show ∀ y : ℝ, x - y = -(y - x) by intros; ring, heatGaussian_neg] using
      integrable_exp_mul_heatGaussian ht k x
  have htI (k : ℝ) : (∫ y : ℝ, F k y) = Real.exp (k * x + k ^ 2 * t) := by
    simpa only [F, show ∀ y : ℝ, x - y = -(y - x) by intros; ring, heatGaussian_neg] using
      integral_exp_mul_heatGaussian ht k x
  have hlower (k : ℝ) : (∫ y in Iic (0 : ℝ), F k y) = lowerTail k t x :=
    (lowerTail_eq_integral ht k x).symm
  have hupper (k : ℝ) : (∫ y in Ioi (0 : ℝ), F k y) = Real.exp (k * x + k ^ 2 * t) - lowerTail k t x := by
    have h := intervalIntegral.integral_Iic_add_Ioi (b := 0) (hI k).integrableOn (hI k).integrableOn
    rw [hlower, htI] at h
    linarith
  let A := (Ioi (0 : ℝ)).indicator (fun y ↦ initialHeatBound p * F (-1) y)
  let B := (Iic (0 : ℝ)).indicator (fun y ↦ cashCoeff p * F (-heatDrift p) y)
  let C := (Iic (0 : ℝ)).indicator (fun y ↦ stockCoeff p * F (heatLengthScale p - heatDrift p) y)
  have hA : Integrable A := ((hI (-1)).const_mul _).indicator measurableSet_Ioi
  have hB : Integrable B := ((hI (-heatDrift p)).const_mul _).indicator measurableSet_Iic
  have hC : Integrable C := ((hI (heatLengthScale p - heatDrift p)).const_mul _).indicator measurableSet_Iic
  have hp (y : ℝ) : heatGaussian t (x - y) * heatPerpetualProfile p y = A y + B y - C y := by
    rcases le_or_gt y 0 with hy | hy
    · simp only [heatPerpetualProfile_of_nonpos p hy, A, B, C, F,
        indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from not_lt.mpr hy),
        indicator_of_mem (show y ∈ Iic (0 : ℝ) from hy), zero_add]
      ring
    · simp only [heatPerpetualProfile_of_nonneg p hy.le, A, B, C, F,
        indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy),
        indicator_of_notMem (show y ∉ Iic (0 : ℝ) from not_le.mpr hy), add_zero, sub_zero, neg_one_mul]
      ring
  simp_rw [heatFlow, hp]
  have hAB := integral_sub (hA.add hB) hC
  simp only [Pi.add_apply] at hAB
  rw [hAB, integral_add hA hB]
  simp only [A, B, C, integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iic,
    integral_const_mul, hlower, hupper, neg_one_mul, neg_sq, one_pow, one_mul, perpetualTailFormula]

private noncomputable def perpetualSourceTail (p : Parameters) (t x : ℝ) : ℝ :=
  (cashCoeff p * (1 - (-heatDrift p) ^ 2)) * lowerTail (-heatDrift p) t x -
    (stockCoeff p * (1 - (heatLengthScale p - heatDrift p) ^ 2)) *
      lowerTail (heatLengthScale p - heatDrift p) t x

private theorem perpetualSourceTail_eq_heatFlow (p : Parameters) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    perpetualSourceTail p t x = heatFlow t ((Iic (0 : ℝ)).indicator (heatSourceWeight p)) x := by
  rw [perpetualSourceTail, lowerTail_eq_integral ht, lowerTail_eq_integral ht,
    ← integral_const_mul, ← integral_const_mul]
  have hi (k : ℝ) : Integrable (fun y ↦ Real.exp (k * y) * heatGaussian t (x - y)) := by
    simpa only [show ∀ y : ℝ, x - y = -(y - x) by intros; ring, heatGaussian_neg] using
      integrable_exp_mul_heatGaussian ht k x
  rw [← integral_sub (((hi _).const_mul _).integrableOn) (((hi _).const_mul _).integrableOn)]
  unfold heatFlow
  rw [← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Iic (0 : ℝ)
  · simp only [indicator_of_mem hy, heatSourceWeight_eq_coeff]
    ring
  · simp only [indicator_of_notMem hy, mul_zero]

private theorem hasDerivAt_perpetualTailFormula (p : Parameters) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun t ↦ perpetualTailFormula p t x)
      (perpetualTailFormula p t x - perpetualSourceTail p t x) t := by
  have hE : HasDerivAt (fun t : ℝ ↦ Real.exp (-x + t)) (Real.exp (-x + t)) t := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_add (-x)).exp)
  have h₁ := hasDerivAt_lowerTail ht (-1) x
  have hρ := hasDerivAt_lowerTail ht (-heatDrift p) x
  have hℓ := hasDerivAt_lowerTail ht (heatLengthScale p - heatDrift p) x
  have h := (((hE.sub h₁).const_mul (initialHeatBound p)).add (hρ.const_mul (cashCoeff p))).sub
    (hℓ.const_mul (stockCoeff p))
  convert h using 1
  · rfl
  · simp only [perpetualTailFormula, perpetualSourceTail, neg_sq, one_pow, one_mul, neg_neg]
    linear_combination heatGaussian t x * perpetual_coeff_fit p +
      (heatGaussian t x * (x / (2 * t))) * initialHeatBound_eq_coeff_sub p

private theorem lowerTail_limit_of_pos (k : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t ↦ lowerTail k t x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_heatGaussianTail_of_lt (-k) (neg_neg_of_pos hx)

private theorem lowerTail_limit_of_neg (k : ℝ) {x : ℝ} (hx : x < 0) :
    Tendsto (fun t ↦ lowerTail k t x) (𝓝[>] 0) (𝓝 (Real.exp (k * x))) := by
  simpa only [lowerTail, neg_mul_neg] using tendsto_heatGaussianTail_of_gt (-k) (neg_pos.mpr hx)

private theorem lowerTail_limit_at_zero (k : ℝ) :
    Tendsto (fun t ↦ lowerTail k t 0) (𝓝[>] 0) (𝓝 (normalCDF 0)) := by
  simpa [lowerTail] using tendsto_heatGaussianTail_at_cut (-k) 0

private theorem perpetualTailFormula_limit (p : Parameters) (x : ℝ) :
    Tendsto (fun t ↦ perpetualTailFormula p t x) (𝓝[>] 0) (𝓝 (heatPerpetualProfile p x)) := by
  have hExp : Tendsto (fun t : ℝ ↦ Real.exp (-x + t)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-x))) := by
    simpa only [add_zero] using
      (((by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (-x + t))).tendsto 0).mono_left
        nhdsWithin_le_nhds)
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h := (((hExp.sub (lowerTail_limit_of_neg (-1) hx)).const_mul (initialHeatBound p)).add
      ((lowerTail_limit_of_neg (-heatDrift p) hx).const_mul (cashCoeff p))).sub
        ((lowerTail_limit_of_neg (heatLengthScale p - heatDrift p) hx).const_mul (stockCoeff p))
    simpa only [perpetualTailFormula, neg_one_mul, sub_self, mul_zero, zero_add,
      heatPerpetualProfile_of_nonpos p hx.le] using h
  · subst x
    have h := (((hExp.sub (lowerTail_limit_at_zero (-1))).const_mul (initialHeatBound p)).add
      ((lowerTail_limit_at_zero (-heatDrift p)).const_mul (cashCoeff p))).sub
        ((lowerTail_limit_at_zero (heatLengthScale p - heatDrift p)).const_mul (stockCoeff p))
    have he : initialHeatBound p * (Real.exp (-(0 : ℝ)) - normalCDF 0) +
        cashCoeff p * normalCDF 0 - stockCoeff p * normalCDF 0 = heatPerpetualProfile p 0 := by
      rw [heatPerpetualProfile_of_nonneg p le_rfl, neg_zero, Real.exp_zero, mul_one]
      linear_combination -(normalCDF 0) * initialHeatBound_eq_coeff_sub p
    simpa only [perpetualTailFormula, he] using h
  · have h := (((hExp.sub (lowerTail_limit_of_pos (-1) hx)).const_mul (initialHeatBound p)).add
      ((lowerTail_limit_of_pos (-heatDrift p) hx).const_mul (cashCoeff p))).sub
        ((lowerTail_limit_of_pos (heatLengthScale p - heatDrift p) hx).const_mul (stockCoeff p))
    simpa only [perpetualTailFormula, sub_zero, mul_zero, add_zero,
      heatPerpetualProfile_of_nonneg p hx.le] using h

private theorem intervalIntegrable_discounted_lowerTail (k x : ℝ) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun s ↦ Real.exp (-s) * lowerTail k s x) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  have hcdf : Continuous normalCDF := continuous_iff_continuousAt.mpr fun y ↦
    (hasDerivAt_normalCDF y).continuousAt
  have hm : Measurable (fun s ↦ Real.exp (-s) * lowerTail k s x) := by
    unfold lowerTail heatGaussianTail
    fun_prop
  let C := Real.exp (k * x + |k ^ 2 - 1| * t)
  have hC : IntegrableOn (fun _ : ℝ ↦ C) (Ioc 0 t) := integrableOn_const (ne_of_lt measure_Ioc_lt_top)
  apply hC.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := t))] with s hs
  unfold lowerTail heatGaussianTail normalCDF
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _)
      (ProbabilityTheory.cdf_nonneg _ _))), ← mul_assoc, ← Real.exp_add]
  refine (mul_le_of_le_one_right (Real.exp_nonneg _) (ProbabilityTheory.cdf_le_one _ _)).trans ?_
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul (le_abs_self (k ^ 2 - 1)) hs.2 hs.1.le (abs_nonneg (k ^ 2 - 1))
  rw [show -s + (-k * -x + (-k) ^ 2 * s) = k * x + (k ^ 2 - 1) * s by ring]
  exact add_le_add le_rfl h

/-- The perpetual dividend put is the heat evolution of its initial value
and the fixed exercise source on the nonpositive half-line. -/
theorem perpetualPut_eq_heatPotential (p : Parameters) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Real.exp t * heatPerpetualProfile p x = heatFlow t (heatPerpetualProfile p) x +
      ∫ v in Ioo 0 t, heatFlow (t - v) (heatPremiumSource p (fun _ ↦ 0) v) x := by
  let F (s : ℝ) := Real.exp (-s) * perpetualTailFormula p s x
  let g (s : ℝ) := -(Real.exp (-s) * perpetualSourceTail p s x)
  have hF (s : ℝ) (hs : 0 < s) : HasDerivAt F (g s) s := by
    have h := ((hasDerivAt_id s).neg.exp).mul (hasDerivAt_perpetualTailFormula p hs x)
    convert h using 1
    · rfl
    · simp only [id_eq, g, Pi.neg_apply]
      ring
  have hg : IntervalIntegrable g volume 0 t := by
    have h₁ := intervalIntegrable_discounted_lowerTail (-heatDrift p) x ht
    have h₂ := intervalIntegrable_discounted_lowerTail (heatLengthScale p - heatDrift p) x ht
    convert ((h₁.const_mul (cashCoeff p * (1 - (-heatDrift p) ^ 2))).sub
      (h₂.const_mul (stockCoeff p * (1 - (heatLengthScale p - heatDrift p) ^ 2)))).neg using 1
    ext s
    simp only [g, perpetualSourceTail, Pi.neg_apply]
    ring
  have h₀ : Tendsto F (𝓝[>] 0) (𝓝 (heatPerpetualProfile p x)) := by
    have he : Continuous (fun s : ℝ ↦ Real.exp (-s)) := by fun_prop
    simpa only [F, neg_zero, Real.exp_zero, one_mul] using
      (he.continuousAt.continuousWithinAt.tendsto (s := Ioi 0) (x := (0 : ℝ))).mul
        (perpetualTailFormula_limit p x)
  have hT := (hF t ht).continuousAt.continuousWithinAt.tendsto (s := Iio t)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (fun s hs ↦ hF s hs.1) hg h₀ hT
  simp only [F, g, intervalIntegral.integral_neg] at hFTC
  let J (v : ℝ) := heatFlow (t - v) (heatPremiumSource p (fun _ ↦ 0) v) x
  have hreflect : (∫ s in (0 : ℝ)..t, J (t - s)) = ∫ v in Ioo 0 t, J v := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero,
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  rw [heatFlow_perpetualProfile_eq_tail p ht]
  change _ = _ + ∫ v in Ioo 0 t, J v
  rw [← hreflect]
  have hJ :
      (∫ s in (0 : ℝ)..t, J (t - s)) =
        Real.exp t * ∫ s in (0 : ℝ)..t, Real.exp (-s) * perpetualSourceTail p s x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le ht.le
    intro s hs
    dsimp only [J]
    rw [perpetualSourceTail_eq_heatFlow p hs.1, ← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg,
      sub_sub_cancel]
    unfold heatPremiumSource heatFlow
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ Iic (0 : ℝ)
    · simp only [indicator_of_mem hy]
      ring
    · simp only [indicator_of_notMem hy, mul_zero]
  rw [hJ]
  have h := congrArg (Real.exp t * ·) hFTC
  rw [mul_sub, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
  linear_combination h

end AmericanPut.Dividends
