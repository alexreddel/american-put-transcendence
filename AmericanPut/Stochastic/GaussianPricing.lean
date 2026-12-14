import AmericanPut.Analysis.PremiumVelocityDiffusion

/-! # Gaussian pricing integrals in diffusion time -/

namespace AmericanPut.Stochastic

open MeasureTheory Set

/-- Discounted heat evolution of the normalized payoff and the exercise-region source. -/
noncomputable def gaussianPremiumPut (k : ℝ) (boundary : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.exp (-k * t) * (∫ y : ℝ, max (1 - Real.exp y) 0 *
    heatGaussian t (y - (x + (k - 1) * t))) +
  k * (∫ s in (0 : ℝ)..t, Real.exp (-k * s) *
    (∫ y in Iic (boundary (t - s)), heatGaussian s (y - (x + (k - 1) * s))))

theorem integral_heatGaussian_Iic {s : ℝ} (hs : 0 < s) (m c : ℝ) :
    (∫ y in Iic c, heatGaussian s (y - m)) = normalCDF ((c - m) / Real.sqrt (2 * s)) := by
  calc
    (∫ y in Iic c, heatGaussian s (y - m)) =
        ∫ y in Iic c, heatGaussian s (-y - -m) := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [show -y - -m = -(y - m) by ring, heatGaussian_neg]
    _ = ∫ y in Ioi (-c), heatGaussian s (y - -m) :=
      integral_comp_neg_Iic c (fun y ↦ heatGaussian s (y - -m))
    _ = _ := by
      rw [← integral_Ici_eq_integral_Ioi, integral_heatGaussian_Ici hs]
      ring_nf

private theorem integral_putPayoff_heatGaussian {s : ℝ} (hs : 0 < s) (m : ℝ) :
    (∫ y : ℝ, max (1 - Real.exp y) 0 * heatGaussian s (y - m)) =
      normalCDF (-m / Real.sqrt (2 * s)) -
      Real.exp (m + s) * normalCDF (-(m + 2 * s) / Real.sqrt (2 * s)) := by
  have hf (y : ℝ) : max (1 - Real.exp y) 0 * heatGaussian s (y - m) =
      (Iic (0 : ℝ)).indicator
        (fun z ↦ heatGaussian s (z - m) - Real.exp z * heatGaussian s (z - m)) y := by
    by_cases hy : y ≤ 0
    · rw [indicator_of_mem hy, max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hy)),
        sub_mul, one_mul]
    · rw [indicator_of_notMem (show y ∉ Iic (0 : ℝ) from hy),
        max_eq_right (sub_nonpos.mpr (Real.one_le_exp_iff.mpr (le_of_not_ge hy))), zero_mul]
  simp_rw [hf]
  rw [integral_indicator measurableSet_Iic, integral_sub, integral_heatGaussian_Iic hs]
  · have hweighted (y : ℝ) := heatGaussian_exp_mul hs 1 y m
    simp only [one_mul, one_pow] at hweighted
    simp_rw [hweighted, integral_const_mul, integral_heatGaussian_Iic hs]
    ring_nf
  · simpa only [zero_mul, Real.exp_zero, one_mul] using
      (integrable_exp_mul_heatGaussian hs 0 m).restrict (s := Iic (0 : ℝ))
  · simpa only [one_mul] using
      (integrable_exp_mul_heatGaussian hs 1 m).restrict (s := Iic (0 : ℝ))

private theorem physicalDiscount (p : Parameters) (t : ℝ) :
    diffusionDiscountRate p * (diffusionTimeScale p * t) = p.rate * t := by
  rw [diffusionDiscountRate, ← mul_assoc, div_mul_cancel₀ _ (diffusionTimeScale_pos p).ne']

private theorem sqrt_diffusionTime (p : Parameters) (t : ℝ) :
    Real.sqrt (2 * (diffusionTimeScale p * t)) = p.volatility * Real.sqrt t := by
  rw [show 2 * (diffusionTimeScale p * t) = p.volatility ^ 2 * t by
    unfold diffusionTimeScale
    ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq p.volatility_pos.le]

private theorem d₂_diffusionCoordinates (p : Parameters) {S L t : ℝ}
    (hS : 0 < S) (hL : 0 < L) :
    d₂ p S L t = (Real.log (S / p.strike) +
      (diffusionDiscountRate p - 1) * (diffusionTimeScale p * t) -
      Real.log (L / p.strike)) / Real.sqrt (2 * (diffusionTimeScale p * t)) := by
  have hshift : (diffusionDiscountRate p - 1) * (diffusionTimeScale p * t) =
      (p.rate - p.volatility ^ 2 / 2) * t := by
    rw [sub_mul, physicalDiscount, one_mul, diffusionTimeScale, sub_mul]
  rw [d₂, sqrt_diffusionTime p t, Real.log_div hS.ne' hL.ne',
    Real.log_div hS.ne' p.strike_pos.ne', Real.log_div hL.ne' p.strike_pos.ne', hshift]
  congr 1
  ring

private theorem europeanPut_eq_diffusionIntegral (p : Parameters) {S t : ℝ}
    (hS : 0 < S) (ht : 0 < t) :
    let s := diffusionTimeScale p * t
    let k := diffusionDiscountRate p
    let m := Real.log (S / p.strike) + (k - 1) * s
    europeanPut p S t = p.strike * (Real.exp (-k * s) *
      (∫ y : ℝ, max (1 - Real.exp y) 0 * heatGaussian s (y - m))) := by
  let s := diffusionTimeScale p * t
  let k := diffusionDiscountRate p
  let m := Real.log (S / p.strike) + (k - 1) * s
  change europeanPut p S t = p.strike * (Real.exp (-k * s) *
    (∫ y : ℝ, max (1 - Real.exp y) 0 * heatGaussian s (y - m)))
  have hs : 0 < s := mul_pos (diffusionTimeScale_pos p) ht
  have hd₂ : d₂ p S p.strike t = m / Real.sqrt (2 * s) := by
    simpa only [div_self p.strike_pos.ne', Real.log_one, sub_zero, m, k, s] using
      d₂_diffusionCoordinates (t := t) p hS p.strike_pos
  have hd₁ : d₁ p S p.strike t = (m + 2 * s) / Real.sqrt (2 * s) := by
    rw [d₁, hd₂, ← sqrt_diffusionTime p t]
    change m / Real.sqrt (2 * s) + Real.sqrt (2 * s) = _
    rw [add_div m (2 * s), add_left_cancel_iff,
      eq_div_iff (Real.sqrt_pos.mpr (by positivity : 0 < 2 * s)).ne',
      Real.mul_self_sqrt (by positivity : 0 ≤ 2 * s)]
  have hdisc : -k * s = -p.rate * t := by
    rw [neg_mul, show k * s = p.rate * t from physicalDiscount p t, neg_mul]
  have hstock : p.strike * (Real.exp (-k * s) * Real.exp (m + s)) = S := by
    rw [← Real.exp_add, show -k * s + (m + s) = Real.log (S / p.strike) by
      dsimp [m]
      ring, Real.exp_log (div_pos hS p.strike_pos)]
    rw [mul_comm, div_mul_cancel₀ _ p.strike_pos.ne']
  rw [europeanPut, hd₂, hd₁, ← neg_div, ← neg_div, integral_putPayoff_heatGaussian hs,
    mul_sub, mul_sub]
  have hterm : p.strike * (Real.exp (-k * s) * (Real.exp (m + s) *
      normalCDF (-(m + 2 * s) / Real.sqrt (2 * s)))) =
      S * normalCDF (-(m + 2 * s) / Real.sqrt (2 * s)) := by
    rw [← mul_assoc (Real.exp (-k * s)), ← mul_assoc p.strike, hstock]
  rw [hterm, hdisc]
  ring

/-- Conversion of the diffusion-time Gaussian representation to financial units. -/
theorem premiumPut_eq_gaussianPremiumPut {p : Parameters} {b boundary : ℝ → ℝ}
    (hb : ∀ t > 0, b t = p.strike * Real.exp (boundary (diffusionTimeScale p * t)))
    {S t : ℝ} (hS : 0 < S) (ht : 0 < t) :
    premiumPut p b S t = p.strike * gaussianPremiumPut (diffusionDiscountRate p)
      boundary (Real.log (S / p.strike)) (diffusionTimeScale p * t) := by
  let a := diffusionTimeScale p
  let k := diffusionDiscountRate p
  let x := Real.log (S / p.strike)
  let F : ℝ → ℝ := fun s ↦ Real.exp (-k * s) *
    (∫ y in Iic (boundary (a * t - s)), heatGaussian s (y - (x + (k - 1) * s)))
  have hF (u : ℝ) (hu : u ∈ Ioo 0 t) : F (a * u) = Real.exp (-p.rate * u) *
      normalCDF (-d₂ p S (b (t - u)) u) := by
    have hu' : 0 < a * u := mul_pos (diffusionTimeScale_pos p) hu.1
    have hbpos : 0 < b (t - u) := by
      rw [hb _ (sub_pos.mpr hu.2)]
      exact mul_pos p.strike_pos (Real.exp_pos _)
    have hbLog : Real.log (b (t - u) / p.strike) = boundary (a * (t - u)) := by
      rw [hb _ (sub_pos.mpr hu.2), mul_comm p.strike, mul_div_cancel_right₀ _ p.strike_pos.ne',
        Real.log_exp]
    dsimp only [F]
    rw [integral_heatGaussian_Iic hu', neg_mul, show k * (a * u) = p.rate * u from
      physicalDiscount p u, ← neg_mul, d₂_diffusionCoordinates p hS hbpos, hbLog,
      ← neg_div, mul_sub, neg_sub]
  rw [premiumPut, europeanPut_eq_diffusionIntegral p hS ht, gaussianPremiumPut, mul_add]
  change _ + p.rate * p.strike * _ = _ + p.strike * (k * ∫ s in (0 : ℝ)..a * t, F s)
  congr 1
  rw [← intervalIntegral.integral_congr_Ioo_of_le ht.le hF,
    intervalIntegral.integral_comp_mul_left F (diffusionTimeScale_pos p).ne', mul_zero,
    smul_eq_mul]
  change p.rate * p.strike * (a⁻¹ * ∫ s in (0 : ℝ)..a * t, F s) =
    p.strike * ((p.rate / a) * ∫ s in (0 : ℝ)..a * t, F s)
  ring

end AmericanPut.Stochastic
