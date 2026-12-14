import AmericanPut.Analysis.PriceGreenContinuation

/-! # Reflection about the perpetual boundary in the price resolvent -/

namespace AmericanPut

open Complex MeasureTheory Set
open scoped Interval

set_option maxHeartbeats 1000000

private theorem integral_reflect (a : ℝ) (f : ℝ → ℝ) :
    (∫ x : ℝ, f (a - x)) = ∫ x : ℝ, f x := by
  simpa only [sub_eq_add_neg] using
    (integral_neg_eq_self (fun x : ℝ ↦ f (a + x)) volume).trans (integral_add_left_eq_self f a)

private theorem reflect_initial_price_integral (p : Parameters) (k : ℝ → ℝ) :
    (∫ Y : ℝ, k (mu p - Y) * initialHeatDensity p Y) =
      ∫ v in Ioi (0 : ℝ), k v * initialHeatDensity p (mu p - v) := by
  rw [← integral_reflect (mu p) (fun Y ↦ k (mu p - Y) * initialHeatDensity p Y)]
  simp only [sub_sub_cancel]
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : 0 ≤ v
  · rw [indicator_of_mem hv]
  · rw [indicator_of_notMem (show v ∉ Ici (0 : ℝ) from hv),
      initialHeatDensity_eq_zero_on_perpetual_side p (by linarith), mul_zero]

private theorem reflect_strip_price_integral {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (t : ℝ) (k : ℝ → ℝ) :
    (∫ Y : ℝ, k (mu p - Y) * heatStripSource p b t Y) =
      Real.exp (t + rho p * mu p) *
        ∫ v in (0 : ℝ)..extendedBoundaryGap p b t, Real.exp (-(rho p * v)) * k v := by
  let u := extendedBoundaryGap p b t
  have hu : 0 ≤ u := (extendedBoundaryGap_mem_Icc hb t).1
  let f (Y : ℝ) := k (mu p - Y) * Real.exp (t + rho p * Y)
  have he (Y : ℝ) : k (mu p - Y) * heatStripSource p b t Y =
      (Ioc (mu p - u) (mu p)).indicator f Y := by
    change _ * (Ioc (mu p - u) (mu p)).indicator _ Y = _
    by_cases hY : Y ∈ Ioc (mu p - u) (mu p) <;> simp [f, hY]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
    (sub_le_self (mu p) hu)]
  have hchange := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := u) f (mu p)
  rw [sub_zero] at hchange
  rw [← hchange, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp only [f]
  rw [sub_sub_cancel, ← mul_assoc, ← Real.exp_add, show t + rho p * mu p + -(rho p * v) =
    t + rho p * (mu p - v) by ring, mul_comm]

private theorem reflectStripPriceLaplace {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (s : ℝ) (k : ℝ → ℝ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
      (∫ Y : ℝ, k (mu p - Y) * heatStripSource p b t Y)) =
      Real.exp (rho p * mu p) * (∫ t in Ioi (0 : ℝ), Real.exp (-(s - 1) * t) *
        ∫ v in (0 : ℝ)..extendedBoundaryGap p b t, Real.exp (-(rho p * v)) * k v) := by
  simp_rw [reflect_strip_price_integral hb _ k]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private theorem laplace_heatPremiumDifference_dirichlet_reflect_real {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s X : ℝ} (hs : 1 < s) (hX : X < mu p) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * heatPremiumDifference p b t X) =
      (∫ v in Ioi (0 : ℝ), (priceDirichletGreen (mu p - X) v (Real.sqrt s : ℂ)).re *
        initialHeatDensity p (mu p - v)) -
      ((1 - rho p ^ 2) * Real.exp (rho p * mu p)) *
      (∫ t in Ioi (0 : ℝ), Real.exp (-(s - 1) * t) * ∫ v in (0 : ℝ)..extendedBoundaryGap p b t,
        Real.exp (-(rho p * v)) * (priceDirichletGreen (mu p - X) v (Real.sqrt s : ℂ)).re) := by
  let k (v : ℝ) := (priceDirichletGreen (mu p - X) v (Real.sqrt s : ℂ)).re
  rw [laplace_heatPremiumDifference_dirichlet hb hs hX, reflect_initial_price_integral p k,
    reflectStripPriceLaplace hb s k, mul_assoc]

private theorem priceDirichletGreen_ofReal (a b z : ℝ) :
    ((priceDirichletGreen a b (z : ℂ)).re : ℂ) = priceDirichletGreen a b (z : ℂ) := by
  have he : priceDirichletGreen a b (z : ℂ) =
      ((∫ v in |a - b|..a + b, Real.exp (-(z * v))) / 2 : ℝ) := by
    simp only [priceDirichletGreen, ofReal_div, ofReal_ofNat, ← ofReal_neg, ← ofReal_mul,
      ← ofReal_exp, intervalIntegral.integral_ofReal, neg_mul]
  rw [he, ofReal_re]

/-- In the reflected spatial coordinate the heat price transform is the initial
Dirichlet kernel integral minus the time transform of the shrinking strip. -/
theorem laplace_heatPremiumDifference_dirichlet_reflected {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s X : ℝ} (hs : 1 < s) (hX : X < mu p) :
    oneSidedLaplace (fun t ↦ (heatPremiumDifference p b t X : ℂ)) (s : ℂ) =
      (∫ v in Ioi (0 : ℝ), priceDirichletGreen (mu p - X) v (Real.sqrt s : ℂ) *
        (initialHeatDensity p (mu p - v) : ℂ)) -
      (((1 - rho p ^ 2) * Real.exp (rho p * mu p) : ℝ) : ℂ) *
      priceStripLaplace (extendedBoundaryGap p b)
        (fun z v ↦ Complex.exp (-(rho p : ℂ) * (v : ℂ)) * priceDirichletGreen (mu p - X) v z)
        (Real.sqrt s : ℂ) := by
  have h := congrArg Complex.ofReal (laplace_heatPremiumDifference_dirichlet_reflect_real hb hs hX)
  have hsq : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt (by linarith)]
  simp only [ofReal_sub, ofReal_mul, ← integral_complex_ofReal, ofReal_exp, ofReal_neg,
    ← intervalIntegral.integral_ofReal, priceDirichletGreen_ofReal, ofReal_one, neg_mul] at h
  simpa only [oneSidedLaplace, priceStripLaplace, priceStripLaplaceIntegrand, laplaceWeight, hsq,
    ofReal_sub, ofReal_mul, ofReal_exp, ofReal_one, neg_mul] using h

/-- Vanishing of the heat price difference at the perpetual boundary gives
the exponential moment of the initial density in terms of the moving strip. -/
theorem heatPremiumDifference_boundary_resolvent_moment {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 1 < s)
    (hzero : ∀ t > 0, heatPremiumDifference p b t (mu p) = 0) :
    (∫ v in Ioi (0 : ℝ), Complex.exp (-(Real.sqrt s : ℂ) * (v : ℂ)) *
      (initialHeatDensity p (mu p - v) : ℂ)) =
      (((1 - rho p ^ 2) * Real.exp (rho p * mu p) : ℝ) : ℂ) *
        priceStripLaplace (extendedBoundaryGap p b)
          (fun z v ↦ Complex.exp (-((rho p : ℂ) + z) * (v : ℂ))) (Real.sqrt s : ℂ) := by
  let z := Real.sqrt s
  let k (v : ℝ) := Real.exp (-(z * |v|))
  let A := ∫ Y : ℝ, k (mu p - Y) * initialHeatDensity p Y
  let B := ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
    ∫ Y : ℝ, k (mu p - Y) * heatStripSource p b t Y
  have hden : (2 * z : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (zero_lt_one.trans hs)).ne'
  have hzero' : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * heatPremiumDifference p b t (mu p)) = 0 := by
    calc
      _ = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change Real.exp (-s * t) * heatPremiumDifference p b t (mu p) = 0
        rw [hzero t ht, mul_zero]
      _ = 0 := integral_zero _ _
  have he := (laplace_heatPremiumDifference hb hs (mu p)).2
  rw [hzero'] at he
  simp_rw [div_mul_eq_mul_div, integral_div, ← mul_div_assoc, integral_div] at he
  change 0 = A / (2 * z) - (1 - rho p ^ 2) * (B / (2 * z)) at he
  have hAB : A = (1 - rho p ^ 2) * B := (div_left_inj₀ hden).mp (by
    rw [mul_div_assoc]
    exact sub_eq_zero.mp he.symm)
  have hA : A = ∫ v in Ioi (0 : ℝ), Real.exp (-(z * v)) * initialHeatDensity p (mu p - v) := by
    unfold A
    rw [reflect_initial_price_integral p k]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    change k v * _ = _
    dsimp only [k]
    rw [abs_of_nonneg hv.le]
  have hB : B = Real.exp (rho p * mu p) * (∫ t in Ioi (0 : ℝ), Real.exp (-(s - 1) * t) *
      ∫ v in (0 : ℝ)..extendedBoundaryGap p b t, Real.exp (-((rho p + z) * v))) := by
    unfold B
    rw [reflectStripPriceLaplace hb s k]
    apply congrArg (Real.exp (rho p * mu p) * ·)
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    apply congrArg (Real.exp (-(s - 1) * t) * ·)
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (extendedBoundaryGap_mem_Icc hb t).1] at hv
    dsimp only [k]
    rw [abs_of_nonneg hv.1, ← Real.exp_add]
    congr 1
    ring
  rw [hA, hB, ← mul_assoc] at hAB
  have hsq : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt (by linarith)]
  have h := congrArg Complex.ofReal hAB
  simp only [ofReal_sub, ofReal_mul, ofReal_exp, ofReal_one, ofReal_neg, ofReal_add, neg_mul,
    ← integral_complex_ofReal, ← intervalIntegral.integral_ofReal] at h
  simp only [priceStripLaplace, priceStripLaplaceIntegrand, laplaceWeight, hsq,
    ofReal_sub, ofReal_mul, ofReal_exp, ofReal_one, neg_mul]
  exact h

/-- The boundary moment identity in the square-root coordinate on the real
Laplace half-line. -/
theorem priceInitialMoment_eq_priceStripLaplace_real {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 1 < s) :
    priceInitialTransform p (fun z v ↦ Complex.exp (-z * (v : ℂ))) (Real.sqrt s : ℂ) =
      (priceStripScale p : ℂ) * priceStripLaplace (extendedBoundaryGap p b)
        (fun z v ↦ Complex.exp (-((rho p : ℂ) + z) * (v : ℂ))) (Real.sqrt s : ℂ) := by
  exact heatPremiumDifference_boundary_resolvent_moment hb hs
    (fun _ ht ↦ heatPremiumDifference_eq_zero_at_perpetual hb ht)

end AmericanPut
