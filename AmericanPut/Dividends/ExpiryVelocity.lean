import AmericanPut.Dividends.HeatGap

/-! # The time derivative of the dividend expiry payoff evolution -/

namespace AmericanPut.Dividends

open Analysis Filter MeasureTheory Set
open scoped Topology

/-- Spatial derivative jump of the normalized expiry payoff at the strike. -/
noncomputable def expiryPayoffJump (p : Parameters) : ℝ :=
  heatLengthScale p * (p.strike / initialHeatScale p) *
    Real.exp (-heatDrift p * heatSpot p p.strike)

/-- Evolution of the exercise source cut off at a fixed spatial level. -/
noncomputable def expirySourceEvolution (p : Parameters) (c t x : ℝ) : ℝ :=
  cashSourceAmplitude p * heatGaussianTail (heatDrift p) (-c) t (-x) -
    stockSourceAmplitude p * heatGaussianTail (heatDrift p - heatLengthScale p) (-c) t (-x)

private theorem integrable_exponential_heatKernel {t : ℝ} (ht : 0 < t) (k x : ℝ) :
    Integrable (fun y ↦ Real.exp (k * y) * heatGaussian t (x - y)) := by
  simpa only [show ∀ y : ℝ, x - y = -(y - x) by intros; ring, heatGaussian_neg] using
    integrable_exp_mul_heatGaussian ht k x

private theorem integrable_heatSourceKernel (p : Parameters) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y ↦ heatSourceWeight p y * heatGaussian t (x - y)) := by
  convert ((integrable_exponential_heatKernel ht (-heatDrift p) x).const_mul
    (cashSourceAmplitude p)).sub ((integrable_exponential_heatKernel ht
      (-(heatDrift p - heatLengthScale p)) x).const_mul (stockSourceAmplitude p)) using 1
  funext y
  rw [heatSourceWeight_eq_exponentials]
  simp only [Pi.sub_apply]
  ring

/-- The difference of two expiry sources is the Gaussian evolution of the
source on the bounded strip between their cutoffs. -/
theorem expirySourceEvolution_sub_eq_integral (p : Parameters) {t a b : ℝ}
    (ht : 0 < t) (hab : a ≤ b) (x : ℝ) :
    expirySourceEvolution p b t x - expirySourceEvolution p a t x =
      ∫ y in Ioc a b, heatSourceWeight p y * heatGaussian t (x - y) := by
  have hr (c : ℝ) : expirySourceEvolution p c t x =
      ∫ y in Iic c, heatSourceWeight p y * heatGaussian t (x - y) := by
    simp_rw [heatSourceWeight_eq_exponentials, sub_mul, mul_assoc]
    rw [integral_sub ((integrable_exponential_heatKernel ht _ x).const_mul _).integrableOn
      ((integrable_exponential_heatKernel ht _ x).const_mul _).integrableOn,
      integral_const_mul, integral_const_mul, integral_exp_mul_heatKernel_Iic ht,
      integral_exp_mul_heatKernel_Iic ht, neg_neg, neg_neg]
    rfl
  rw [hr, hr]
  have hi := integrable_heatSourceKernel p ht x
  have hdisjoint : Disjoint (Iic a) (Ioc a b) := disjoint_left.mpr
    (fun _ ha hb ↦ not_lt_of_ge ha hb.1)
  have hunion : Iic a ∪ Ioc a b = Iic b := by
    ext y
    change (y ≤ a ∨ a < y ∧ y ≤ b) ↔ y ≤ b
    exact ⟨fun h ↦ h.elim (fun hy ↦ hy.trans hab) And.right,
      fun hy ↦ (le_or_gt y a).elim Or.inl (fun h ↦ Or.inr ⟨h, hy⟩)⟩
  rw [← hunion, setIntegral_union hdisjoint measurableSet_Ioc hi.integrableOn hi.integrableOn,
    add_sub_cancel_left]

theorem heatFlow_expiryPayoff_eq (p : Parameters) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatFlow t (heatExpiryPayoff p) x =
      (p.strike / initialHeatScale p) *
        heatGaussianTail (heatDrift p) (-heatSpot p p.strike) t (-x) -
      (perpetualBoundary p / initialHeatScale p) *
        heatGaussianTail (heatDrift p - heatLengthScale p) (-heatSpot p p.strike) t (-x) := by
  let c := heatSpot p p.strike
  let ρ := heatDrift p
  let ℓ := heatLengthScale p
  let A := p.strike / initialHeatScale p
  let D := perpetualBoundary p / initialHeatScale p
  have hmono : StrictMono (stockAtHeatCoordinate p) := by
    intro a b hab
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab (heatLengthScale_pos p)))
      (perpetualBoundary_pos p)
  have hc : stockAtHeatCoordinate p c = p.strike := stockAtHeatCoordinate_heatSpot p p.strike_pos
  have hpay : heatExpiryPayoff p =
      (Iic c).indicator (fun y ↦ A * Real.exp (-ρ * y) - D * Real.exp ((ℓ - ρ) * y)) := by
    funext y
    by_cases hy : y ≤ c
    · rw [indicator_of_mem (show y ∈ Iic c from hy), heatExpiryPayoff,
        max_eq_left (sub_nonneg.mpr ((hmono.monotone hy).trans_eq hc)), stockAtHeatCoordinate]
      dsimp only [A, D, ρ, ℓ]
      rw [show (heatLengthScale p - heatDrift p) * y =
        -heatDrift p * y + heatLengthScale p * y by ring, Real.exp_add]
      ring
    · have hs := (hmono (lt_of_not_ge hy)).trans_eq' hc
      rw [indicator_of_notMem (show y ∉ Iic c from hy), heatExpiryPayoff,
        max_eq_right (sub_nonpos.mpr hs.le), mul_zero, zero_div]
  have he : (fun y ↦ heatGaussian t (x - y) * heatExpiryPayoff p y) =
      (Iic c).indicator (fun y ↦ A * (Real.exp (-ρ * y) * heatGaussian t (x - y)) -
        D * (Real.exp ((ℓ - ρ) * y) * heatGaussian t (x - y))) := by
    rw [hpay]
    funext y
    by_cases hy : y ∈ Iic c
    · simp only [indicator_of_mem hy]
      ring
    · simp only [indicator_of_notMem hy, mul_zero]
  unfold heatFlow
  rw [he, integral_indicator measurableSet_Iic,
    integral_sub ((integrable_exponential_heatKernel ht (-ρ) x).const_mul A).integrableOn
      ((integrable_exponential_heatKernel ht (ℓ - ρ) x).const_mul D).integrableOn,
    integral_const_mul, integral_const_mul, integral_exp_mul_heatKernel_Iic ht,
    integral_exp_mul_heatKernel_Iic ht, neg_neg, neg_sub]

set_option maxHeartbeats 800000 in
/-- Subtracting the expiry payoff evolution itself from its time derivative
leaves the strike kink and minus the source at the strike cutoff. -/
theorem hasDerivAt_heatFlow_expiryPayoff (p : Parameters) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ heatFlow s (heatExpiryPayoff p) x)
      (heatFlow t (heatExpiryPayoff p) x - expirySourceEvolution p (heatSpot p p.strike) t x +
        expiryPayoffJump p * heatGaussian t (x - heatSpot p p.strike)) t := by
  let c := heatSpot p p.strike
  let ρ := heatDrift p
  let ℓ := heatLengthScale p
  let A := p.strike / initialHeatScale p
  let D := perpetualBoundary p / initialHeatScale p
  have hscale := (heatTimeScale_pos p).ne'
  have hsource := (perpetualExerciseSource_pos p).ne'
  have hA : A * (1 - ρ ^ 2) = cashSourceAmplitude p := by
    rw [show 1 - ρ ^ 2 = p.rate / heatTimeScale p from (rate_div_heatTimeScale p).symm]
    unfold A initialHeatScale cashSourceAmplitude
    field_simp
  have hD : D * (1 - (ρ - ℓ) ^ 2) = stockSourceAmplitude p := by
    rw [show 1 - (ρ - ℓ) ^ 2 = p.dividend / heatTimeScale p by
      rw [show (ρ - ℓ) ^ 2 = (ℓ - ρ) ^ 2 by ring]
      exact (dividend_div_heatTimeScale p).symm]
    unfold D initialHeatScale stockSourceAmplitude
    field_simp
  have hK : perpetualBoundary p * Real.exp (ℓ * c) = p.strike :=
    stockAtHeatCoordinate_heatSpot p p.strike_pos
  have hExp : D * Real.exp ((ρ - ℓ) * -c) = A * Real.exp (ρ * -c) := by
    rw [show (ρ - ℓ) * -c = ρ * -c + ℓ * c by ring, Real.exp_add]
    calc
      _ = (perpetualBoundary p * Real.exp (ℓ * c)) / initialHeatScale p *
          Real.exp (ρ * -c) := by unfold D; ring
      _ = _ := by rw [hK]
  have hDeriv := ((hasDerivAt_heatGaussianTail_time ht ρ (-c) (-x)).const_mul A).sub
    ((hasDerivAt_heatGaussianTail_time ht (ρ - ℓ) (-c) (-x)).const_mul D)
  have hnear :
      (fun s ↦ A * heatGaussianTail ρ (-c) s (-x) - D * heatGaussianTail (ρ - ℓ) (-c) s (-x)) =ᶠ[𝓝 t]
        fun s ↦ heatFlow s (heatExpiryPayoff p) x := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (heatFlow_expiryPayoff_eq p hs x).symm
  refine (hDeriv.congr_of_eventuallyEq hnear.symm).congr_deriv ?_
  rw [heatFlow_expiryPayoff_eq p ht, expirySourceEvolution, expiryPayoffJump]
  rw [show -heatDrift p * heatSpot p p.strike = ρ * -c by dsimp only [ρ, c]; ring]
  change A * (ρ ^ 2 * heatGaussianTail ρ (-c) t (-x) +
      (ρ - (-x - -c) / (2 * t)) * (Real.exp (ρ * -c) * heatGaussian t (-x - -c))) -
    D * ((ρ - ℓ) ^ 2 * heatGaussianTail (ρ - ℓ) (-c) t (-x) +
      (ρ - ℓ - (-x - -c) / (2 * t)) *
        (Real.exp ((ρ - ℓ) * -c) * heatGaussian t (-x - -c))) =
    A * heatGaussianTail ρ (-c) t (-x) - D * heatGaussianTail (ρ - ℓ) (-c) t (-x) -
      (cashSourceAmplitude p * heatGaussianTail ρ (-c) t (-x) -
        stockSourceAmplitude p * heatGaussianTail (ρ - ℓ) (-c) t (-x)) +
      ℓ * A * Real.exp (ρ * -c) * heatGaussian t (x - c)
  rw [← hA, ← hD, show -x - -c = -(x - c) by ring, heatGaussian_neg]
  linear_combination (-(ρ - ℓ - -(x - c) / (2 * t)) * heatGaussian t (x - c)) * hExp

end AmericanPut.Dividends
