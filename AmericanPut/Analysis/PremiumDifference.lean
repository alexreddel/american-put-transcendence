import AmericanPut.Analysis.PerpetualGaussian
import AmericanPut.Analysis.PremiumHeatBounds

/-!
# Mild balance for the perpetual-minus-finite premium prices

Subtracting the explicit normalized prices leaves the initial excess value
and the difference between their exercise-side sources.
-/

namespace AmericanPut

open Filter MeasureTheory ProbabilityTheory Set

/-- The perpetual price minus the finite premium price at positive
maturities, extended by the expiry payoff difference at time zero. -/
noncomputable def heatPremiumDifference (p : Parameters) (b : ℝ → ℝ) (t X : ℝ) : ℝ :=
  heatPerpetualPut p t X -
    if 0 < t then heatPremiumPut p b t X else heatPayoff p 0 X

theorem heatPremiumDifference_of_pos {p : Parameters} {b : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (X : ℝ) :
    heatPremiumDifference p b t X = heatPerpetualPut p t X - heatPremiumPut p b t X := by
  simp only [heatPremiumDifference, ite_eq_left ht]

theorem heatPremiumDifference_zero (p : Parameters) (b : ℝ → ℝ) :
    heatPremiumDifference p b 0 = initialHeatDensity p := by
  funext X
  simpa only [heatPremiumDifference, lt_irrefl, ite_false, heatPerpetualPut, Real.exp_zero, one_mul]
    using perpetualHeatProfile_sub_payoff p X

/-- Value matching with the payoff makes the two prices agree on the
perpetual exercise side. -/
theorem heatPremiumDifference_zero_on_perpetual_side {p : Parameters} {b : ℝ → ℝ}
    {t X : ℝ} (ht : 0 < t) (hX : mu p ≤ X)
    (hstop : heatPremiumPut p b t X = heatPayoff p t X) : heatPremiumDifference p b t X = 0 := by
  rw [heatPremiumDifference_of_pos ht, hstop, heatPerpetualPut_sub_payoff,
    initialHeatDensity_eq_zero_on_perpetual_side p hX, mul_zero]

private theorem integrable_gaussian_payoff {p : Parameters} {t : ℝ} (ht : 0 < t) (X : ℝ) :
    Integrable (fun Y ↦ heatGaussian t (X - Y) * heatPayoff p 0 Y) := by
  have hb := integrable_exp_mul_heatGaussian ht (rho p) X
  refine hb.mono' (by
    have h : Continuous (fun Y ↦ heatGaussian t (X - Y) * heatPayoff p 0 Y) := by
      unfold heatPayoff heatGaussian
      fun_prop
    exact h.aestronglyMeasurable) (Eventually.of_forall fun Y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (heatGaussian_nonneg _ _) (heatPayoff_nonneg _ _ _)),
    mul_comm (heatGaussian _ _), ← neg_sub X Y, heatGaussian_neg]
  apply mul_le_mul_of_nonneg_right _ (heatGaussian_nonneg _ _)
  simpa only [zero_add] using heatPayoff_le_exp p 0 Y

private theorem integrable_gaussian_perpetual {p : Parameters} {t : ℝ} (ht : 0 < t) (X : ℝ) :
    Integrable (fun Y ↦ heatGaussian t (X - Y) * perpetualHeatProfile p Y) := by
  let e := (1 + rho p) / 2 * Real.exp (-(1 - rho p) * mu p)
  have h₀ : Integrable (fun Y ↦ heatGaussian t (X - Y) * (e * Real.exp Y)) := by
    convert (integrable_exp_mul_heatGaussian ht 1 X).const_mul e using 1
    funext Y
    rw [← neg_sub X Y, heatGaussian_neg, one_mul]
    ring
  have h₁ := integrable_gaussian_payoff (p := p) ht X
  refine ((h₀.indicator (measurableSet_Iic (a := mu p))).add
    (h₁.indicator (measurableSet_Ioi (a := mu p)))).congr ?_
  apply Eventually.of_forall
  intro Y
  change (Iic (mu p)).indicator (fun Y ↦ heatGaussian t (X - Y) * (e * Real.exp Y)) Y +
    (Ioi (mu p)).indicator (fun Y ↦ heatGaussian t (X - Y) * heatPayoff p 0 Y) Y =
      heatGaussian t (X - Y) * perpetualHeatProfile p Y
  by_cases hY : Y ≤ mu p
  · simp [perpetualHeatProfile, perpetualHeatEnvelope, hY, not_lt_of_ge hY, e]
  · simp [perpetualHeatProfile, perpetualHeatEnvelope, hY, lt_of_not_ge hY, e]

private theorem heatFlow_initialHeatDensity_eq_sub {p : Parameters} {t : ℝ} (ht : 0 < t) (X : ℝ) :
    heatFlow t (initialHeatDensity p) X =
      heatFlow t (perpetualHeatProfile p) X - ∫ Y, heatPayoff p 0 Y * heatGaussian t (X - Y) := by
  simp only [heatFlow, ← perpetualHeatProfile_sub_payoff p, mul_sub]
  rw [integral_sub (integrable_gaussian_perpetual ht X) (integrable_gaussian_payoff ht X)]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun Y ↦ mul_comm _ _

private theorem extendedCut_eq {p : Parameters} {b : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    mu p - extendedBoundaryGap p b t = logBoundary p b t := by
  rw [extendedBoundaryGap_eq ht, boundaryGap, sub_sub_cancel]

private theorem heatFlow_heatStripSource_eq_tail_sub {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (X : ℝ) :
    heatFlow s (heatStripSource p b t) X = Real.exp t *
      (heatGaussianTail (rho p) (logBoundary p b t) s X -
        heatGaussianTail (rho p) (mu p) s X) := by
  let c := logBoundary p b t
  let f := fun Y ↦ Real.exp (rho p * Y) * heatGaussian s (X - Y)
  have hf : Integrable f := by
    simpa only [f, ← neg_sub X, heatGaussian_neg] using
      integrable_exp_mul_heatGaussian hs (rho p) X
  have hc : c ≤ mu p := (logBoundary_mem_Icc hb ht).2
  have hset : Ioi c \ Ioi (mu p) = Ioc c (mu p) := by
    ext Y
    simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_lt]
  have hrewrite (Y : ℝ) : heatGaussian s (X - Y) * heatStripSource p b t Y =
      (Ioc c (mu p)).indicator (fun Y ↦ Real.exp t * f Y) Y := by
    rw [heatStripSource, extendedCut_eq ht]
    by_cases hY : Y ∈ Ioc c (mu p)
    · simp only [c] at hY
      rw [indicator_of_mem hY, indicator_of_mem hY, Real.exp_add]
      dsimp [f]
      ring
    · simp only [c] at hY
      rw [indicator_of_notMem hY, indicator_of_notMem hY, mul_zero]
  simp_rw [heatFlow, hrewrite, integral_indicator measurableSet_Ioc, integral_const_mul]
  rw [← hset, setIntegral_sdiff measurableSet_Ioi hf.integrableOn
    (Ioi_subset_Ioi hc), heatGaussianTail_eq_integral hs, heatGaussianTail_eq_integral hs,
    integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]

private theorem continuousOn_logBoundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : ContinuousOn (logBoundary p b) (Ici 0) := by
  have h : ContinuousOn (fun t ↦ mu p - boundaryGap p b t) (Ici 0) :=
    continuousOn_const.sub (continuousOn_boundaryGap hb)
  simpa only [boundaryGap, sub_sub_cancel] using h

private theorem integrableOn_weightedLagTail {p : Parameters} {c : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (t X : ℝ) :
    IntegrableOn (fun s ↦ Real.exp (t - s) * heatGaussianTail (rho p) (c (t - s)) s X)
      (Ioo 0 t) := by
  let f := fun s ↦ Real.exp (t - s) * heatGaussianTail (rho p) (c (t - s)) s X
  have hcm : ContinuousOn (fun s ↦ c (t - s)) (Ioo 0 t) := by
    have h : Continuous (fun s : ℝ ↦ t - s) := continuous_const.sub continuous_id
    exact hc.comp h.continuousOn (fun s hs ↦ sub_nonneg.mpr hs.2.le)
  have hΦ : Continuous normalCDF := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_normalCDF x).continuousAt
  have hcont : ContinuousOn f (Ioo 0 t) := by
    unfold f heatGaussianTail
    have hnum : ContinuousOn (fun s : ℝ ↦ X + 2 * rho p * s - c (t - s)) (Ioo 0 t) := by
      exact (by fun_prop : ContinuousOn (fun s : ℝ ↦ X + 2 * rho p * s) (Ioo 0 t)).sub hcm
    have hden : Continuous (fun s : ℝ ↦ Real.sqrt (2 * s)) := by fun_prop
    have harg := hnum.div hden.continuousOn
      (fun s hs ↦ (Real.sqrt_pos.mpr (mul_pos two_pos hs.1)).ne')
    exact (by fun_prop : ContinuousOn (fun s : ℝ ↦ Real.exp (t - s)) (Ioo 0 t)).mul
      ((by fun_prop : ContinuousOn (fun s : ℝ ↦ Real.exp (rho p * X + rho p ^ 2 * s)) (Ioo 0 t)).mul
        (hΦ.comp_continuousOn harg))
  have hconst : IntegrableOn (fun _ : ℝ ↦ Real.exp (t + rho p * X)) (Ioo 0 t) :=
    integrableOn_const (ne_of_lt measure_Ioo_lt_top)
  refine hconst.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
  simp only [heatGaussianTail, normalCDF]
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (Real.exp_pos _).le (cdf_nonneg _ _))), ← mul_assoc, ← Real.exp_add]
  apply (mul_le_of_le_one_right (Real.exp_pos _).le (cdf_le_one _ _)).trans
  apply Real.exp_le_exp.mpr
  have hk : 0 ≤ 1 - rho p ^ 2 := by
    nlinarith only [mul_pos (one_add_rho_pos p) (one_sub_rho_pos p)]
  linarith only [mul_nonneg hk hs.1.le]

/-- The exact Gaussian mild representation of the difference of perpetual
and finite premium prices. -/
theorem heatPremiumDifference_satisfiesMildHeatBalance {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) :
    SatisfiesMildHeatBalance p b (heatPremiumDifference p b) := by
  refine ⟨heatPremiumDifference_zero p b, fun t ht X ↦ ?_⟩
  let A := fun s ↦ Real.exp (t - s) * heatGaussianTail (rho p) (logBoundary p b (t - s)) s X
  let B := fun s ↦ Real.exp (t - s) * heatGaussianTail (rho p) (mu p) s X
  have hA : IntegrableOn A (Ioo 0 t) :=
    integrableOn_weightedLagTail (p := p) (continuousOn_logBoundary hb) t X
  have hB : IntegrableOn B (Ioo 0 t) :=
    integrableOn_weightedLagTail (p := p) continuousOn_const t X
  have hfin : (∫ s in (0 : ℝ)..t, Real.exp (t - s) *
        (∫ Y in Ici (logBoundary p b (t - s)), Real.exp (rho p * Y) * heatGaussian s (X - Y))) =
      ∫ s in Ioo (0 : ℝ) t, A s := by
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    change Real.exp (t - s) *
      (∫ Y in Ici (logBoundary p b (t - s)), Real.exp (rho p * Y) * heatGaussian s (X - Y)) = A s
    rw [← heatGaussianTail_eq_integral hs.1]
  have hstrip : (∫ s in Ioo (0 : ℝ) t, heatFlow (t - s) (heatStripSource p b s) X) =
      (∫ s in Ioo (0 : ℝ) t, A s) - ∫ s in Ioo (0 : ℝ) t, B s := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun s : ℝ ↦ A s - B s) (a := (0 : ℝ)) (b := t) t
    simp only [sub_self, sub_zero, intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo] at hcomp
    rw [← integral_sub hA hB, ← hcomp]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    change heatFlow (t - s) (heatStripSource p b s) X = A (t - s) - B (t - s)
    rw [heatFlow_heatStripSource_eq_tail_sub hb (sub_pos.mpr hs.2) hs.1.le]
    simp only [A, B, sub_sub_cancel, mul_sub]
  rw [heatPremiumDifference_of_pos ht, heatPerpetualPut_eq_heatPotential p ht,
    heatPremiumPut_eq_heatPotential hb ht, hfin, hstrip, heatFlow_initialHeatDensity_eq_sub ht,
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  change heatFlow t (perpetualHeatProfile p) X + (1 - rho p ^ 2) * (∫ s in Ioo (0 : ℝ) t, B s) -
    ((∫ Y, heatPayoff p 0 Y * heatGaussian t (X - Y)) +
      (1 - rho p ^ 2) * (∫ s in Ioo (0 : ℝ) t, A s)) = _
  ring

end AmericanPut
