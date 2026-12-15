import AmericanPut.Analysis.PremiumStieltjesVelocity
import AmericanPut.Dividends.HeatGap

/-! # Stieltjes velocity of the dividend exercise potential -/

namespace AmericanPut.Dividends

open Analysis Filter MeasureTheory Set
open scoped Topology

/-- Positive Stieltjes measure of the decreasing log exercise level. -/
noncomputable def dividendCutoffMeasure {u : ℝ → ℝ} (hmono : Antitone u) (hc : Continuous u) :
    Measure ℝ := (continuousStieltjes (-u) hmono.neg hc.neg).measure

/-- The two exponentially weighted left-tail potentials of the exercise source. -/
noncomputable def dividendTailPotential (p : Parameters) (u : ℝ → ℝ) (t x : ℝ) : ℝ :=
  cashSourceAmplitude p * heatTailPotential (heatDrift p) (-u) t (-x) -
    stockSourceAmplitude p * heatTailPotential (heatDrift p - heatLengthScale p) (-u) t (-x)

/-- The weighted tail potential is the source term in the mild equation of
the finite-maturity dividend premium. -/
theorem dividendTailPotential_eq_heatFlow (p : Parameters) {u : ℝ → ℝ} (hc : Measurable u)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    dividendTailPotential p u t x =
      ∫ r in Ioo 0 t, heatFlow (t - r) (heatPremiumSource p u r) x := by
  let z₁ := heatDrift p
  let z₂ := heatDrift p - heatLengthScale p
  let F (z r : ℝ) := Real.exp r * heatTailExtension z (-u r) (t - r) (-x)
  have hi (z : ℝ) : IntegrableOn (F z) (Ioo 0 t) :=
    integrableOn_heatTailPotential_integrand z (-x)
      (show Measurable (fun r ↦ -u r) by fun_prop) t
  unfold dividendTailPotential heatTailPotential
  simp only [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo, Pi.neg_apply]
  change cashSourceAmplitude p * (∫ r in Ioo (0 : ℝ) t, F z₁ r) -
      stockSourceAmplitude p * (∫ r in Ioo (0 : ℝ) t, F z₂ r) = _
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((hi z₁).const_mul _)
    ((hi z₂).const_mul _)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hlag := sub_pos.mpr hr.2
  unfold heatFlow heatPremiumSource
  have hset :
      (∫ y, heatGaussian (t - r) (x - y) *
        (Iic (u r)).indicator (fun y ↦ Real.exp r * heatSourceWeight p y) y) =
      ∫ y in Iic (u r), heatGaussian (t - r) (x - y) * (Real.exp r * heatSourceWeight p y) := by
    rw [← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ Iic (u r)
    · simp only [indicator_of_mem hy]
    · simp only [indicator_of_notMem hy, mul_zero]
  dsimp only [F]
  rw [hset]
  simp only [heatTailExtension_of_pos _ _ _ hlag]
  have he (z : ℝ) : heatGaussianTail z (-u r) (t - r) (-x) =
      ∫ y in Iic (u r), Real.exp (-z * y) * heatGaussian (t - r) (x - y) := by
    simpa only [neg_neg] using (integral_exp_mul_heatKernel_Iic hlag (-z) (u r) x).symm
  have hInt (z A : ℝ) : IntegrableOn
      (fun y ↦ (A * Real.exp r) * (Real.exp (-z * y) * heatGaussian (t - r) (x - y))) (Iic (u r)) := by
    have h := integrable_exp_mul_heatGaussian hlag (-z) x
    simpa only [show ∀ y, y - x = -(x - y) by intro y; ring, heatGaussian_neg] using
      (h.const_mul (A * Real.exp r)).integrableOn (s := Iic (u r))
  rw [he, he, ← mul_assoc, ← mul_assoc, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hInt z₁ _) (hInt z₂ _)]
  apply setIntegral_congr_fun measurableSet_Iic
  intro y _
  dsimp only [z₁, z₂]
  rw [heatSourceWeight_eq_exponentials]
  ring

private noncomputable def fullTailPotential (z t x : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, Real.exp (z * x + z ^ 2 * t + (1 - z ^ 2) * r)

private theorem hasDerivAt_fullTailPotential (z t x : ℝ) :
    HasDerivAt (fun t ↦ fullTailPotential z t x)
      (fullTailPotential z t x + Real.exp (z * x + z ^ 2 * t)) t := by
  let κ := 1 - z ^ 2
  let F (s : ℝ) := Real.exp (z * x + z ^ 2 * s)
  let G (r : ℝ) := Real.exp (κ * r)
  have hFG (s : ℝ) : fullTailPotential z s x = F s * ∫ r in (0 : ℝ)..s, G r := by
    rw [fullTailPotential, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    exact Real.exp_add _ _
  have hF : HasDerivAt F (z ^ 2 * F t) t := by
    have h := ((((hasDerivAt_id t).const_mul (z ^ 2)).const_add (z * x)).exp)
    simpa only [F, mul_one, id_eq, mul_comm (Real.exp _) (z ^ 2)] using h
  have hGc : Continuous G := by unfold G; fun_prop
  have hG := intervalIntegral.integral_hasDerivAt_right
    (a := 0) (hGc.intervalIntegrable 0 t) (hGc.stronglyMeasurableAtFilter volume (𝓝 t)) hGc.continuousAt
  have he : (κ * ∫ r in (0 : ℝ)..t, G r) = G t - 1 := by
    rw [← intervalIntegral.integral_const_mul]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G)
      (a := 0) (b := t) (fun s _ ↦ by
        simpa only [G, id_eq, mul_one, mul_comm (Real.exp _) κ] using
          (((hasDerivAt_id s).const_mul κ).exp)) ((hGc.const_mul κ).intervalIntegrable 0 t)
    simpa only [G, mul_zero, Real.exp_zero] using h
  simp_rw [hFG]
  apply (hF.mul hG).congr_deriv
  unfold κ at he
  linear_combination -(F t) * he

set_option maxHeartbeats 800000 in
/-- Away from the moving boundary the derivative is the potential plus the
expiry tail, minus the Stieltjes heat velocity. -/
theorem hasDerivAt_dividendTailPotential_of_ne (p : Parameters) {u : ℝ → ℝ}
    (hmono : Antitone u) (hc : Continuous u) {t x : ℝ} (ht : 0 < t) (hx : x ≠ u t) :
    HasDerivAt (fun t ↦ dividendTailPotential p u t x)
      (dividendTailPotential p u t x +
        (cashSourceAmplitude p * heatGaussianTail (heatDrift p) (-(u 0)) t (-x) -
          stockSourceAmplitude p * heatGaussianTail (heatDrift p - heatLengthScale p) (-(u 0)) t (-x)) -
        ∫ r in Ioc 0 t, Real.exp r * heatSourceWeight p (u r) * heatGaussian (t - r) (x - u r)
          ∂dividendCutoffMeasure hmono hc) t := by
  let μ := dividendCutoffMeasure hmono hc
  let K (z r : ℝ) := Real.exp (r + z * -u r) * heatGaussian (t - r) (x - u r)
  have hvelRight (z : ℝ) (hsep : -x < -u t) : HasDerivAt (fun t ↦ heatTailPotential z (-u) t (-x))
      (heatTailPotential z (-u) t (-x) + heatGaussianTail z (-(u 0)) t (-x) -
        ∫ r in Ioc (0 : ℝ) t, K z r ∂μ) t := by
    have h := hasDerivAt_heatTailPotential_time z hc.neg ht hsep
    have he := heatTailPotential_time_eq_stieltjesVelocity (c := -u) hmono.neg hc.neg 1 z ht
      (by simpa only [one_mul, Pi.neg_apply] using hsep)
    simp only [Pi.neg_apply] at h
    simp only [one_mul, heatTailStieltjesVelocity_eq_integral, Pi.neg_apply] at he
    rw [he] at h
    have hK : (∫ r in Ioc (0 : ℝ) t, Real.exp (r + z * -u r) *
        heatGaussian (t - r) (-x - -u r) ∂μ) = ∫ r in Ioc (0 : ℝ) t, K z r ∂μ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      dsimp only [K]
      rw [show -x - -u r = -(x - u r) by ring, heatGaussian_neg]
    change HasDerivAt (fun t ↦ heatTailPotential z (-u) t (-x))
      (heatTailPotential z (-u) t (-x) + heatGaussianTail z (-(u 0)) t (-x) -
        ∫ r in Ioc (0 : ℝ) t, Real.exp (r + z * -u r) * heatGaussian (t - r) (-x - -u r) ∂μ) t at h
    rwa [hK] at h
  have hvelLeft (z : ℝ) (hx' : x < u t) : HasDerivAt (fun t ↦ heatTailPotential z (-u) t (-x))
      (heatTailPotential z (-u) t (-x) + heatGaussianTail z (-(u 0)) t (-x) -
        ∫ r in Ioc (0 : ℝ) t, K z r ∂μ) t := by
    have hp := hasDerivAt_heatTailPotential_time (-z) hc ht hx'
    have he := heatTailPotential_time_eq_stieltjesVelocity (c := -u) hmono.neg hc.neg (-1) (-z)
      ht (by simpa only [neg_one_mul, Pi.neg_apply, neg_neg] using hx')
    simp only [heatTailStieltjesVelocity_eq_integral, Pi.neg_apply, neg_neg,
      sub_neg_eq_add, neg_mul, mul_neg, one_mul] at he
    rw [he] at hp
    have hFull := hasDerivAt_fullTailPotential (-z) t x
    have hnear : (fun s ↦ fullTailPotential (-z) s x - heatTailPotential (-z) u s x) =ᶠ[𝓝 t]
        fun s ↦ heatTailPotential z (-u) s (-x) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have h := heatTailPotential_add_reflected (-z) hc (show 0 ≤ s from (mem_Ioi.mp hs).le) x
      simp only [neg_neg] at h
      change _ = fullTailPotential (-z) s x at h
      linarith only [h]
    have h0 := heatGaussianTail_add_reflected ht (-z) (u 0) x
    simp only [neg_neg] at h0
    have hd := ((hFull.sub hp).congr_of_eventuallyEq hnear.symm)
    refine hd.congr_deriv ?_
    have hh := hnear.eq_of_nhds
    have hk : (∫ r in Ioc (0 : ℝ) t, Real.exp (r + -(z * u r)) *
        heatGaussian (t - r) (x - u r) ∂μ) = ∫ r in Ioc (0 : ℝ) t, K z r ∂μ := by
      simp only [K, mul_neg]
    change (fullTailPotential (-z) t x + Real.exp (-z * x + (-z) ^ 2 * t)) -
      (heatTailPotential (-z) u t x + heatGaussianTail (-z) (u 0) t x +
        ∫ r in Ioc (0 : ℝ) t, Real.exp (r + -(z * u r)) *
          heatGaussian (t - r) (x - u r) ∂μ) = _
    rw [hk]
    linear_combination hh - h0
  have hvel (z : ℝ) : HasDerivAt (fun t ↦ heatTailPotential z (-u) t (-x))
      (heatTailPotential z (-u) t (-x) + heatGaussianTail z (-(u 0)) t (-x) -
        ∫ r in Ioc (0 : ℝ) t, K z r ∂μ) t :=
    (lt_or_gt_of_ne hx).elim (hvelLeft z) (fun h ↦ hvelRight z (neg_lt_neg h))
  have hi (z : ℝ) : IntegrableOn (K z) (Ioc 0 t) μ := by
    rcases lt_or_gt_of_ne hx with hx' | hx'
    · have h := integrableOn_heatTailStieltjesKernel (c := -u) hmono.neg hc.neg (-1) (-z)
        (by simpa only [neg_one_mul, Pi.neg_apply, neg_neg] using hx')
      simpa only [μ, dividendCutoffMeasure, K, Pi.neg_apply, neg_neg, neg_mul, mul_neg, one_mul] using h
    · have hsep' : -x < -u t := neg_lt_neg hx'
      have h := integrableOn_heatTailStieltjesKernel (c := -u) hmono.neg hc.neg 1 z
        (by simpa only [one_mul, Pi.neg_apply] using hsep')
      simpa only [μ, dividendCutoffMeasure, K, Pi.neg_apply, one_mul,
        show ∀ r, -x - -u r = -(x - u r) by intro r; ring, heatGaussian_neg] using h
  let A := cashSourceAmplitude p
  let D := stockSourceAmplitude p
  let z₁ := heatDrift p
  let z₂ := heatDrift p - heatLengthScale p
  have hm :
      (∫ r in Ioc 0 t, Real.exp r * heatSourceWeight p (u r) * heatGaussian (t - r) (x - u r) ∂μ) =
        A * (∫ r in Ioc 0 t, K z₁ r ∂μ) - D * (∫ r in Ioc 0 t, K z₂ r ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((hi z₁).const_mul A)
      ((hi z₂).const_mul D)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    dsimp only [A, D, z₁, z₂, K]
    rw [heatSourceWeight_eq_exponentials, Real.exp_add, Real.exp_add, mul_neg, mul_neg]
    ring
  have h := ((hvel z₁).const_mul A).sub ((hvel z₂).const_mul D)
  unfold dividendTailPotential
  refine h.congr_deriv ?_
  rw [hm]
  ring

theorem hasDerivAt_dividendTailPotential (p : Parameters) {u : ℝ → ℝ}
    (hmono : Antitone u) (hc : Continuous u) {t x : ℝ} (ht : 0 < t) (hx : u t < x) :
    HasDerivAt (fun t ↦ dividendTailPotential p u t x)
      (dividendTailPotential p u t x +
        (cashSourceAmplitude p * heatGaussianTail (heatDrift p) (-(u 0)) t (-x) -
          stockSourceAmplitude p * heatGaussianTail (heatDrift p - heatLengthScale p) (-(u 0)) t (-x)) -
        ∫ r in Ioc 0 t, Real.exp r * heatSourceWeight p (u r) * heatGaussian (t - r) (x - u r)
          ∂dividendCutoffMeasure hmono hc) t :=
  hasDerivAt_dividendTailPotential_of_ne p hmono hc ht hx.ne'

end AmericanPut.Dividends
