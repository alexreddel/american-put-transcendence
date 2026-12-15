import AmericanPut.Analysis.BoundaryMass
import AmericanPut.Dividends.HeatSource
import AmericanPut.Dividends.SlitContinuation

/-! # The real-ray transform from the weighted heat balance -/

namespace AmericanPut.Dividends

open Complex Filter MeasureTheory Set
open scoped Topology

theorem heatSourceWeight_continuous (p : Parameters) : Continuous (heatSourceWeight p) := by
  unfold heatSourceWeight
  fun_prop

/-- The time integrand of the exercise source tested against the adjoint
heat exponential with real spatial parameter (z). -/
noncomputable def dividendWeightedHeatStrip (p : Parameters) (u : ℝ → ℝ) (z t : ℝ) : ℝ :=
  Real.exp ((1 - z ^ 2) * t) * ∫ y in (0 : ℝ)..u t, Real.exp (-z * y) * heatSourceWeight p y

private theorem dividendWeightedHeatStrip_eq (p : Parameters) (u : ℝ → ℝ) (z t : ℝ) :
    dividendWeightedHeatStrip p u z t = Real.exp ((1 - z ^ 2) * t) *
      (cashSourceAmplitude p * gapMass (heatDrift p + z) (u t) -
        stockSourceAmplitude p * gapMass (heatDrift p - heatLengthScale p + z) (u t)) := by
  have he (a y : ℝ) : Real.exp (-z * y) * Real.exp (-a * y) = Real.exp (-(a + z) * y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hi (a : ℝ) : IntervalIntegrable (fun y : ℝ ↦ Real.exp (-(a + z) * y)) volume 0 (u t) :=
    (by fun_prop : Continuous (fun y : ℝ ↦ Real.exp (-(a + z) * y))).intervalIntegrable _ _
  unfold dividendWeightedHeatStrip gapMass
  congr 1
  rw [show (fun y : ℝ ↦ Real.exp (-z * y) * heatSourceWeight p y) =
      (fun y : ℝ ↦ cashSourceAmplitude p * Real.exp (-(heatDrift p + z) * y) -
        stockSourceAmplitude p * Real.exp (-(heatDrift p - heatLengthScale p + z) * y)) by
      funext y
      rw [heatSourceWeight_eq_exponentials, mul_sub, mul_left_comm _ (cashSourceAmplitude p),
        mul_left_comm _ (stockSourceAmplitude p), he, he]]
  rw [intervalIntegral.integral_sub ((hi _).const_mul _) ((hi _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private theorem continuous_gapMass_parameter (a : ℝ) : Continuous (gapMass a) :=
  intervalIntegral.continuous_primitive
    (fun l r ↦ (by fun_prop : Continuous (fun y : ℝ ↦ Real.exp (-a * y))).intervalIntegrable l r) 0

private theorem integrableOn_exp_test_of_continuous {u f : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (hf : Continuous f) {z U : ℝ} (hz : 1 < z)
    (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U) :
    IntegrableOn (fun t ↦ Real.exp ((1 - z ^ 2) * t) * f (u t)) (Ioi 0) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) U) hf.continuousOn
  have hE : Continuous (fun t : ℝ ↦ Real.exp ((1 - z ^ 2) * t)) := by fun_prop
  have hEint := integrableOn_exp_mul_Ioi (show 1 - z ^ 2 < 0 by nlinarith) 0
  refine (hEint.mul_const C).mono' ?_ ?_
  · exact (hE.continuousOn.mul (hf.comp_continuousOn hu)).mono Ioi_subset_Ici_self
      |>.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hC _ (huU t ht)) (Real.exp_pos _).le

theorem integrableOn_dividendWeightedHeatStrip (p : Parameters) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) {z U : ℝ} (hz : 1 < z)
    (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U) :
    IntegrableOn (dividendWeightedHeatStrip p u z) (Ioi 0) := by
  change IntegrableOn (fun t ↦ dividendWeightedHeatStrip p u z t) (Ioi 0)
  simp_rw [dividendWeightedHeatStrip_eq]
  exact integrableOn_exp_test_of_continuous hu
    (((continuous_gapMass_parameter _).const_mul _).sub ((continuous_gapMass_parameter _).const_mul _)) hz huU

theorem continuousOn_dividendWeightedHeatStrip (p : Parameters) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (z : ℝ) :
    ContinuousOn (dividendWeightedHeatStrip p u z) (Ici 0) := by
  have hw : Continuous (fun t : ℝ ↦ Real.exp ((1 - z ^ 2) * t)) := by fun_prop
  have hG (a : ℝ) : ContinuousOn (fun t ↦ gapMass a (u t)) (Ici 0) :=
    (continuous_gapMass_parameter a).comp_continuousOn hu
  change ContinuousOn (fun t ↦ dividendWeightedHeatStrip p u z t) (Ici 0)
  simp_rw [dividendWeightedHeatStrip_eq]
  exact hw.continuousOn.mul (((hG _).const_mul _).sub ((hG _).const_mul _))

private theorem continuedGapRemainder_one_real_all (u : ℝ → ℝ) (a z : ℝ) :
    continuedGapRemainder u 1 (a : ℂ) z =
      ((∫ t in Ioi (0 : ℝ), Real.exp ((1 - z ^ 2) * t) * (u t - gapMass (a + z) (u t))) : ℂ) := by
  by_cases h : a + z = 0
  · have hc : (a : ℂ) + (z : ℂ) = 0 := by exact_mod_cast h
    simp [continuedGapRemainder, continuedRemainderIntegrand, hc, h, gapMass]
  · exact continuedGapRemainder_one_real u h

private theorem gapTransform_one_ofReal_square (u : ℝ → ℝ) (z : ℝ) :
    gapTransform u 1 ((z : ℂ) ^ 2) =
      ((∫ t in Ioi (0 : ℝ), Real.exp ((1 - z ^ 2) * t) * u t : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  unfold gapTransform laplaceWeight
  simp only [pow_one, ofReal_mul, ofReal_exp, ofReal_sub, ofReal_one, ofReal_pow, neg_sub]

/-- The weighted heat mass identity gives the real-ray boundary transform,
with both exponential source contributions included. -/
theorem dividendGapBranch_eq_gapTransform_of_heat_balance (p : Parameters) {u : ℝ → ℝ} {R : ℂ → ℂ}
    (hu : ContinuousOn u (Ici 0)) {z U : ℝ} (hz : 1 < z)
    (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U)
    (hbalance : R (z : ℂ) =
      ((∫ t in Ioi (0 : ℝ), dividendWeightedHeatStrip p u z t : ℝ) : ℂ)) :
    gapSquareRootBranch u R (cashSourceAmplitude p) (stockSourceAmplitude p)
      (heatDrift p) (heatLengthScale p) (z : ℂ) = gapTransform u 1 ((z : ℂ) ^ 2) := by
  let w (t : ℝ) := Real.exp ((1 - z ^ 2) * t)
  let f (t : ℝ) := w t * u t
  let g (a : ℝ) (t : ℝ) := w t * gapMass (a + z) (u t)
  have hf : IntegrableOn f (Ioi 0) := integrableOn_exp_test_of_continuous hu continuous_id hz huU
  have hg (a : ℝ) : IntegrableOn (g a) (Ioi 0) :=
    integrableOn_exp_test_of_continuous hu (continuous_gapMass_parameter _) hz huU
  have hd (a : ℝ) : continuedGapRemainder u 1 (a : ℂ) z =
      ((∫ t in Ioi (0 : ℝ), f t) - ∫ t in Ioi (0 : ℝ), g a t : ℝ) := by
    rw [continuedGapRemainder_one_real_all]
    simp_rw [mul_sub]
    exact_mod_cast integral_sub hf (hg a)
  have hw (t : ℝ) : dividendWeightedHeatStrip p u z t = cashSourceAmplitude p * g (heatDrift p) t -
      stockSourceAmplitude p * g (heatDrift p - heatLengthScale p) t := by
    rw [dividendWeightedHeatStrip_eq]
    simp only [w, g]
    ring
  simp_rw [hw] at hbalance
  rw [integral_sub ((hg _).const_mul _) ((hg _).const_mul _), integral_const_mul, integral_const_mul] at hbalance
  rw [gapSquareRootBranch, dividendGapRemainder, ← ofReal_sub, hd, hd,
    hbalance, gapTransform_one_ofReal_square]
  push_cast
  have hAD : (cashSourceAmplitude p : ℂ) - stockSourceAmplitude p = 1 := by
    exact_mod_cast cashSourceAmplitude_sub_stockSourceAmplitude p
  linear_combination (↑(∫ t in Ioi (0 : ℝ), f t) : ℂ) * hAD

/-- Sending the terminal time to infinity gives the full weighted mass balance
when the remaining weighted heat has limit zero. -/
theorem dividendHeatBalance_of_tendsto_terminal_mass (p : Parameters) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) {z U : ℝ} (hz : 1 < z)
    (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U) {mass : ℝ → ℝ} {initialMass : ℂ}
    (hlim : Tendsto mass atTop (𝓝 0))
    (hbalance : ∀ T ≥ 0, (mass T : ℂ) +
      ((∫ t in (0 : ℝ)..T, dividendWeightedHeatStrip p u z t : ℝ) : ℂ) = initialMass) :
    initialMass = ((∫ t in Ioi (0 : ℝ), dividendWeightedHeatStrip p u z t : ℝ) : ℂ) := by
  have hint := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_dividendWeightedHeatStrip p hu hz huU) tendsto_id
  have hlim' : Tendsto (fun T ↦ (mass T : ℂ) +
      ((∫ t in (0 : ℝ)..T, dividendWeightedHeatStrip p u z t : ℝ) : ℂ)) atTop
      (𝓝 (0 + ((∫ t in Ioi (0 : ℝ), dividendWeightedHeatStrip p u z t : ℝ) : ℂ))) := by
    have h := continuous_ofReal.continuousAt.tendsto.comp (hlim.add hint)
    change Tendsto (fun T ↦ ((mass T + ∫ t in (0 : ℝ)..T, dividendWeightedHeatStrip p u z t : ℝ) : ℂ))
      atTop (𝓝 (((0 : ℝ) + ∫ t in Ioi (0 : ℝ), dividendWeightedHeatStrip p u z t : ℝ) : ℂ)) at h
    simpa only [ofReal_add, ofReal_zero] using h
  have he : ∀ᶠ T : ℝ in atTop, (mass T : ℂ) +
      ((∫ t in (0 : ℝ)..T, dividendWeightedHeatStrip p u z t : ℝ) : ℂ) = initialMass := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact hbalance T hT
  simpa only [zero_add] using tendsto_nhds_unique tendsto_const_nhds (hlim'.congr' he)

/-- The contribution at the final time when testing the heat balance
against the adjoint exponential. -/
noncomputable def dividendWeightedTerminalHeat (H : ℝ → ℝ → ℝ) (z T : ℝ) : ℝ :=
  Real.exp (-(z ^ 2) * T) * ∫ y in Ioi (0 : ℝ), Real.exp (-z * y) * H y T

/-- An exponential envelope at rate one suffices to remove the terminal cutoff
for every real z above one. -/
theorem tendsto_dividendWeightedTerminalHeat {H : ℝ → ℝ → ℝ} {z C : ℝ}
    (hz : 1 < z) (hH : ∀ T ≥ 0, ∀ y > 0, |H y T| ≤ C * Real.exp T) :
    Tendsto (dividendWeightedTerminalHeat H z) atTop (𝓝 0) := by
  have hz₀ : 0 < z := zero_lt_one.trans hz
  have hz₁ : 1 - z ^ 2 < 0 := by nlinarith
  have hlim := ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hz₁)).const_mul (C / z))
  apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hlim)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz₀) 0
  have hb := hi.mul_const (C * Real.exp T)
  have hI : ‖∫ y in Ioi (0 : ℝ), Real.exp (-z * y) * H y T‖ ≤ (C * Real.exp T) / z := by
    have hi_eq : (∫ y in Ioi (0 : ℝ), Real.exp (-z * y) * (C * Real.exp T)) = (C * Real.exp T) / z := by
      rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hz₀)]
      simp [div_eq_mul_inv, mul_comm]
    rw [← hi_eq]
    apply norm_integral_le_of_norm_le hb
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hH T hT y hy) (Real.exp_pos _).le
  rw [dividendWeightedTerminalHeat, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le).trans_eq ?_
  change _ = C / z * Real.exp ((1 - z ^ 2) * T)
  rw [show (1 - z ^ 2) * T = -(z ^ 2) * T + T by ring, Real.exp_add]
  ring

/-- A finite-time weighted heat balance and the heat envelope give the
boundary transform on the real ray. -/
theorem dividendGapBranch_eq_gapTransform_of_finite_heat_balance (p : Parameters)
    {u : ℝ → ℝ} {R : ℂ → ℂ} {H : ℝ → ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) {z U C : ℝ} (hz : 1 < z)
    (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U) (hH : ∀ T ≥ 0, ∀ y > 0, |H y T| ≤ C * Real.exp T)
    (hbalance : ∀ T ≥ 0, (dividendWeightedTerminalHeat H z T : ℂ) +
      ((∫ t in (0 : ℝ)..T, dividendWeightedHeatStrip p u z t : ℝ) : ℂ) = R (z : ℂ)) :
    gapSquareRootBranch u R (cashSourceAmplitude p) (stockSourceAmplitude p)
      (heatDrift p) (heatLengthScale p) (z : ℂ) = gapTransform u 1 ((z : ℂ) ^ 2) :=
  dividendGapBranch_eq_gapTransform_of_heat_balance p hu hz huU
    (dividendHeatBalance_of_tendsto_terminal_mass p hu hz huU
      (tendsto_dividendWeightedTerminalHeat hz hH) hbalance)

/-- Nonnegative heat mass at finite times bounds the integrated positively
weighted gap. The exercise source need only be strictly positive near zero. -/
theorem integrableOn_rescaledGap_of_dividendHeatBalance (p : Parameters) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) {U : ℝ} (huU : ∀ t ≥ 0, u t ∈ Icc (0 : ℝ) U)
    (hω : ∀ t ≥ 0, ∀ y ∈ Ioc 0 (u t), 0 ≤ heatSourceWeight p y)
    (mass : ℝ → ℝ) (initialMass : ℝ) (hmass : ∀ T ≥ 0, 0 ≤ mass T)
    (hbalance : ∀ T ≥ 0, mass T + (∫ t in (0 : ℝ)..T, dividendWeightedHeatStrip p u 0 t) = initialMass) :
    IntegrableOn (fun t ↦ Real.exp t * u t) (Ioi 0) := by
  have hlocal : ∀ᶠ y : ℝ in 𝓝 0, (1 / 2 : ℝ) < heatSourceWeight p y := by
    apply (isOpen_lt continuous_const (heatSourceWeight_continuous p)).mem_nhds
    change (1 / 2 : ℝ) < heatSourceWeight p 0
    norm_num [heatSourceWeight_zero]
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp hlocal
  let d := r / 2
  have hd : 0 < d := half_pos hr
  have hU : 0 ≤ U := (huU 0 le_rfl).1.trans (huU 0 le_rfl).2
  let c := d / (d + U) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hcmp (t : ℝ) (ht : 0 ≤ t) : c * (Real.exp t * u t) ≤ dividendWeightedHeatStrip p u 0 t := by
    have hu₀ := (huU t ht).1
    let m := min d (u t)
    have hm₀ : 0 ≤ m := le_min hd.le hu₀
    have hm₁ : m ≤ u t := min_le_right _ _
    have hm₂ : m ≤ d := min_le_left _ _
    have hm (y : ℝ) (hy : y ∈ Icc 0 m) : (1 / 2 : ℝ) ≤ heatSourceWeight p y := by
      exact (hs (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
                    exact hy.2.trans_lt (hm₂.trans_lt (half_lt_self hr)))).le
    have hcont (a b : ℝ) : IntervalIntegrable (heatSourceWeight p) volume a b :=
      (heatSourceWeight_continuous p).intervalIntegrable _ _
    have hI := intervalIntegral.integral_mono_on hm₀ intervalIntegrable_const (hcont 0 m) hm
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hI
    have hrest : 0 ≤ ∫ y in m..u t, heatSourceWeight p y := by
      apply intervalIntegral.integral_nonneg hm₁
      intro y hy
      rcases (hm₀.trans hy.1).eq_or_lt with he | hp
      · subst y
        simp [heatSourceWeight_zero]
      · exact hω t ht y ⟨hp, hy.2⟩
    have hfull : m * (1 / 2 : ℝ) ≤ ∫ y in (0 : ℝ)..u t, heatSourceWeight p y := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hcont 0 m) (hcont m (u t))]
      linarith
    have hmu : d / (d + U) * u t ≤ m := by
      apply le_min
      · rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (show 0 < d + U by positivity)).2
        nlinarith only [mul_le_mul_of_nonneg_left (huU t ht).2 hd.le, sq_nonneg d]
      · exact mul_le_of_le_one_left hu₀ ((div_le_one (show 0 < d + U by positivity)).2 (by linarith))
    simp only [dividendWeightedHeatStrip, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, one_mul,
      neg_zero, zero_mul, Real.exp_zero]
    calc
      _ = Real.exp t * (d / (d + U) * u t * (1 / 2 : ℝ)) := by dsimp [c]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hmu (by norm_num)).trans hfull) (Real.exp_pos _).le
  let f (t : ℝ) := Real.exp t * u t
  have hf : ContinuousOn f (Ici 0) := Real.continuous_exp.continuousOn.mul hu
  have hloc (T : ℝ) : IntegrableOn f (Ioc 0 T) :=
    (hf.mono (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (initialMass / c) 0 hloc tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [intervalIntegral.integral_congr (g := f) (fun t ht ↦ by
    rw [uIcc_of_le hT] at ht
    exact Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (huU t ht.1).1))]
  apply (le_div_iff₀ hc).2
  have hIf : IntervalIntegrable f volume 0 T := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (hloc T)
  have hIs : IntervalIntegrable (dividendWeightedHeatStrip p u 0) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact (continuousOn_dividendWeightedHeatStrip p hu 0).mono Icc_subset_Ici_self
  have hi := intervalIntegral.integral_mono_on hT (hIf.const_mul c) hIs (fun t ht ↦ hcmp t ht.1)
  rw [intervalIntegral.integral_const_mul, mul_comm c] at hi
  exact hi.trans (by linarith [hbalance T hT, hmass T hT])

end AmericanPut.Dividends
