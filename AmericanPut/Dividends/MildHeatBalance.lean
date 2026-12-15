import AmericanPut.Analysis.MildHeatBalance
import AmericanPut.Dividends.HeatBalance
import AmericanPut.Dividends.InitialHeat

/-! # The weighted balance of a dividend mild heat solution -/

namespace AmericanPut.Dividends

open Complex Filter Function MeasureTheory Set

/-- The strip source in logarithmic heat coordinates, extended by zero in space. -/
noncomputable def dividendHeatStripSource (p : Parameters) (u : ℝ → ℝ) (t y : ℝ) : ℝ :=
  (Ioc (0 : ℝ) (u t)).indicator (fun y ↦ Real.exp t * heatSourceWeight p y) y

/-- The whole-line Gaussian mild equation for the normalized price gap. -/
def SatisfiesDividendMildHeat (p : Parameters) (u h : ℝ → ℝ) (H : ℝ → ℝ → ℝ) : Prop :=
  (∀ y : ℝ, H y 0 = h y) ∧ ∀ T > 0, ∀ y : ℝ,
    H y T = heatFlow T h y -
      ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (dividendHeatStripSource p u s) y

theorem measurable_dividendHeatStripSource (p : Parameters) {u : ℝ → ℝ} (hu : Measurable u) :
    Measurable (uncurry (dividendHeatStripSource p u)) := by
  have hS : MeasurableSet {a : ℝ × ℝ | 0 < a.2 ∧ a.2 ≤ u a.1} := by
    change MeasurableSet ({a : ℝ × ℝ | (0 : ℝ) < a.2} ∩ {a : ℝ × ℝ | a.2 ≤ (u ∘ Prod.fst) a})
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hu.comp measurable_fst))
  convert ((Real.continuous_exp.measurable.comp measurable_fst).mul
    ((heatSourceWeight_continuous p).measurable.comp measurable_snd)).indicator hS using 1
  ext a
  simp only [dividendHeatStripSource, uncurry, indicator, mem_Ioc, mem_ofPred_eq, Pi.mul_apply, comp_apply]

private theorem weighted_dividendHeatStripSource (p : Parameters) (u : ℝ → ℝ) (z s : ℝ) (hu : 0 ≤ u s) :
    Integrable (fun y ↦ Real.exp (-z * y) * dividendHeatStripSource p u s y) ∧
      (∫ y : ℝ, Real.exp (-z * y) * dividendHeatStripSource p u s y) =
        Real.exp s * (∫ y in (0 : ℝ)..u s, Real.exp (-z * y) * heatSourceWeight p y) := by
  let F (y : ℝ) := Real.exp (-z * y) * heatSourceWeight p y
  have hFc : Continuous F := (by fun_prop : Continuous (fun y : ℝ ↦ Real.exp (-z * y))).mul
    (heatSourceWeight_continuous p)
  have hpoint (y : ℝ) : Real.exp (-z * y) * dividendHeatStripSource p u s y =
      (Ioc (0 : ℝ) (u s)).indicator (fun y ↦ Real.exp s * F y) y := by
    unfold dividendHeatStripSource
    by_cases hy : y ∈ Ioc (0 : ℝ) (u s)
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      exact mul_left_comm _ _ _
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
  simp_rw [hpoint]
  refine ⟨?_, ?_⟩
  · exact (((hFc.const_mul (Real.exp s)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc)
  · rw [integral_indicator measurableSet_Ioc, integral_const_mul, intervalIntegral.integral_of_le hu]

set_option maxHeartbeats 650000 in
private theorem integrated_dividendHeatStrip (p : Parameters) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (hum : Measurable u)
    (hu₀ : ∀ s ≥ 0, 0 ≤ u s) (hω : ∀ s ≥ 0, ∀ y ∈ Ioc 0 (u s), 0 ≤ heatSourceWeight p y)
    {T : ℝ} (hT : 0 < T) (z : ℝ) :
    Integrable (fun y ↦ Real.exp (-z * y) *
      ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (dividendHeatStripSource p u s) y) ∧
    (∫ y : ℝ, Real.exp (-z * y) *
      ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (dividendHeatStripSource p u s) y) =
        Real.exp (z ^ 2 * T) * (∫ s in (0 : ℝ)..T, dividendWeightedHeatStrip p u z s) := by
  let F (s y : ℝ) := Real.exp (-z * y) * heatFlow (T - s) (dividendHeatStripSource p u s) y
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  have hm := measurable_dividendHeatStripSource p hum
  have hF : Measurable (uncurry F) := by
    have hG : Measurable (fun a : (ℝ × ℝ) × ℝ ↦
        heatGaussian (T - a.1.1) (a.1.2 - a.2)) := by
      unfold heatGaussian
      fun_prop
    have hS : Measurable (fun a : (ℝ × ℝ) × ℝ ↦ dividendHeatStripSource p u a.1.1 a.2) :=
      hm.comp (by fun_prop : Measurable (fun a : (ℝ × ℝ) × ℝ ↦ (a.1.1, a.2)))
    dsimp [F, heatFlow, uncurry]
    exact (by fun_prop : Measurable (fun a : ℝ × ℝ ↦ Real.exp (-z * a.2))).mul
      (hG.mul hS).stronglyMeasurable.integral_prod_right'.measurable
  have hslice (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) :
      Integrable (F s) ∧ (∫ y : ℝ, F s y) = Real.exp (z ^ 2 * T) * dividendWeightedHeatStrip p u z s := by
    obtain ⟨hi, he⟩ := weighted_dividendHeatStripSource p u z s (hu₀ s hs.1.le)
    have hms : Measurable (dividendHeatStripSource p u s) :=
      hm.comp (by fun_prop : Measurable (fun y : ℝ ↦ (s, y)))
    obtain ⟨hi', he'⟩ := integrable_weightedHeatFlow_and_moment hms (sub_pos.mpr hs.2) (-z) hi
    refine ⟨hi', ?_⟩
    change (∫ y, Real.exp (-z * y) * heatFlow (T - s) (dividendHeatStripSource p u s) y) = _
    rw [he', he, neg_sq, dividendWeightedHeatStrip]
    have hexp : Real.exp (z ^ 2 * (T - s)) * Real.exp s =
        Real.exp (z ^ 2 * T) * Real.exp ((1 - z ^ 2) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [← mul_assoc, hexp, mul_assoc]
  have hFnorm (s y : ℝ) (hs : 0 ≤ s) : ‖F s y‖ = F s y := Real.norm_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ mul_nonneg (heatGaussian_nonneg _ _)
      (indicator_nonneg (fun y hy ↦ mul_nonneg (Real.exp_pos _).le (hω s hs y hy)) _)))
  have hstrip : IntegrableOn (dividendWeightedHeatStrip p u z) (Ioo 0 T) :=
    ((continuousOn_dividendWeightedHeatStrip p hu z).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hprod : Integrable (uncurry F) (ν.prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      exact (hslice s hs).1
    · have hh : Integrable (fun s ↦ Real.exp (z ^ 2 * T) * dividendWeightedHeatStrip p u z s) ν :=
        hstrip.const_mul _
      apply hh.congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      change Real.exp (z ^ 2 * T) * dividendWeightedHeatStrip p u z s = ∫ y, ‖F s y‖
      simp_rw [fun y ↦ hFnorm s y hs.1.le]
      exact (hslice s hs).2.symm
  have he (y : ℝ) : (∫ s, F s y ∂ν) = Real.exp (-z * y) *
      ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (dividendHeatStripSource p u s) y :=
    integral_const_mul _ _
  constructor
  · simpa only [uncurry, he] using hprod.integral_prod_right
  · simp_rw [← he]
    rw [← integral_integral_swap hprod, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact (hslice s hs).2

private theorem heatIntegral_Ioi_eq_integral {f : ℝ → ℝ} (hf : ∀ y ≤ 0, f y = 0) :
    (∫ y in Ioi (0 : ℝ), f y) = ∫ y, f y := by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : 0 < y
  · exact indicator_of_mem hy _
  · rw [indicator_of_notMem (fun hy' ↦ hy hy'), hf y (le_of_not_gt hy)]

/-- Testing the Gaussian mild equation gives the finite weighted heat balance. -/
theorem dividendWeightedHeatBalance_of_mild (p : Parameters) {u h : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (hum : Measurable u) (hu₀ : ∀ s ≥ 0, 0 ≤ u s)
    (hω : ∀ s ≥ 0, ∀ y ∈ Ioc 0 (u s), 0 ≤ heatSourceWeight p y) (hhm : Measurable h)
    (hmild : SatisfiesDividendMildHeat p u h H) (hzero : ∀ T ≥ 0, ∀ y ≤ 0, H y T = 0)
    (z : ℝ) (hhi : Integrable (fun y ↦ Real.exp (-z * y) * h y)) (T : ℝ) (hT : 0 ≤ T) :
    dividendWeightedTerminalHeat H z T + (∫ s in (0 : ℝ)..T, dividendWeightedHeatStrip p u z s) =
      ∫ y in Ioi (0 : ℝ), Real.exp (-z * y) * h y := by
  rcases hT.eq_or_lt with rfl | hT
  · simp [dividendWeightedTerminalHeat, hmild.1]
  obtain ⟨hI, hIeq⟩ := integrable_weightedHeatFlow_and_moment hhm hT (-z) hhi
  obtain ⟨hS, hSeq⟩ := integrated_dividendHeatStrip p hu hum hu₀ hω hT z
  have hv (y : ℝ) : Real.exp (-z * y) * H y T = Real.exp (-z * y) * heatFlow T h y -
      Real.exp (-z * y) * ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (dividendHeatStripSource p u s) y := by
    rw [hmild.2 T hT y, mul_sub]
  have hh0 (y : ℝ) (hy : y ≤ 0) : h y = 0 := (hmild.1 y).symm.trans (hzero 0 le_rfl y hy)
  rw [dividendWeightedTerminalHeat,
    heatIntegral_Ioi_eq_integral (fun y hy ↦ by rw [hzero T hT.le y hy, mul_zero]),
    heatIntegral_Ioi_eq_integral (fun y hy ↦ by rw [hh0 y hy, mul_zero])]
  simp_rw [hv, integral_sub hI hS, hIeq, hSeq, neg_sq]
  have ht : Real.exp (-(z ^ 2) * T) * Real.exp (z ^ 2 * T) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [mul_sub, ← mul_assoc, ← mul_assoc, ht]
  ring

/-- The actual transformed expiry payoff supplies the initial term in the
finite weighted balance of the dividend mild equation. -/
theorem dividendWeightedHeatBalance_of_initial_mild (p : Parameters) {u : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (hum : Measurable u) (hu₀ : ∀ s ≥ 0, 0 ≤ u s)
    (hω : ∀ s ≥ 0, ∀ y ∈ Ioc 0 (u s), 0 ≤ heatSourceWeight p y)
    (hmild : SatisfiesDividendMildHeat p u ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) H)
    (hzero : ∀ T ≥ 0, ∀ y ≤ 0, H y T = 0)
    {z : ℝ} (hz : 0 ≤ z) (T : ℝ) (hT : 0 ≤ T) :
    (dividendWeightedTerminalHeat H z T : ℂ) +
      ((∫ s in (0 : ℝ)..T, dividendWeightedHeatStrip p u z s : ℝ) : ℂ) =
      initialHeatTransform p (z : ℂ) := by
  let h := (Ioi (0 : ℝ)).indicator (initialHeatProfile p)
  have hhm : Measurable h :=
    ((continuousOn_initialHeatProfile p).mono Ioi_subset_Ici_self).measurable_piecewise
      (g := fun _ ↦ 0) continuousOn_const measurableSet_Ioi
  have hi : Integrable (fun y ↦ Real.exp (-z * y) * h y) := by
    have he : (fun y ↦ Real.exp (-z * y) * h y) = (Ioi (0 : ℝ)).indicator
        (fun y ↦ Real.exp (-z * y) * initialHeatProfile p y) := by
      funext y
      exact (indicator_mul_right (i := y) (Ioi 0) (fun y ↦ Real.exp (-z * y)) (initialHeatProfile p)).symm
    rw [he, integrable_indicator_iff measurableSet_Ioi]
    apply ((integrableOn_exp_mul_Ioi (show -(z + 1) < 0 by linarith) 0).mul_const (initialHeatBound p)).mono'
    · exact ((by fun_prop : Continuous (fun y : ℝ ↦ Real.exp (-z * y))).continuousOn.mul
        (continuousOn_initialHeatProfile p)).mono Ioi_subset_Ici_self
        |>.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (initialHeatProfile_nonneg p y)]
      refine (mul_le_mul_of_nonneg_left (initialHeatProfile_le p hy.le) (Real.exp_pos _).le).trans_eq ?_
      rw [show -(z + 1) * y = -z * y + -y by ring, Real.exp_add]
      ring
  have hI : initialHeatTransform p (z : ℂ) = ((∫ y in Ioi (0 : ℝ),
      Real.exp (-z * y) * initialHeatProfile p y : ℝ) : ℂ) := by
    change (∫ y in Ioi (0 : ℝ), Complex.exp (-(z : ℂ) * (y : ℂ)) * (initialHeatProfile p y : ℂ)) = _
    rw [← integral_complex_ofReal]
    simp only [ofReal_mul, ofReal_exp, ofReal_neg]
  rw [← ofReal_add, dividendWeightedHeatBalance_of_mild p hu hum hu₀ hω hhm hmild hzero z hi T hT, hI]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change Real.exp (-z * y) * h y = Real.exp (-z * y) * initialHeatProfile p y
  rw [show h y = initialHeatProfile p y from indicator_of_mem hy _]

/-- The mild equation and heat envelope imply the real-ray boundary transform. -/
theorem dividendGapBranch_eq_gapTransform_of_initial_mild (p : Parameters) {u : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (hum : Measurable u) {U C : ℝ}
    (huU : ∀ s ≥ 0, u s ∈ Icc (0 : ℝ) U)
    (hω : ∀ s ≥ 0, ∀ y ∈ Ioc 0 (u s), 0 ≤ heatSourceWeight p y)
    (hmild : SatisfiesDividendMildHeat p u ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) H)
    (hzero : ∀ T ≥ 0, ∀ y ≤ 0, H y T = 0)
    (hH : ∀ T ≥ 0, ∀ y > 0, |H y T| ≤ C * Real.exp T) {z : ℝ} (hz : 1 < z) :
    gapSquareRootBranch u (initialHeatTransform p) (cashSourceAmplitude p) (stockSourceAmplitude p)
      (heatDrift p) (heatLengthScale p) (z : ℂ) = gapTransform u 1 ((z : ℂ) ^ 2) :=
  dividendGapBranch_eq_gapTransform_of_finite_heat_balance p hu hz (fun t ht ↦ huU t ht.le) hH
    (dividendWeightedHeatBalance_of_initial_mild p hu hum (fun t ht ↦ (huU t ht).1)
      hω hmild hzero (zero_lt_one.trans hz).le)

/-- A nonnegative mild heat solution has finite total weighted boundary gap. -/
theorem integrableOn_rescaledGap_of_initial_mild (p : Parameters) {u : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (hum : Measurable u) {U : ℝ}
    (huU : ∀ s ≥ 0, u s ∈ Icc (0 : ℝ) U)
    (hω : ∀ s ≥ 0, ∀ y ∈ Ioc 0 (u s), 0 ≤ heatSourceWeight p y)
    (hmild : SatisfiesDividendMildHeat p u ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) H)
    (hzero : ∀ T ≥ 0, ∀ y ≤ 0, H y T = 0)
    (hnonneg : ∀ T ≥ 0, ∀ y > 0, 0 ≤ H y T) :
    IntegrableOn (fun t ↦ Real.exp t * u t) (Ioi 0) := by
  apply integrableOn_rescaledGap_of_dividendHeatBalance p hu huU hω
    (dividendWeightedTerminalHeat H 0) (initialHeatTransform p 0).re
  · intro T hT
    unfold dividendWeightedTerminalHeat
    apply mul_nonneg (Real.exp_nonneg _)
    exact setIntegral_nonneg measurableSet_Ioi (fun y hy ↦ mul_nonneg (Real.exp_nonneg _) (hnonneg T hT y hy))
  · intro T hT
    have ha := dividendWeightedHeatBalance_of_initial_mild p hu hum (fun t ht ↦ (huU t ht).1)
      hω hmild hzero (z := 0) le_rfl T hT
    simpa only [add_re, ofReal_re, ofReal_zero] using congrArg Complex.re ha

end AmericanPut.Dividends
