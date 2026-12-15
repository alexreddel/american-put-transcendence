import AmericanPut.Analysis.HeatTailPotential
import AmericanPut.Analysis.HeatPotentialTimeJets
import AmericanPut.Analysis.NormalizationTransfer
import AmericanPut.Analysis.RealHeatApproximation
import AmericanPut.Dividends.HeatPerpetual
import AmericanPut.Dividends.MildHeatBalance

/-! # The mild heat equation for the dividend premium gap -/

namespace AmericanPut.Dividends

open Analysis Filter MeasureTheory Set
open scoped Topology

/-- Normalized heat difference of the perpetual and finite-maturity premium prices. -/
noncomputable def premiumHeatGap (p : Parameters) (b : ℝ → ℝ) (y t : ℝ) : ℝ :=
  heatPriceGap p (premiumPut p b) (stockAtHeatCoordinate p y) t

private theorem integrable_exp_mul_heatKernel {t : ℝ} (ht : 0 < t) (k x : ℝ) :
    Integrable (fun y ↦ Real.exp (k * y) * heatGaussian t (x - y)) := by
  simpa only [show ∀ y : ℝ, x - y = -(y - x) by intros; ring, heatGaussian_neg] using
    integrable_exp_mul_heatGaussian ht k x

private theorem integral_exp_mul_heatKernel {t : ℝ} (ht : 0 < t) (k x : ℝ) :
    (∫ y : ℝ, Real.exp (k * y) * heatGaussian t (x - y)) = Real.exp (k * x + k ^ 2 * t) := by
  simpa only [show ∀ y : ℝ, x - y = -(y - x) by intros; ring, heatGaussian_neg] using
    integral_exp_mul_heatGaussian ht k x

theorem heatPerpetualProfile_sub_heatExpiryPayoff (p : Parameters) (y : ℝ) :
    heatPerpetualProfile p y - heatExpiryPayoff p y =
      (Ioi (0 : ℝ)).indicator (initialHeatProfile p) y := by
  have he : heatPerpetualProfile p y - heatExpiryPayoff p y = initialHeatProfile p y := by
    rw [heatPerpetualProfile, heatExpiryPayoff, heatPriceFactor, heatSpot_stockAtHeatCoordinate]
    unfold initialHeatProfile initialHeatScale
    ring
  rw [he]
  rcases le_or_gt y 0 with hy | hy
  · rw [indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from not_lt.mpr hy)]
    have hs : stockAtHeatCoordinate p y ≤ perpetualBoundary p := by
      simpa only [stockAtHeatCoordinate, mul_one] using mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (heatLengthScale_pos p).le hy))
        (perpetualBoundary_pos p).le
    rw [initialHeatProfile, perpetualPut, ite_eq_left hs, max_eq_left
      (sub_nonneg.mpr (hs.trans (perpetualBoundary_lt_strike p).le)), sub_self, mul_zero, zero_div]
  · rw [indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy)]

private theorem integrable_heatKernel_heatExpiryPayoff (p : Parameters) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y ↦ heatGaussian t (x - y) * heatExpiryPayoff p y) := by
  have hN : 0 < initialHeatScale p := div_pos (perpetualExerciseSource_pos p) (heatTimeScale_pos p)
  have hc : Continuous (heatExpiryPayoff p) := by unfold heatExpiryPayoff stockAtHeatCoordinate; fun_prop
  apply ((integrable_exp_mul_heatKernel ht (-heatDrift p) x).const_mul (p.strike / initialHeatScale p)).mono'
  · exact ((by unfold heatGaussian; fun_prop : Measurable (fun y ↦ heatGaussian t (x - y))).mul
      hc.measurable).aestronglyMeasurable
  · filter_upwards with y
    have hpay : max (p.strike - stockAtHeatCoordinate p y) 0 ≤ p.strike :=
      max_le (sub_le_self _ (stockAtHeatCoordinate_pos p y).le) p.strike_pos.le
    have hW : 0 ≤ heatExpiryPayoff p y := by unfold heatExpiryPayoff; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (heatGaussian_nonneg _ _) hW)]
    unfold heatExpiryPayoff
    convert mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hN).mpr
      (mul_le_mul_of_nonneg_left hpay (Real.exp_nonneg _))) (heatGaussian_nonneg t (x - y)) using 1
    ring

private theorem integrable_heatKernel_initialGap (p : Parameters) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y ↦ heatGaussian t (x - y) *
      (Ioi (0 : ℝ)).indicator (initialHeatProfile p) y) := by
  have hm : Measurable ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) :=
    ((continuousOn_initialHeatProfile p).mono Ioi_subset_Ici_self).measurable_piecewise
      (g := fun _ ↦ 0) continuousOn_const measurableSet_Ioi
  apply ((integrable_exp_mul_heatKernel ht (-1) x).const_mul (initialHeatBound p)).mono'
  · exact ((by unfold heatGaussian; fun_prop : Measurable (fun y ↦ heatGaussian t (x - y))).mul
      hm).aestronglyMeasurable
  · filter_upwards with y
    simp only [neg_one_mul]
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hy, Real.norm_of_nonneg
        (mul_nonneg (heatGaussian_nonneg _ _) (initialHeatProfile_nonneg p y))]
      exact (mul_le_mul_of_nonneg_left (initialHeatProfile_le p hy.le) (heatGaussian_nonneg t (x - y))
        ).trans_eq (by ring)
    · rw [indicator_of_notMem hy, mul_zero, norm_zero]
      positivity [(initialHeatBound_pos p).le, heatGaussian_nonneg t (x - y)]

theorem heatFlow_perpetual_sub_expiry (p : Parameters) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatFlow t (heatPerpetualProfile p) x - heatFlow t (heatExpiryPayoff p) x =
      heatFlow t ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) x := by
  unfold heatFlow
  rw [sub_eq_iff_eq_add,
    ← integral_add (integrable_heatKernel_initialGap p ht x) (integrable_heatKernel_heatExpiryPayoff p ht x)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← heatPerpetualProfile_sub_heatExpiryPayoff]
  ring

private theorem heatPremiumSource_sub (p : Parameters) {u : ℝ → ℝ} {v : ℝ} (hv : 0 ≤ u v)
    (y : ℝ) :
    heatPremiumSource p u v y - heatPremiumSource p (fun _ ↦ 0) v y =
      dividendHeatStripSource p u v y := by
  unfold heatPremiumSource dividendHeatStripSource
  rcases le_or_gt y 0 with hy | hy
  · simp only [indicator_of_mem (show y ∈ Iic (u v) from hy.trans hv),
      indicator_of_mem (show y ∈ Iic (0 : ℝ) from hy),
      indicator_of_notMem (show y ∉ Ioc 0 (u v) from fun hy' ↦ (not_lt.mpr hy) hy'.1), sub_self]
  · rw [indicator_of_notMem (show y ∉ Iic (0 : ℝ) from not_le.mpr hy), sub_zero]
    by_cases hu : y ≤ u v
    · simp only [indicator_of_mem (show y ∈ Iic (u v) from hu),
        indicator_of_mem (show y ∈ Ioc 0 (u v) from ⟨hy, hu⟩)]
    · simp only [indicator_of_notMem (show y ∉ Iic (u v) from hu),
        indicator_of_notMem (show y ∉ Ioc 0 (u v) from fun hy' ↦ hu hy'.2)]

private theorem norm_heatPremiumSource_le (p : Parameters) (u : ℝ → ℝ) (v y : ℝ) :
    ‖heatPremiumSource p u v y‖ ≤ Real.exp v *
      (|cashSourceAmplitude p| * Real.exp (-heatDrift p * y) +
        |stockSourceAmplitude p| * Real.exp ((heatLengthScale p - heatDrift p) * y)) := by
  by_cases hy : y ∈ Iic (u v)
  · rw [heatPremiumSource, indicator_of_mem hy, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
      heatSourceWeight_eq_exponentials, neg_sub]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    simpa only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
      norm_sub_le (cashSourceAmplitude p * Real.exp (-heatDrift p * y))
        (stockSourceAmplitude p * Real.exp ((heatLengthScale p - heatDrift p) * y))
  · rw [heatPremiumSource, indicator_of_notMem hy, norm_zero]
    positivity

private theorem measurable_heatPremiumSource (p : Parameters) {u : ℝ → ℝ} (hu : Measurable u) :
    Measurable (Function.uncurry (heatPremiumSource p u)) := by
  have hm : MeasurableSet {a : ℝ × ℝ | a.2 ≤ u a.1} :=
    measurableSet_le measurable_snd (hu.comp measurable_fst)
  convert ((Real.continuous_exp.measurable.comp measurable_fst).mul
    ((heatSourceWeight_continuous p).measurable.comp measurable_snd)).indicator hm using 1
  ext a
  simp only [heatPremiumSource, Function.uncurry, indicator, mem_Iic, mem_ofPred_eq, Pi.mul_apply,
    Function.comp_apply]

private theorem heatPremiumSource_flow_bound (p : Parameters) {u : ℝ → ℝ} (hum : Measurable u)
    {t : ℝ} (ht : 0 < t) (v x : ℝ) :
    Integrable (fun y ↦ heatGaussian t (x - y) * heatPremiumSource p u v y) ∧
     ‖heatFlow t (heatPremiumSource p u v) x‖ ≤ Real.exp v *
      (|cashSourceAmplitude p| * Real.exp (-heatDrift p * x + (-heatDrift p) ^ 2 * t) +
        |stockSourceAmplitude p| * Real.exp ((heatLengthScale p - heatDrift p) * x +
          (heatLengthScale p - heatDrift p) ^ 2 * t)) := by
  let A (k B y : ℝ) := B * (Real.exp (k * y) * heatGaussian t (x - y))
  let D (y : ℝ) := Real.exp v *
    (A (-heatDrift p) |cashSourceAmplitude p| y +
      A (heatLengthScale p - heatDrift p) |stockSourceAmplitude p| y)
  have hAi (k B : ℝ) : Integrable (A k B) := (integrable_exp_mul_heatKernel ht k x).const_mul B
  have hD : Integrable D := ((hAi _ _).add (hAi _ _)).const_mul _
  have hle (y : ℝ) : ‖heatGaussian t (x - y) * heatPremiumSource p u v y‖ ≤ D y := by
    rw [norm_mul, Real.norm_of_nonneg (heatGaussian_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_left (norm_heatPremiumSource_le p u v y)
      (heatGaussian_nonneg _ _)).trans_eq (by unfold D A; ring)
  have hmeas : Measurable (fun y ↦ heatGaussian t (x - y) * heatPremiumSource p u v y) := by
    refine (by unfold heatGaussian; fun_prop : Measurable (fun y ↦ heatGaussian t (x - y))).mul ?_
    exact (measurable_heatPremiumSource p hum).comp (measurable_const.prodMk measurable_id)
  refine ⟨hD.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hle), ?_⟩
  unfold heatFlow
  refine (norm_integral_le_of_norm_le hD (Filter.Eventually.of_forall hle)).trans_eq ?_
  rw [show D = fun y ↦ Real.exp v * (A (-heatDrift p) |cashSourceAmplitude p| y +
      A (heatLengthScale p - heatDrift p) |stockSourceAmplitude p| y) from rfl,
    integral_const_mul, integral_add (hAi _ _) (hAi _ _)]
  simp only [A, integral_const_mul, integral_exp_mul_heatKernel ht]

private theorem integrableOn_heatPremiumSource_flow (p : Parameters) {u : ℝ → ℝ} (hum : Measurable u)
    (t x : ℝ) :
    IntegrableOn (fun v ↦ heatFlow (t - v) (heatPremiumSource p u v) x) (Ioo 0 t) := by
  let C := Real.exp t *
    (|cashSourceAmplitude p| * Real.exp (-heatDrift p * x + (-heatDrift p) ^ 2 * t) +
      |stockSourceAmplitude p| * Real.exp ((heatLengthScale p - heatDrift p) * x +
        (heatLengthScale p - heatDrift p) ^ 2 * t))
  have hC : IntegrableOn (fun _ : ℝ ↦ C) (Ioo 0 t) := integrableOn_const (ne_of_lt measure_Ioo_lt_top)
  apply hC.mono'
  · have ha : Measurable (fun a : ℝ × ℝ ↦ heatGaussian (t - a.1) (x - a.2)) := by
      unfold heatGaussian
      fun_prop
    have hm : Measurable (fun a : ℝ × ℝ ↦
        heatGaussian (t - a.1) (x - a.2) * heatPremiumSource p u a.1 a.2) :=
      ha.mul (measurable_heatPremiumSource p hum)
    exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := t))] with v hv
    refine (heatPremiumSource_flow_bound p hum (sub_pos.mpr hv.2) v x).2.trans ?_
    apply mul_le_mul (Real.exp_le_exp.mpr hv.2.le) _ (by positivity) (Real.exp_nonneg _)
    apply add_le_add
    all_goals
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (abs_nonneg _)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ hv.1.le) (sq_nonneg _))

/-- Subtracting the two full-line Gaussian representations gives the moving
strip equation for the dividend premium price gap. -/
theorem premiumPut_satisfiesDividendMildHeat (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) :
    SatisfiesDividendMildHeat p (normalizedBoundaryGap p b)
      ((Ioi (0 : ℝ)).indicator (initialHeatProfile p))
      (fun y ↦ heatPriceGap p (premiumPut p b) (stockAtHeatCoordinate p y)) := by
  constructor
  · intro y
    change heatPriceGap p (premiumPut p b) (stockAtHeatCoordinate p y) 0 = _
    rw [heatPriceGap, mul_zero, Real.exp_zero, one_mul, premiumPut_at_expiry]
    simpa only [heatPerpetualProfile, heatExpiryPayoff, heatPriceFactor,
      heatSpot_stockAtHeatCoordinate, initialHeatScale, div_mul_eq_mul_div] using
      heatPerpetualProfile_sub_heatExpiryPayoff p y
  · intro t ht x
    let u := normalizedBoundaryGap p b
    have hum : Measurable u := (normalizedBoundaryGap_antitone p hb).measurable
    have hmi := integrableOn_heatPremiumSource_flow p hum t x
    have hpi := integrableOn_heatPremiumSource_flow p (u := fun _ ↦ 0) measurable_const t x
    have hdiff :
        (∫ v in Ioo 0 t, heatFlow (t - v) (heatPremiumSource p u v) x) -
          (∫ v in Ioo 0 t, heatFlow (t - v) (heatPremiumSource p (fun _ ↦ 0) v) x) =
        ∫ v in Ioo 0 t, heatFlow (t - v) (dividendHeatStripSource p u v) x := by
      rw [← integral_sub hmi hpi]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro v hv
      have hmt := (heatPremiumSource_flow_bound p hum (sub_pos.mpr hv.2) v x).1
      have hpt := (heatPremiumSource_flow_bound p (u := fun _ ↦ 0) measurable_const
        (sub_pos.mpr hv.2) v x).1
      unfold heatFlow
      dsimp only
      rw [← integral_sub hmt hpt]
      apply integral_congr_ae
      filter_upwards with y
      rw [← mul_sub, heatPremiumSource_sub p (normalizedBoundaryGap_nonneg p hb v)]
    have h := heatFlow_perpetual_sub_expiry p ht x
    have hP := perpetualPut_eq_heatPotential p ht x
    have hM := premiumPut_eq_heatPotential p hb ht x
    change heatPriceGap p (premiumPut p b) (stockAtHeatCoordinate p x) t = _
    unfold heatPriceGap
    rw [mul_sub, ← heatPerpetualProfile, hP, hM]
    linear_combination h - hdiff

theorem continuous_normalizedGap (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b) :
    Continuous (normalizedBoundaryGap p b) := by
  have h := (normalizedBoundaryGap_continuousOn p hb).comp_continuous
    ((continuous_const (y := (0 : ℝ))).max continuous_id) (fun t ↦ le_max_left 0 t)
  convert h using 1
  ext t
  change normalizedBoundaryGap p b t = normalizedBoundaryGap p b (max 0 t)
  rcases le_or_gt 0 t with ht | ht
  · rw [max_eq_right ht]
  · simp [max_eq_left ht.le, normalizedBoundaryGap, not_lt.mpr ht.le]

theorem initialGap_eq_max (p : Parameters) (y : ℝ) :
    (Ioi (0 : ℝ)).indicator (initialHeatProfile p) y = initialHeatProfile p (max 0 y) := by
  rcases lt_or_ge 0 y with hy | hy
  · rw [indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy), max_eq_right hy.le]
  · rw [indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from not_lt.mpr hy), max_eq_left hy]
    simp [initialHeatProfile, stockAtHeatCoordinate, perpetualPut, (perpetualBoundary_lt_strike p).le]

theorem continuousOn_initialEvolution (p : Parameters) :
    ContinuousOn (fun z : ℝ × ℝ ↦ if 0 < z.1 then
      heatFlow z.1 ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) z.2
      else (Ioi (0 : ℝ)).indicator (initialHeatProfile p) z.2) (Ici 0 ×ˢ univ) := by
  let h := (Ioi (0 : ℝ)).indicator (initialHeatProfile p)
  let F (z : ℝ × ℝ) (y : ℝ) := heatGaussian 1 y * h (z.2 + Real.sqrt z.1 * y)
  have hh : Continuous h := by
    have hc := (continuousOn_initialHeatProfile p).comp_continuous
      ((continuous_const (y := (0 : ℝ))).max continuous_id) (fun y ↦ le_max_left 0 y)
    have he : (initialHeatProfile p ∘ fun y ↦ max 0 (id y)) = h :=
      funext fun y ↦ (initialGap_eq_max p y).symm
    rwa [he] at hc
  have hnorm (y : ℝ) : ‖h y‖ ≤ initialHeatBound p := by
    rw [show h y = initialHeatProfile p (max 0 y) from initialGap_eq_max p y,
      Real.norm_of_nonneg (initialHeatProfile_nonneg p _)]
    exact (initialHeatProfile_le p (le_max_left 0 y)).trans
      (mul_le_of_le_one_right (initialHeatBound_pos p).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left 0 y))))
  have hF : Continuous (fun z : ℝ × ℝ ↦ ∫ y : ℝ, F z y) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ heatGaussian 1 y * initialHeatBound p) ?_ ?_ ?_ ?_
    · exact .of_forall fun s ↦ ((by unfold heatGaussian; fun_prop : Measurable (heatGaussian 1)).mul
        (hh.measurable.comp (by fun_prop))).aestronglyMeasurable
    · exact .of_forall fun s ↦ .of_forall fun y ↦ by
        change ‖heatGaussian 1 y * h (s.2 + Real.sqrt s.1 * y)‖ ≤ _
        rw [norm_mul, Real.norm_of_nonneg (heatGaussian_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (hnorm _) (heatGaussian_nonneg _ _)
    · simpa only [zero_mul, Real.exp_zero, one_mul, sub_zero] using
        (integrable_exp_mul_heatGaussian (by norm_num : (0 : ℝ) < 1) 0 0).mul_const (initialHeatBound p)
    · exact .of_forall fun y ↦ by
        have hc : Continuous (fun s : ℝ × ℝ ↦ F s y) := by unfold F; fun_prop
        exact hc.tendsto z
  apply hF.continuousOn.congr
  rintro ⟨t, x⟩ ht
  change (if 0 < t then heatFlow t h x else h x) = ∫ y : ℝ, F (t, x) y
  rcases (show 0 ≤ t from ht.1).eq_or_lt with he | ht'
  · subst t
    rw [ite_eq_right (lt_irrefl _)]
    simp only [F, Real.sqrt_zero, zero_mul, add_zero, integral_mul_const]
    have h1 := integral_heatGaussian (by norm_num : (0 : ℝ) < 1) 0
    simpa only [sub_zero, one_mul] using (congrArg (· * h x) h1).symm
  · rw [ite_eq_left ht', heatFlow]
    let G (y : ℝ) := heatGaussian t (x - y) * h y
    have ha : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht'
    have he := Measure.integral_comp_mul_left (fun y ↦ G (y + x)) (Real.sqrt t)
    rw [integral_add_right_eq_self, abs_of_pos (inv_pos.mpr ha), smul_eq_mul] at he
    calc
      (∫ y : ℝ, G y) = Real.sqrt t * ∫ y : ℝ, G (Real.sqrt t * y + x) := by
        rw [he, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        unfold G F
        rw [show x - (Real.sqrt t * y + x) = -(Real.sqrt t * y) by ring,
          heatGaussian_neg, ← mul_assoc, Analysis.heatGaussian_scale_sqrt ht', add_comm x]

theorem integral_exp_mul_heatKernel_Iic {t : ℝ} (ht : 0 < t) (k c x : ℝ) :
    (∫ y in Iic c, Real.exp (k * y) * heatGaussian t (x - y)) =
      heatGaussianTail (-k) (-c) t (-x) := by
  rw [heatGaussianTail_eq_integral ht, integral_Ici_eq_integral_Ioi,
    ← integral_comp_neg_Iic c (fun y ↦ Real.exp (-k * y) * heatGaussian t (-x - y))]
  apply integral_congr_ae
  filter_upwards with y
  simp only [neg_mul, mul_neg, neg_neg, sub_neg_eq_add]
  rw [show -x + y = -(x - y) by ring, heatGaussian_neg]

private theorem integral_exp_mul_heatKernel_strip {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) (k x : ℝ) :
    (∫ y in Ioc 0 c, Real.exp (k * y) * heatGaussian t (x - y)) =
      heatGaussianTail (-k) (-c) t (-x) - heatGaussianTail (-k) 0 t (-x) := by
  let f (y : ℝ) := Real.exp (k * y) * heatGaussian t (x - y)
  have hi : Integrable f := integrable_exp_mul_heatKernel ht k x
  have hsets : Iic (0 : ℝ) ∪ Ioc 0 c = Iic c := by
    ext y
    change (y ≤ 0 ∨ (0 < y ∧ y ≤ c)) ↔ y ≤ c
    constructor
    · rintro (hy | hy)
      · exact hy.trans hc
      · exact hy.2
    · intro hy
      by_cases hy₀ : y ≤ 0
      · exact Or.inl hy₀
      · exact Or.inr ⟨lt_of_not_ge hy₀, hy⟩
  have hd : Disjoint (Iic (0 : ℝ)) (Ioc 0 c) :=
    disjoint_left.mpr fun _ hy₁ hy₂ ↦ (not_lt.mpr hy₁) hy₂.1
  have he : (∫ y in Iic (0 : ℝ), f y) + (∫ y in Ioc 0 c, f y) = ∫ y in Iic c, f y := by
    rw [← hsets, setIntegral_union hd measurableSet_Ioc hi.integrableOn hi.integrableOn]
  rw [show (∫ y in Ioc 0 c, f y) = (∫ y in Iic c, f y) - ∫ y in Iic (0 : ℝ), f y by linarith]
  rw [integral_exp_mul_heatKernel_Iic ht, integral_exp_mul_heatKernel_Iic ht, neg_zero]

theorem integrableOn_heatTailPotential_integrand (k x : ℝ) {c : ℝ → ℝ} (hc : Measurable c)
    (t : ℝ) :
    IntegrableOn (fun v ↦ Real.exp v * heatTailExtension k (c v) (t - v) x) (Ioo 0 t) := by
  let C := Real.exp (t + k * x + k ^ 2 * t)
  have hC : IntegrableOn (fun _ : ℝ ↦ C) (Ioo 0 t) := integrableOn_const (ne_of_lt measure_Ioo_lt_top)
  apply hC.mono'
  · exact (Real.continuous_exp.measurable.mul ((measurable_heatTailExtension k).comp
      (show Measurable (fun v : ℝ ↦ (t - v, c v, x)) by fun_prop))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := t))] with v hv
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (norm_heatTailExtension_le k (c v) (t - v) x)
      (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (sub_le_self t hv.1.le) (sq_nonneg k)
    linarith [hv.2.le]

private theorem continuousOn_heatTailPotential_time (k x : ℝ) {c : ℝ → ℝ} (hc : Continuous c) :
    ContinuousOn (fun t ↦ heatTailPotential k c t x) (Ici 0) := by
  have hmap : MapsTo (fun t : ℝ ↦ (t, x)) (Ici 0) (Ici 0 ×ˢ (univ : Set ℝ)) :=
    fun _ ht ↦ ⟨ht, mem_univ _⟩
  have hc' : Continuous (fun t : ℝ ↦ (t, x)) := continuous_id.prodMk continuous_const
  have h := (continuousOn_heatTailPotential k hc).comp hc'.continuousOn hmap
  simpa only [Function.comp_def] using h

set_option maxHeartbeats 800000 in
private theorem continuousOn_heatStripEvolution (p : Parameters) {u : ℝ → ℝ} (hu : Continuous u)
    (hu₀ : ∀ v > 0, 0 ≤ u v) (x : ℝ) :
    ContinuousOn (fun t ↦ ∫ v in Ioo 0 t,
      heatFlow (t - v) (dividendHeatStripSource p u v) x) (Ici 0) := by
  let Q (k : ℝ) (c : ℝ → ℝ) (t : ℝ) := heatTailPotential (-k) (fun v ↦ -c v) t (-x)
  have hQ (k : ℝ) (c : ℝ → ℝ) (hc : Continuous c) : ContinuousOn (Q k c) (Ici 0) := by
    exact continuousOn_heatTailPotential_time (-k) (-x)
      (show Continuous (fun v ↦ -c v) by fun_prop)
  let k := -heatDrift p
  let l := heatLengthScale p - heatDrift p
  have hD (a : ℝ) : ContinuousOn (fun t ↦ Q a u t - Q a (fun _ ↦ 0) t) (Ici 0) :=
    (hQ a u hu).sub (hQ a _ continuous_const)
  refine (((hD k).const_mul (cashSourceAmplitude p)).sub
    ((hD l).const_mul (stockSourceAmplitude p))).congr fun t ht ↦ ?_
  let L (a : ℝ) (c : ℝ → ℝ) (v : ℝ) :=
    Real.exp v * heatTailExtension (-a) (-c v) (t - v) (-x)
  have hI (a : ℝ) (c : ℝ → ℝ) (hc : Continuous c) :
      IntegrableOn (L a c) (Ioo 0 t) :=
    integrableOn_heatTailPotential_integrand (-a) (-x)
      (show Measurable (fun v ↦ -c v) by fun_prop) t
  have hL (a : ℝ) (c : ℝ → ℝ) : Q a c t = ∫ v in Ioo 0 t, L a c v := by
    dsimp only [Q, L, heatTailPotential]
    rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  change (∫ v in Ioo 0 t, heatFlow (t - v) (dividendHeatStripSource p u v) x) =
    cashSourceAmplitude p * (Q k u t - Q k (fun _ ↦ 0) t) -
      stockSourceAmplitude p * (Q l u t - Q l (fun _ ↦ 0) t)
  have hSub (a C : ℝ) : IntegrableOn (fun v ↦ C * (L a u v - L a (fun _ ↦ 0) v)) (Ioo 0 t) :=
    ((hI a u hu).sub (hI a _ continuous_const)).const_mul C
  simp only [hL]
  rw [← integral_sub (hI k u hu) (hI k _ continuous_const), ← integral_sub (hI l u hu) (hI l _ continuous_const),
    ← integral_const_mul, ← integral_const_mul, ← integral_sub (hSub k _) (hSub l _)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  have hlag : 0 < t - v := sub_pos.mpr hv.2
  unfold heatFlow dividendHeatStripSource
  dsimp only [L, Pi.sub_apply]
  simp only [heatTailExtension_of_pos _ _ _ hlag]
  have hs (a : ℝ) : heatGaussianTail (-a) (-u v) (t - v) (-x) -
      heatGaussianTail (-a) 0 (t - v) (-x) =
        ∫ y in Ioc 0 (u v), Real.exp (a * y) * heatGaussian (t - v) (x - y) :=
    (integral_exp_mul_heatKernel_strip hlag (hu₀ v hv.1) a x).symm
  have he :
      (∫ y : ℝ, heatGaussian (t - v) (x - y) *
        (Ioc 0 (u v)).indicator (fun y ↦ Real.exp v * heatSourceWeight p y) y) =
      ∫ y in Ioc 0 (u v), heatGaussian (t - v) (x - y) * (Real.exp v * heatSourceWeight p y) := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ Ioc (0 : ℝ) (u v)
    · simp only [indicator_of_mem hy]
    · simp only [indicator_of_notMem hy, mul_zero]
  rw [he]
  have hA (a C : ℝ) : IntegrableOn
      (fun y ↦ (C * Real.exp v) * (Real.exp (a * y) * heatGaussian (t - v) (x - y))) (Ioc 0 (u v)) :=
    ((integrable_exp_mul_heatKernel hlag a x).const_mul _).integrableOn
  have hsource : (∫ y in Ioc 0 (u v),
        heatGaussian (t - v) (x - y) * (Real.exp v * heatSourceWeight p y)) =
      (cashSourceAmplitude p * Real.exp v) *
          (∫ y in Ioc 0 (u v), Real.exp (k * y) * heatGaussian (t - v) (x - y)) -
        (stockSourceAmplitude p * Real.exp v) *
          (∫ y in Ioc 0 (u v), Real.exp (l * y) * heatGaussian (t - v) (x - y)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hA k _) (hA l _)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y _
    simp only [heatSourceWeight_eq_exponentials, k, l, neg_sub]
    ring
  rw [hsource, ← hs, ← hs]
  ring

/-- The normalized premium gap is continuous in maturity through expiry
at every positive stock price. -/
theorem continuousOn_premiumHeatGap (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    {stock : ℝ} (hstock : 0 < stock) :
    ContinuousOn (heatPriceGap p (premiumPut p b) stock) (Ici 0) := by
  let x := heatSpot p stock
  let u := normalizedBoundaryGap p b
  have hEq := premiumPut_satisfiesDividendMildHeat p hb
  have hx : stockAtHeatCoordinate p x = stock := stockAtHeatCoordinate_heatSpot p hstock
  have hInit : ContinuousOn (fun t ↦ if 0 < t then
      heatFlow t ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) x
      else (Ioi (0 : ℝ)).indicator (initialHeatProfile p) x) (Ici 0) :=
    (continuousOn_initialEvolution p).comp
      (continuous_id.prodMk (continuous_const (y := x))).continuousOn
      (show MapsTo (fun t : ℝ ↦ (t, x)) (Ici 0) (Ici 0 ×ˢ univ) from fun _ ht ↦ ⟨ht, mem_univ _⟩)
  refine (hInit.sub
    (continuousOn_heatStripEvolution p (continuous_normalizedGap p hb) (fun v _ ↦
      normalizedBoundaryGap_nonneg p hb v) x)).congr ?_
  intro t ht
  simp only [Pi.sub_apply]
  rcases (show 0 ≤ t from ht).eq_or_lt with he | ht'
  · subst t
    simp only [lt_irrefl, ite_false, Ioo_self, setIntegral_empty, sub_zero]
    have h := hEq.1 x
    dsimp only at h
    rw [hx] at h
    exact h
  · rw [ite_eq_left ht']
    have h := hEq.2 t ht' x
    dsimp only at h
    rw [hx] at h
    exact h

private theorem integrable_normalized_initialGap (p : Parameters) :
    Integrable ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) := by
  rw [integrable_indicator_iff measurableSet_Ioi]
  apply ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul (initialHeatBound p)).mono'
  · exact ((continuousOn_initialHeatProfile p).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with y hy
    rw [Real.norm_of_nonneg (initialHeatProfile_nonneg p y), neg_one_mul]
    exact initialHeatProfile_le p hy.le

private theorem iteratedDeriv_dividendStrip_bound (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t in atTop,
      ‖iteratedDeriv n (fun t ↦
        ((∫ s in Ioo (0 : ℝ) t, heatFlow (t - s)
          (dividendHeatStripSource p (normalizedBoundaryGap p b) s) x) : ℂ)) t‖ ≤ C * Real.exp t ∧
      DifferentiableAt ℝ (iteratedDeriv n (fun t ↦
        ((∫ s in Ioo (0 : ℝ) t, heatFlow (t - s)
          (dividendHeatStripSource p (normalizedBoundaryGap p b) s) x) : ℂ))) t := by
  let u := normalizedBoundaryGap p b
  have hum : Measurable u := (normalizedBoundaryGap_antitone p hb).measurable
  have hS : Measurable (Function.uncurry (dividendHeatStripSource p u)) := by
    have hm := (measurable_heatPremiumSource p hum).sub
      (measurable_heatPremiumSource p (u := fun _ ↦ 0) measurable_const)
    convert hm using 1
    ext q
    exact (heatPremiumSource_sub p (normalizedBoundaryGap_nonneg p hb q.1) q.2).symm
  have huU (s : ℝ) : u s ≤ u 0 := by
    rcases le_or_gt 0 s with hs | hs
    · exact normalizedBoundaryGap_antitone p hb hs
    · simp [u, normalizedBoundaryGap, not_lt.mpr hs.le]
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) (u 0))).exists_bound_of_continuousOn
    (heatSourceWeight_continuous p).continuousOn
  let M := max 0 C
  let d := x / 2
  have hd : 0 < d := half_pos hx
  refine iteratedDeriv_sourceHeatFlow_bound (normalizedBoundaryGap_nonneg p hb 0) (le_max_left 0 C)
    hS ?_ ?_ hd ?_ n
  · intro s _ y hy
    exact indicator_of_notMem (s := Ioc (0 : ℝ) (u s))
      (fun hy' ↦ hy ⟨hy'.1.le, hy'.2.trans (huU s)⟩) _
  · intro s y
    by_cases hy : y ∈ Ioc 0 (u s)
    · rw [dividendHeatStripSource, indicator_of_mem hy, norm_mul,
        Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm M]
      exact mul_le_mul_of_nonneg_left
        ((hC y ⟨hy.1.le, hy.2.trans (huU s)⟩).trans (le_max_right _ _)) (Real.exp_nonneg _)
    · rw [dividendHeatStripSource, indicator_of_notMem hy, norm_zero]
      exact mul_nonneg (le_max_left _ _) (Real.exp_nonneg _)
  · filter_upwards [(normalizedBoundaryGap_tendsto p hb).eventually_lt tendsto_const_nhds hd] with s hs y hy
    have hmem : y ∈ Ioc 0 (u s) := by
      by_contra hnot
      exact hy (indicator_of_notMem hnot _)
    have hsep : d ≤ x - y := by dsimp [d] at *; linarith [hmem.2]
    exact hsep.trans (le_abs_self _)

/-- The time derivatives of the premium gap grow at most exponentially on
the continuation tail at every fixed spot above the perpetual level. -/
theorem premiumHeatGap_tail_derivative_bound (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {stock : ℝ} (hs : perpetualBoundary p < stock)
    (hA : AnalyticOnNhd ℝ (premiumPut p b stock) (continuationMaturities b stock)) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t in atTop,
      ‖iteratedDeriv n (heatPriceGap p (premiumPut p b) stock) t‖ ≤ C * Real.exp t := by
  let x := heatSpot p stock
  let f (t : ℝ) := (heatFlow t ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) x : ℂ)
  let g (t : ℝ) := ((∫ s in Ioo (0 : ℝ) t, heatFlow (t - s)
    (dividendHeatStripSource p (normalizedBoundaryGap p b) s) x) : ℂ)
  let P := heatPriceGap p (premiumPut p b) stock
  have he := premiumPut_satisfiesDividendMildHeat p hb
  have hx : stockAtHeatCoordinate p x = stock :=
    stockAtHeatCoordinate_heatSpot p ((perpetualBoundary_pos p).trans hs)
  choose A hA₀ hAb using iteratedDeriv_heatFlow_bound (integrable_normalized_initialGap p) x
  choose B hB₀ hBb using iteratedDeriv_dividendStrip_bound p hb (heatSpot_pos p hs)
  have hf (m : ℕ) : ∀ᶠ t in atTop, DifferentiableAt ℝ (iteratedDeriv m f) t :=
    (eventually_ge_atTop (2 : ℝ)).mono fun t ht ↦ (hAb m t ht).2
  have hg (m : ℕ) : ∀ᶠ t in atTop, DifferentiableAt ℝ (iteratedDeriv m g) t :=
    (hBb m).mono fun _ h ↦ h.2
  have hLinear := eventually_iteratedDeriv_sub_mul (1 : ℂ) hf hg n
  let a := (heatTimeScale p)⁻¹
  have htime : Tendsto (fun t : ℝ ↦ a * t) atTop atTop :=
    tendsto_id.const_mul_atTop (inv_pos.mpr (heatTimeScale_pos p))
  have hAnalytic : ∀ᶠ t in atTop, AnalyticAt ℝ P t := by
    filter_upwards [htime.eventually (eventually_mem_continuationMaturities hb hs)] with t ht
    have hτ : AnalyticAt ℝ (fun v : ℝ ↦ a * v) t := by fun_prop
    exact analyticAt_rexp.fun_mul (analyticAt_const.fun_sub
      (analyticAt_const.fun_mul ((hA _ ht).comp hτ)))
  refine ⟨A n + B n, add_nonneg (hA₀ n) (hB₀ n), ?_⟩
  filter_upwards [hLinear, eventually_ge_atTop (2 : ℝ), hBb n, hAnalytic] with t hL ht hG hPa
  have hNear : (fun s ↦ (P s : ℂ)) =ᶠ[𝓝 t] fun s ↦ f s - (1 : ℂ) * g s := by
    filter_upwards [(show ∀ᶠ s : ℝ in 𝓝 t, 0 < s from Ioi_mem_nhds (by linarith))] with s hs'
    have h := he.2 s hs' x
    dsimp only at h
    rw [hx] at h
    simpa only [P, f, g, Complex.ofReal_sub, ← integral_complex_ofReal, one_mul] using congrArg Complex.ofReal h
  change ‖iteratedDeriv n P t‖ ≤ _
  rw [← Complex.norm_real, ← iteratedDeriv_ofReal_at hPa, hNear.iteratedDeriv_eq n, hL, one_mul]
  have hE : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr (by linarith)
  exact (norm_sub_le _ _).trans <| (add_le_add
    ((hAb n t ht).1.trans (le_mul_of_one_le_right (hA₀ n) hE)) hG.1).trans_eq (by ring)

/-- Nonnegativity of the price gap gives a uniform exponential envelope,
using the explicit perpetual price on the positive half-line. -/
theorem premiumHeatGap_envelope_of_nonneg (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hnonneg : ∀ t ≥ 0, ∀ y > 0,
      0 ≤ heatPriceGap p (premiumPut p b) (stockAtHeatCoordinate p y) t) :
    ∀ t ≥ 0, ∀ y > 0,
      |heatPriceGap p (premiumPut p b) (stockAtHeatCoordinate p y) t| ≤ initialHeatBound p * Real.exp t := by
  intro t ht y hy
  let stock := stockAtHeatCoordinate p y
  have hstock : 0 < stock := stockAtHeatCoordinate_pos p y
  have ha := inv_pos.mpr (heatTimeScale_pos p)
  have hP : 0 ≤ premiumPut p b stock ((heatTimeScale p)⁻¹ * t) := by
    rcases ht.eq_or_lt with he | ht'
    · subst t
      rw [mul_zero, premiumPut_at_expiry]
      exact le_max_right _ _
    · have hτ := mul_pos ha ht'
      refine le_trans ?_ (europeanPut_le_premiumPut_at_boundary p hb hstock hτ)
      rw [europeanPut_eq_heatIntegral p hstock hτ]
      exact mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun z ↦
        mul_nonneg (le_max_right _ _) (heatGaussian_nonneg _ _))
  have hFactor : 0 ≤ heatPriceFactor p stock :=
    div_nonneg (Real.exp_nonneg _) (div_nonneg (perpetualExerciseSource_pos p).le (heatTimeScale_pos p).le)
  rw [abs_of_nonneg (hnonneg t ht y hy), heatPriceGap, ← heatPerpetualProfile]
  calc
    _ ≤ Real.exp t * heatPerpetualProfile p y :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hFactor hP)) (Real.exp_nonneg _)
    _ ≤ initialHeatBound p * Real.exp t := by
      rw [heatPerpetualProfile_of_nonneg p hy.le, mul_comm (initialHeatBound p) (Real.exp t)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (initialHeatBound_pos p).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.le))) (Real.exp_nonneg _)

end AmericanPut.Dividends
