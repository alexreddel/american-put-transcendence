import AmericanPut.Analysis.LeftMovingHeatBoundary
import AmericanPut.Dividends.PremiumVelocity
import AmericanPut.Dividends.HeatHinge

/-! # Heat comparison for the dividend premium -/

namespace AmericanPut.Dividends

open Analysis Filter MeasureTheory Set
open scoped Topology

/-- Intrinsic payoff before taking the positive part, in heat coordinates. -/
noncomputable def heatIntrinsic (p : Parameters) (t x : ℝ) : ℝ :=
  Real.exp t * (heatPriceFactor p (stockAtHeatCoordinate p x) *
    (p.strike - stockAtHeatCoordinate p x))

theorem heatIntrinsic_eq_modes (p : Parameters) (t x : ℝ) :
    heatIntrinsic p t x =
      (p.strike / initialHeatScale p) * Real.exp (t + (-heatDrift p) * x) -
        (perpetualBoundary p / initialHeatScale p) *
          Real.exp (t + (heatLengthScale p - heatDrift p) * x) := by
  unfold heatIntrinsic
  rw [heatPriceFactor, heatSpot_stockAtHeatCoordinate, stockAtHeatCoordinate,
    Real.exp_add, Real.exp_add, show (heatLengthScale p - heatDrift p) * x =
      (-heatDrift p) * x + heatLengthScale p * x by ring, Real.exp_add]
  unfold initialHeatScale
  ring

theorem cashCoeff_mul (p : Parameters) :
    (p.strike / initialHeatScale p) * (1 - heatDrift p ^ 2) = cashSourceAmplitude p := by
  rw [← rate_div_heatTimeScale]
  unfold initialHeatScale cashSourceAmplitude
  field_simp [(heatTimeScale_pos p).ne', (perpetualExerciseSource_pos p).ne']

theorem stockCoeff_mul (p : Parameters) :
    (perpetualBoundary p / initialHeatScale p) * (1 - (heatDrift p - heatLengthScale p) ^ 2) =
      stockSourceAmplitude p := by
  rw [show (heatDrift p - heatLengthScale p) ^ 2 = (heatLengthScale p - heatDrift p) ^ 2 by ring,
    ← dividend_div_heatTimeScale]
  unfold initialHeatScale stockSourceAmplitude
  field_simp [(heatTimeScale_pos p).ne', (perpetualExerciseSource_pos p).ne']

private noncomputable def premiumMode (z c : ℝ) (u : ℝ → ℝ) (t x : ℝ) : ℝ :=
  heatTailExtension z (-c) t (-x) + (1 - z ^ 2) * heatTailPotential z (-u) t (-x)

private noncomputable def reflectedMode (z c : ℝ) (u : ℝ → ℝ) (t x : ℝ) : ℝ :=
  heatTailExtension (-z) c t x + (1 - z ^ 2) * heatTailPotential (-z) u t x

private theorem premiumMode_add_reflected (z c : ℝ) {u : ℝ → ℝ} (hu : Continuous u)
    {t x : ℝ} (ht : 0 < t) :
    premiumMode z c u t x + reflectedMode z c u t x = Real.exp (t + (-z) * x) := by
  have h₁ := heatGaussianTail_add_reflected ht z (-c) (-x)
  have h₂ := heatTailPotential_add_reflected_mul z hu.neg ht.le (-x)
  simp only [neg_neg] at h₁ h₂
  unfold premiumMode reflectedMode
  rw [heatTailExtension_of_pos _ _ _ ht, heatTailExtension_of_pos _ _ _ ht,
    show (-z) * x = z * -x by ring]
  linear_combination h₁ + h₂

private theorem normalizedPremiumPrice_eq_modes_of_boundary_pos (p : Parameters) {b : ℝ → ℝ}
    (hb : ∀ t > 0, 0 < b t) (hu : Measurable (normalizedBoundaryGap p b))
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    normalizedPremiumPrice p b t x =
      (p.strike / initialHeatScale p) *
        premiumMode (heatDrift p) (heatSpot p p.strike) (normalizedBoundaryGap p b) t x -
      (perpetualBoundary p / initialHeatScale p) *
        premiumMode (heatDrift p - heatLengthScale p) (heatSpot p p.strike)
          (normalizedBoundaryGap p b) t x := by
  unfold normalizedPremiumPrice
  rw [premiumPut_eq_heatPotential_of_boundary_pos p hb ht x,
    ← dividendTailPotential_eq_heatFlow p hu ht x,
    heatFlow_expiryPayoff_eq p ht x]
  unfold dividendTailPotential premiumMode
  rw [heatTailExtension_of_pos _ _ _ ht, heatTailExtension_of_pos _ _ _ ht,
    ← cashCoeff_mul p, ← stockCoeff_mul p]
  ring

private theorem normalizedPremiumPrice_eq_modes (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    normalizedPremiumPrice p b t x =
      (p.strike / initialHeatScale p) *
        premiumMode (heatDrift p) (heatSpot p p.strike) (normalizedBoundaryGap p b) t x -
      (perpetualBoundary p / initialHeatScale p) *
        premiumMode (heatDrift p - heatLengthScale p) (heatSpot p p.strike)
          (normalizedBoundaryGap p b) t x :=
  normalizedPremiumPrice_eq_modes_of_boundary_pos p (fun t ht ↦ (hb.interior t ht).1)
    (continuous_normalizedGap p hb).measurable ht x

private theorem normalizedPremiumPrice_sub_intrinsic (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    normalizedPremiumPrice p b t x - heatIntrinsic p t x =
      (perpetualBoundary p / initialHeatScale p) *
        reflectedMode (heatDrift p - heatLengthScale p) (heatSpot p p.strike)
          (normalizedBoundaryGap p b) t x -
      (p.strike / initialHeatScale p) *
        reflectedMode (heatDrift p) (heatSpot p p.strike) (normalizedBoundaryGap p b) t x := by
  have hc := premiumMode_add_reflected (heatDrift p) (heatSpot p p.strike)
    (continuous_normalizedGap p hb) (x := x) ht
  have hs := premiumMode_add_reflected (heatDrift p - heatLengthScale p) (heatSpot p p.strike)
    (continuous_normalizedGap p hb) (x := x) ht
  rw [normalizedPremiumPrice_eq_modes p hb ht x, heatIntrinsic_eq_modes,
    show t + (heatLengthScale p - heatDrift p) * x = t + (-(heatDrift p - heatLengthScale p)) * x by ring]
  linear_combination (p.strike / initialHeatScale p) * hc -
    (perpetualBoundary p / initialHeatScale p) * hs

private theorem localHeatEquation_heatTailPotential_of_separated (z : ℝ) {c : ℝ → ℝ}
    (hc : Measurable c) (hB : ∀ T ≥ 0, ∃ C, ∀ s ∈ Icc 0 T, |c s| ≤ C)
    {t x : ℝ} (ht : 0 < t) (hx : ∃ d > 0, ∀ᶠ s in 𝓝 t, x + d ≤ c s) :
    LocalHeatEquation (heatTailPotential z c) t x := by
  refine ⟨?_, ?_⟩
  · obtain ⟨d, hd, hdsep⟩ := hx
    filter_upwards [Iio_mem_nhds (show x < x + d / 2 by linarith)] with y hy
    have hysep : ∃ e > 0, ∀ᶠ s in 𝓝 t, y + e ≤ c s := by
      refine ⟨d / 2, half_pos hd, hdsep.mono (fun s hs ↦ ?_)⟩
      exact (show y + d / 2 ≤ x + d by linarith [mem_Iio.mp hy]).trans hs
    obtain ⟨_, _, h, _⟩ := hasDerivAt_heatTailPotential_heat_explicit_of_separated z hc hB ht hysep
    exact h.differentiableAt
  · obtain ⟨A, h⟩ := hasDerivAt_heatTailPotential_heat_explicit_of_separated z hc hB ht hx
    exact ⟨A, _, h⟩

/-- A locally separated exercise cutoff gives the continuation PDE without
assuming continuity of the cutoff at all maturities. -/
theorem normalizedPremiumPrice_localHeat_of_separated (p : Parameters) {b : ℝ → ℝ}
    (hb : ∀ t > 0, 0 < b t) (hu : Measurable (normalizedBoundaryGap p b))
    (hB : ∀ T ≥ 0, ∃ C, ∀ s ∈ Icc 0 T, |normalizedBoundaryGap p b s| ≤ C)
    {t x : ℝ} (ht : 0 < t)
    (hx : ∃ d > 0, ∀ᶠ s in 𝓝 t, normalizedBoundaryGap p b s + d ≤ x) :
    LocalHeatEquation (normalizedPremiumPrice p b) t x := by
  have hB' : ∀ T ≥ 0, ∃ C, ∀ s ∈ Icc 0 T, |(-normalizedBoundaryGap p b) s| ≤ C := by
    intro T hT
    obtain ⟨C, hC⟩ := hB T hT
    exact ⟨C, fun s hs ↦ by simpa only [Pi.neg_apply, abs_neg] using hC s hs⟩
  obtain ⟨d, hd, hsep⟩ := hx
  have hx' : ∃ d > 0, ∀ᶠ s in 𝓝 t, -x + d ≤ (-normalizedBoundaryGap p b) s := by
    refine ⟨d, hd, hsep.mono fun s hs ↦ ?_⟩
    change -x + d ≤ -normalizedBoundaryGap p b s
    linarith only [hs]
  have hmode (z : ℝ) :
      LocalHeatEquation (premiumMode z (heatSpot p p.strike) (normalizedBoundaryGap p b)) t x :=
    (heatTail_localHeatEquation z (-heatSpot p p.strike) ht (x := -x)).reflect.add
      ((localHeatEquation_heatTailPotential_of_separated z hu.neg hB' ht hx').reflect.const_mul
        (1 - z ^ 2))
  refine (((hmode (heatDrift p)).const_mul (p.strike / initialHeatScale p)).sub
    ((hmode (heatDrift p - heatLengthScale p)).const_mul
      (perpetualBoundary p / initialHeatScale p))).congr ?_ ?_
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    exact normalizedPremiumPrice_eq_modes_of_boundary_pos p hb hu hs x
  · exact Eventually.of_forall (normalizedPremiumPrice_eq_modes_of_boundary_pos p hb hu ht)

/-- In continuation the normalized premium satisfies the homogeneous heat equation. -/
theorem normalizedPremiumPrice_localHeat (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (ht : 0 < t)
    (hx : normalizedBoundaryGap p b t < x) :
    LocalHeatEquation (normalizedPremiumPrice p b) t x := by
  have hmode (z : ℝ) :
      LocalHeatEquation (premiumMode z (heatSpot p p.strike) (normalizedBoundaryGap p b)) t x := by
    have h₁ := (heatTail_localHeatEquation z (-heatSpot p p.strike) ht (x := -x)).reflect
    have h₂ := (heatTailPotential_localHeatEquation z (continuous_normalizedGap p hb).neg
      ht (neg_lt_neg hx)).reflect
    exact h₁.add (h₂.const_mul (1 - z ^ 2))
  refine (((hmode (heatDrift p)).const_mul (p.strike / initialHeatScale p)).sub
    ((hmode (heatDrift p - heatLengthScale p)).const_mul
      (perpetualBoundary p / initialHeatScale p))).congr ?_ ?_
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    exact normalizedPremiumPrice_eq_modes p hb hs x
  · exact Eventually.of_forall (normalizedPremiumPrice_eq_modes p hb ht)

/-- Below the exercise level the normalized premium minus intrinsic value
satisfies the homogeneous heat equation. -/
theorem premiumExcess_localHeat_of_exercise (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (ht : 0 < t)
    (hx : x < normalizedBoundaryGap p b t) :
    LocalHeatEquation (fun t x ↦ normalizedPremiumPrice p b t x - heatIntrinsic p t x) t x := by
  have hmode (z : ℝ) :
      LocalHeatEquation (reflectedMode z (heatSpot p p.strike) (normalizedBoundaryGap p b)) t x :=
    (heatTail_localHeatEquation (-z) _ ht).add
      ((heatTailPotential_localHeatEquation (-z) (continuous_normalizedGap p hb) ht hx).const_mul
        (1 - z ^ 2))
  refine (((hmode (heatDrift p - heatLengthScale p)).const_mul
    (perpetualBoundary p / initialHeatScale p)).sub
    ((hmode (heatDrift p)).const_mul (p.strike / initialHeatScale p))).congr ?_ ?_
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    exact normalizedPremiumPrice_sub_intrinsic p hb hs x
  · exact Eventually.of_forall (normalizedPremiumPrice_sub_intrinsic p hb ht)

private theorem continuousOn_dividendTailPotential (p : Parameters) {u : ℝ → ℝ}
    (hu : Continuous u) :
    ContinuousOn (fun z : ℝ × ℝ ↦ dividendTailPotential p u z.1 z.2) (Ici 0 ×ˢ univ) := by
  have h (k : ℝ) := (continuousOn_heatTailPotential k hu.neg).comp
    (continuous_fst.prodMk continuous_snd.neg).continuousOn
    (show MapsTo (fun z : ℝ × ℝ ↦ (z.1, -z.2)) (Ici 0 ×ˢ univ) (Ici 0 ×ˢ univ) from
      fun z hz ↦ ⟨hz.1, mem_univ _⟩)
  exact ((h _).const_mul _).sub ((h _).const_mul _)

private theorem continuous_cutoffInitialHeat (p : Parameters) :
    Continuous ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) := by
  have h := (continuousOn_initialHeatProfile p).comp_continuous
    (continuous_const.max continuous_id) (fun y ↦ le_max_left 0 y)
  exact h.congr (fun y ↦ (initialGap_eq_max p y).symm)

@[simp] theorem normalizedPremiumPrice_zero (p : Parameters) (b : ℝ → ℝ) (x : ℝ) :
    normalizedPremiumPrice p b 0 x = heatExpiryPayoff p x := by
  rw [normalizedPremiumPrice, Real.exp_zero, one_mul, mul_zero, premiumPut_at_expiry,
    heatPriceFactor, heatSpot_stockAtHeatCoordinate, heatExpiryPayoff]
  unfold initialHeatScale
  ring

/-- The normalized premium is jointly continuous, including at expiry. -/
theorem continuousOn_normalizedPremiumPrice (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) :
    ContinuousOn (fun z : ℝ × ℝ ↦ normalizedPremiumPrice p b z.1 z.2) (Ici 0 ×ˢ univ) := by
  have hpay : Continuous (heatExpiryPayoff p) := by unfold heatExpiryPayoff stockAtHeatCoordinate; fun_prop
  have hp : Continuous (heatPerpetualProfile p) := by
    refine ((continuous_cutoffInitialHeat p).add hpay).congr ?_
    intro y
    simp only [Pi.add_apply]
    rw [← heatPerpetualProfile_sub_heatExpiryPayoff]
    ring
  have hp' : Continuous (fun z : ℝ × ℝ ↦ Real.exp z.1 * heatPerpetualProfile p z.2) :=
    (Real.continuous_exp.comp continuous_fst).mul (hp.comp continuous_snd)
  refine (((hp'.continuousOn.sub (continuousOn_initialEvolution p)).sub
    (continuousOn_dividendTailPotential p (u := fun _ ↦ 0) continuous_const)).add
    (continuousOn_dividendTailPotential p (continuous_normalizedGap p hb))).congr ?_
  rintro ⟨t, x⟩ ht
  simp only [Pi.add_apply, Pi.sub_apply]
  rcases (show 0 ≤ t from ht.1).eq_or_lt with he | ht'
  · subst t
    simp [dividendTailPotential, heatTailPotential, heatPerpetualProfile_sub_heatExpiryPayoff]
    rw [← heatPerpetualProfile_sub_heatExpiryPayoff]
    ring
  · rw [ite_eq_left ht', perpetualPut_eq_heatPotential p ht' x,
      dividendTailPotential_eq_heatFlow p measurable_const ht' x,
      dividendTailPotential_eq_heatFlow p (continuous_normalizedGap p hb).measurable ht' x,
      normalizedPremiumPrice, premiumPut_eq_heatPotential p hb ht' x]
    linarith only [heatFlow_perpetual_sub_expiry p ht' x]

private theorem premiumHeatGap_eq_sub (p : Parameters) (b : ℝ → ℝ) (t x : ℝ) :
    premiumHeatGap p b x t = Real.exp t * heatPerpetualProfile p x -
      normalizedPremiumPrice p b t x := by
  unfold premiumHeatGap heatPriceGap heatPerpetualProfile normalizedPremiumPrice
  ring

/-- The normalized premium gap is uniformly bounded in space on each finite
maturity slab. -/
theorem premiumHeatGap_bounded (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ M ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ x, ‖premiumHeatGap p b x t‖ ≤ M := by
  let u := normalizedBoundaryGap p b
  let f := (Ioi (0 : ℝ)).indicator (initialHeatProfile p)
  let g := dividendHeatStripSource p u
  have hm : SatisfiesDividendMildHeat p u f (premiumHeatGap p b) :=
    premiumPut_satisfiesDividendMildHeat p hb
  have hfm := (continuous_cutoffInitialHeat p).measurable
  have hB := (initialHeatBound_pos p).le
  have hf (x : ℝ) : 0 ≤ f x ∧ f x ≤ initialHeatBound p := by
    change 0 ≤ (Ioi 0).indicator (initialHeatProfile p) x ∧
      (Ioi 0).indicator (initialHeatProfile p) x ≤ initialHeatBound p
    rw [initialGap_eq_max]
    exact ⟨initialHeatProfile_nonneg p _, (initialHeatProfile_le p (le_max_left 0 x)).trans
      (mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left 0 x))))⟩
  obtain ⟨C, hC, hg⟩ := dividendHeatStripSource_bounded p (T := T)
    (fun _ ht ↦ ⟨normalizedBoundaryGap_nonneg p hb _, normalizedBoundaryGap_antitone p hb ht⟩)
    (fun _ _ _ hy ↦ heatSourceWeight_nonneg_on_strip p hb hy)
  have hgm := measurable_dividendHeatStripSource p (continuous_normalizedGap p hb).measurable
  refine ⟨initialHeatBound p + T * C, add_nonneg hB (mul_nonneg hT hC), ?_⟩
  intro t ht x
  rcases ht.1.eq_or_lt with he | ht₀
  · subst t
    rw [hm.1, Real.norm_of_nonneg (hf x).1]
    exact (hf x).2.trans (le_add_of_nonneg_right (mul_nonneg hT hC))
  · rw [hm.2 t ht₀ x]
    have hsource : ‖∫ s in Ioo 0 t, heatFlow (t - s) (g s) x‖ ≤ t * C := by
      have hk : IntegrableOn (fun _ : ℝ ↦ C) (Ioo (0 : ℝ) t) :=
        integrableOn_const measure_Ioo_lt_top.ne
      refine (norm_integral_le_of_norm_le hk ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
        have hsg := hg s ⟨hs.1, hs.2.trans_le ht.2⟩
        have hsm : Measurable (g s) := hgm.comp
          (show Measurable (fun y : ℝ ↦ (s, y)) by fun_prop)
        rw [Real.norm_of_nonneg (heatFlow_nonneg_of_nonneg (fun y ↦ (hsg y).1) _ _)]
        refine heatFlow_le_of_le_const hsm (sub_pos.mpr hs.2) (fun y ↦ (hsg y).1)
          (fun y ↦ (hsg y).2.trans ?_) x
        exact indicator_le_self' (fun _ _ ↦ hC) y
      · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht₀.le, sub_zero]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hsource.trans
      (mul_le_mul_of_nonneg_right ht.2 hC)))
    rw [Real.norm_of_nonneg (heatFlow_nonneg_of_nonneg (fun y ↦ (hf y).1) _ _)]
    exact heatFlow_le_of_le_const hfm ht₀ (fun y ↦ (hf y).1) (fun y ↦ (hf y).2) x

private theorem heatIntrinsic_zero_eq_payoff_of_le_strike (p : Parameters) {x : ℝ}
    (hx : stockAtHeatCoordinate p x ≤ p.strike) : heatIntrinsic p 0 x = heatExpiryPayoff p x := by
  unfold heatIntrinsic heatExpiryPayoff
  rw [Real.exp_zero, one_mul, heatPriceFactor, heatSpot_stockAtHeatCoordinate,
    max_eq_left (sub_nonneg.mpr hx)]
  unfold initialHeatScale
  ring

private theorem stockAtHeatCoordinate_strictMono (p : Parameters) :
    StrictMono (stockAtHeatCoordinate p) := by
  intro y z hyz
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hyz (heatLengthScale_pos p)))
    (perpetualBoundary_pos p)

private theorem stockAtHeatCoordinate_boundary (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) :
    stockAtHeatCoordinate p (normalizedBoundaryGap p b t) = b ((heatTimeScale p)⁻¹ * t) := by
  rw [normalizedBoundaryGap, ite_eq_left ht,
    stockAtHeatCoordinate_heatSpot p (hb.interior _ (mul_pos (inv_pos.mpr (heatTimeScale_pos p)) ht)).1]

theorem continuous_heatIntrinsic (p : Parameters) :
    Continuous (fun z : ℝ × ℝ ↦ heatIntrinsic p z.1 z.2) := by
  simp_rw [heatIntrinsic_eq_modes]
  fun_prop

private theorem continuous_heatPerpetualProfile (p : Parameters) : Continuous (heatPerpetualProfile p) := by
  have hpay : Continuous (heatExpiryPayoff p) := by unfold heatExpiryPayoff stockAtHeatCoordinate; fun_prop
  refine ((continuous_cutoffInitialHeat p).add hpay).congr ?_
  intro x
  simp only [Pi.add_apply]
  rw [← heatPerpetualProfile_sub_heatExpiryPayoff]
  ring

private theorem perpetualExcess_bounded (p : Parameters) (b : ℝ → ℝ)
    {x : ℝ} (hx : x ≤ normalizedBoundaryGap p b 0) :
    ‖heatPerpetualProfile p x - heatIntrinsic p 0 x‖ ≤ initialHeatBound p := by
  have hxK := hx.trans (normalizedBoundaryGap_zero_le_heatSpot_strike p b)
  have hs := ((stockAtHeatCoordinate_strictMono p).monotone hxK).trans_eq
    (stockAtHeatCoordinate_heatSpot p p.strike_pos)
  rw [heatIntrinsic_zero_eq_payoff_of_le_strike p hs, heatPerpetualProfile_sub_heatExpiryPayoff,
    initialGap_eq_max, Real.norm_of_nonneg (initialHeatProfile_nonneg p _)]
  exact (initialHeatProfile_le p (le_max_left 0 x)).trans
    (mul_le_of_le_one_right (initialHeatBound_pos p).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left 0 x))))

private theorem premiumExcess_eq (p : Parameters) (b : ℝ → ℝ) (t x : ℝ) :
    normalizedPremiumPrice p b t x - heatIntrinsic p t x =
      Real.exp t * (heatPerpetualProfile p x - heatIntrinsic p 0 x) - premiumHeatGap p b x t := by
  have hmul : heatIntrinsic p t x = Real.exp t * heatIntrinsic p 0 x := by simp [heatIntrinsic]
  rw [premiumHeatGap_eq_sub, hmul]
  ring

private theorem premiumExcess_growth (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x ≤ normalizedBoundaryGap p b t,
      ‖normalizedPremiumPrice p b t x - heatIntrinsic p t x‖ ≤ C * Real.exp (-x) := by
  let a := normalizedBoundaryGap p b
  obtain ⟨M, hM, hMbound⟩ := premiumHeatGap_bounded p hb hT
  let D := initialHeatBound p
  have hD : 0 ≤ D := (initialHeatBound_pos p).le
  let B := Real.exp T * D + M
  have hB : 0 ≤ B := add_nonneg (mul_nonneg (Real.exp_nonneg _) hD) hM
  refine ⟨B * Real.exp (a 0), fun t ht x hx ↦ ?_⟩
  have hxa : x ≤ a 0 := hx.trans (normalizedBoundaryGap_antitone p hb ht.1)
  have hTerm : ‖Real.exp t * (heatPerpetualProfile p x - heatIntrinsic p 0 x)‖ ≤ Real.exp T * D := by
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul (Real.exp_le_exp.mpr ht.2) (perpetualExcess_bounded p b hxa) (norm_nonneg _) (Real.exp_nonneg _)
  have hDiff := (norm_sub_le _ _).trans (add_le_add hTerm (hMbound t ht x))
  calc
    _ ≤ B := by
      rw [premiumExcess_eq]
      exact hDiff
    _ ≤ B * Real.exp (a 0 - x) := le_mul_of_one_le_right hB (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hxa))
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]

set_option maxHeartbeats 800000 in
/-- Value matching forces the full exercise-side equality in heat coordinates. -/
theorem normalizedPremiumPrice_eq_intrinsic (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hcontact : ∀ t > 0, premiumPut p b (b t) t = p.strike - b t)
    {t x : ℝ} (ht : 0 ≤ t) (hx : x ≤ normalizedBoundaryGap p b t) :
    normalizedPremiumPrice p b t x = heatIntrinsic p t x := by
  let a := normalizedBoundaryGap p b
  let U (z : ℝ × ℝ) := normalizedPremiumPrice p b z.1 z.2 - heatIntrinsic p z.1 z.2
  let S := {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.2 ≤ a z.1}
  have hU : ContinuousOn U S :=
    ((continuousOn_normalizedPremiumPrice p hb).sub (continuous_heatIntrinsic p).continuousOn).mono
      (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)
  have hinit (x : ℝ) (hx : x ≤ a 0) : U (0, x) = 0 := by
    have hxK := hx.trans (normalizedBoundaryGap_zero_le_heatSpot_strike p b)
    have hs := ((stockAtHeatCoordinate_strictMono p).monotone hxK).trans_eq
      (stockAtHeatCoordinate_heatSpot p p.strike_pos)
    unfold U
    rw [normalizedPremiumPrice_zero, heatIntrinsic_zero_eq_payoff_of_le_strike p hs, sub_self]
  have hedge (t : ℝ) (ht : 0 ≤ t) : U (t, a t) = 0 := by
    rcases ht.eq_or_lt with he | ht'
    · subst t
      exact hinit _ le_rfl
    · unfold U normalizedPremiumPrice heatIntrinsic
      rw [stockAtHeatCoordinate_boundary p hb ht',
        hcontact _ (mul_pos (inv_pos.mpr (heatTimeScale_pos p)) ht'), sub_self]
  have hheat (s : ℝ) (hs : 0 < s) (y : ℝ) (hy : y < a s) :
      LocalHeatEquation (fun t x ↦ U (t, x)) s y :=
    premiumExcess_localHeat_of_exercise p hb hs hy
  have ha : ContinuousOn a (Ici 0) := (continuous_normalizedGap p hb).continuousOn
  have haM (s : ℝ) (hs : 0 ≤ s) : a s ≤ a 0 := normalizedBoundaryGap_antitone p hb hs
  have hUle := heat_nonpos_of_moving_left_boundary ha haM hU
    (fun x hx ↦ (hinit x hx).le) (fun t ht ↦ (hedge t ht.1).le)
    (fun T hT ↦ by
      obtain ⟨C, hC⟩ := premiumExcess_growth p hb hT
      exact ⟨C, fun t ht x hx ↦ (le_abs_self _).trans (hC t ht x hx)⟩)
    (fun t ht x hx ↦ (hheat t ht x hx).2) ht le_rfl hx
  have hUge := heat_nonpos_of_moving_left_boundary (u := -U) ha haM hU.neg
    (fun x hx ↦ by simp [hinit x hx]) (fun t ht ↦ by simp [hedge t ht.1])
    (fun T hT ↦ by
      obtain ⟨C, hC⟩ := premiumExcess_growth p hb hT
      exact ⟨C, fun t ht x hx ↦ (neg_le_abs _).trans (hC t ht x hx)⟩)
    (fun t ht x hx ↦ by
      simpa only [neg_one_mul, Pi.neg_apply] using ((hheat t ht x hx).const_mul (-1)).2)
    ht le_rfl hx
  exact sub_eq_zero.mp (le_antisymm hUle (neg_nonpos.mp hUge))

/-- Value matching and the premium formula give the exercise-region payoff. -/
theorem premiumPut_eq_payoff_of_le_boundary (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hcontact : ∀ t > 0, premiumPut p b (b t) t = p.strike - b t)
    {stock t : ℝ} (hstock : 0 < stock) (ht : 0 < t) (hs : stock ≤ b t) :
    premiumPut p b stock t = p.strike - stock := by
  let T := heatTimeScale p * t
  let x := heatSpot p stock
  have hT : 0 < T := mul_pos (heatTimeScale_pos p) ht
  have htT : (heatTimeScale p)⁻¹ * T = t := by
    unfold T
    rw [← mul_assoc, inv_mul_cancel₀ (heatTimeScale_pos p).ne', one_mul]
  have hxS : stockAtHeatCoordinate p x = stock := stockAtHeatCoordinate_heatSpot p hstock
  have hx : x ≤ normalizedBoundaryGap p b T := by
    apply (stockAtHeatCoordinate_strictMono p).le_iff_le.mp
    rwa [hxS, stockAtHeatCoordinate_boundary p hb hT, htT]
  have h := normalizedPremiumPrice_eq_intrinsic p hb hcontact hT.le hx
  unfold normalizedPremiumPrice heatIntrinsic at h
  rw [hxS, htT] at h
  have hf : 0 < heatPriceFactor p stock := div_pos (Real.exp_pos _)
    (div_pos (perpetualExerciseSource_pos p) (heatTimeScale_pos p))
  exact mul_left_cancel₀ hf.ne' (mul_left_cancel₀ (Real.exp_pos T).ne' h)

private theorem exponential_localHeat (t x : ℝ) :
    LocalHeatEquation (fun s y ↦ Real.exp (s - y)) t x := by
  have hspace y : HasDerivAt (fun x ↦ Real.exp (t - x)) (-Real.exp (t - y)) y := by
    simpa only [id_eq, mul_neg, mul_one] using (((hasDerivAt_id y).const_sub t).exp)
  refine ⟨Eventually.of_forall fun y ↦ (hspace y).differentiableAt,
    -Real.exp (t - x), Real.exp (t - x), ?_, hspace x, ?_⟩
  · simpa only [id_eq, mul_one] using (((hasDerivAt_id t).sub_const x).exp)
  · rw [show deriv (fun y ↦ Real.exp (t - y)) = fun y ↦ -Real.exp (t - y) from
      funext fun y ↦ (hspace y).deriv]
    simpa only [neg_neg, Pi.neg_def] using (hspace x).neg

private theorem perpetualEvolution_localHeat (p : Parameters) {t x : ℝ} (hx : 0 < x) :
    LocalHeatEquation (fun s y ↦ Real.exp s * heatPerpetualProfile p y) t x := by
  refine ((exponential_localHeat t x).const_mul (initialHeatBound p)).congr ?_ ?_
  · apply Eventually.of_forall
    intro s
    change Real.exp s * heatPerpetualProfile p x = initialHeatBound p * Real.exp (s - x)
    rw [heatPerpetualProfile_of_nonneg p hx.le, Real.exp_sub]
    rw [div_eq_mul_inv, ← Real.exp_neg]
    ring
  · filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [heatPerpetualProfile_of_nonneg p (mem_Ioi.mp hy).le, Real.exp_sub]
    rw [div_eq_mul_inv, ← Real.exp_neg]
    ring

set_option maxHeartbeats 800000 in
/-- The perpetual put bounds the premium price when the premium matches
intrinsic value at the exercise boundary. -/
theorem premiumPut_le_perpetual_of_contact (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hcontact : ∀ t > 0, premiumPut p b (b t) t = p.strike - b t)
    {stock t : ℝ} (hstock : 0 < stock) (ht : 0 ≤ t) :
    premiumPut p b stock t ≤ perpetualPut p stock := by
  let a := normalizedBoundaryGap p b
  let T := heatTimeScale p * t
  let x := heatSpot p stock
  let U (z : ℝ × ℝ) := normalizedPremiumPrice p b z.1 z.2 - Real.exp z.1 * heatPerpetualProfile p z.2
  have hT := mul_nonneg (heatTimeScale_pos p).le ht
  have htT : (heatTimeScale p)⁻¹ * T = t := by
    unfold T
    rw [← mul_assoc, inv_mul_cancel₀ (heatTimeScale_pos p).ne', one_mul]
  have hxS : stockAtHeatCoordinate p x = stock := stockAtHeatCoordinate_heatSpot p hstock
  have hneg (s y : ℝ) : U (s, y) = -premiumHeatGap p b y s := by
    rw [premiumHeatGap_eq_sub]
    unfold U
    ring
  have hex (s y : ℝ) (hs : 0 ≤ s) (hy : y ≤ a s) : U (s, y) ≤ 0 := by
    change normalizedPremiumPrice p b s y - Real.exp s * heatPerpetualProfile p y ≤ 0
    rw [normalizedPremiumPrice_eq_intrinsic p hb hcontact hs hy]
    unfold heatIntrinsic heatPerpetualProfile
    have hf : 0 ≤ heatPriceFactor p (stockAtHeatCoordinate p y) :=
      (div_pos (Real.exp_pos _)
        (div_pos (perpetualExerciseSource_pos p) (heatTimeScale_pos p))).le
    have hq := (le_max_left (p.strike - stockAtHeatCoordinate p y) 0).trans
      (payoff_le_perpetualPut p (stockAtHeatCoordinate_pos p y))
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hf) (Real.exp_nonneg _))
  have hUle : U (T, x) ≤ 0 := by
    rcases le_or_gt x (a T) with hx | hx
    · exact hex T x hT hx
    · have hp : Continuous (fun z : ℝ × ℝ ↦ Real.exp z.1 * heatPerpetualProfile p z.2) :=
        (Real.continuous_exp.comp continuous_fst).mul ((continuous_heatPerpetualProfile p).comp continuous_snd)
      have hUc : ContinuousOn U (movingHeatDomain a) :=
        ((continuousOn_normalizedPremiumPrice p hb).sub hp.continuousOn).mono
          (fun z hz ↦ ⟨hz.1, mem_univ _⟩)
      have hheat (s y : ℝ) (hs : 0 < s) (hy : a s < y) :
          LocalHeatEquation (fun t x ↦ U (t, x)) s y :=
        (normalizedPremiumPrice_localHeat p hb hs hy).sub
          (perpetualEvolution_localHeat p ((normalizedBoundaryGap_nonneg p hb s).trans_lt hy))
      refine heat_nonpos_of_moving_boundary (continuous_normalizedGap p hb).continuousOn
        (fun _ _ ↦ normalizedBoundaryGap_nonneg p hb _) hUc ?_ (fun s hs ↦ hex s (a s) hs le_rfl)
        ?_ (fun s hs y hy ↦ (hheat s y hs hy).2) hT hx.le
      · intro y _
        have hm := (premiumPut_satisfiesDividendMildHeat p hb).1 y
        rw [hneg]
        change premiumHeatGap p b y 0 = _ at hm
        rw [hm]
        exact neg_nonpos.mpr (indicator_nonneg (fun z _ ↦ initialHeatProfile_nonneg p z) y)
      · intro T hT
        obtain ⟨M, hM, hMbound⟩ := premiumHeatGap_bounded p hb hT
        refine ⟨M, fun s hs y hy ↦ ?_⟩
        rw [hneg]
        exact (neg_le_abs _).trans ((hMbound s hs y).trans
          (le_mul_of_one_le_right hM (Real.one_le_exp_iff.mpr
            ((normalizedBoundaryGap_nonneg p hb s).trans hy))))
  unfold U normalizedPremiumPrice heatPerpetualProfile at hUle
  rw [hxS, htT] at hUle
  have hf : 0 < heatPriceFactor p stock := div_pos (Real.exp_pos _)
    (div_pos (perpetualExerciseSource_pos p) (heatTimeScale_pos p))
  exact (mul_le_mul_iff_of_pos_left hf).mp
    ((mul_le_mul_iff_of_pos_left (Real.exp_pos T)).mp (sub_nonpos.mp hUle))

end AmericanPut.Dividends
