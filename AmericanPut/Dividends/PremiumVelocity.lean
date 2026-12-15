import AmericanPut.Analysis.PremiumBoundaryLipschitz
import AmericanPut.Dividends.ExerciseCarry
import AmericanPut.Dividends.ExpiryVelocity
import AmericanPut.Dividends.StieltjesVelocity

/-! # Time derivative of the normalized dividend premium -/

namespace AmericanPut.Dividends

open Analysis Filter MeasureTheory Set
open scoped Topology

/-- The finite-maturity premium in heat coordinates. -/
noncomputable def normalizedPremiumPrice (p : Parameters) (b : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp t * (heatPriceFactor p (stockAtHeatCoordinate p x) *
    premiumPut p b (stockAtHeatCoordinate p x) ((heatTimeScale p)⁻¹ * t))

/-- The Gaussian potential of the weighted movement of the exercise level. -/
noncomputable def premiumStieltjesVelocity (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (t x : ℝ) : ℝ :=
  let u := normalizedBoundaryGap p b
  ∫ r in Ioc 0 t, Real.exp r * heatSourceWeight p (u r) * heatGaussian (t - r) (x - u r)
    ∂dividendCutoffMeasure (normalizedBoundaryGap_antitone p hb) (continuous_normalizedGap p hb)

/-- Away from the exercise level, the normalized price derivative consists
of the price, the two expiry contributions, and the weighted wall velocity. -/
theorem hasDerivAt_normalizedPremiumPrice (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (ht : 0 < t) (hx : x ≠ normalizedBoundaryGap p b t) :
    HasDerivAt (fun s ↦ normalizedPremiumPrice p b s x)
      (normalizedPremiumPrice p b t x +
        expiryPayoffJump p * heatGaussian t (x - heatSpot p p.strike) +
        (expirySourceEvolution p (normalizedBoundaryGap p b 0) t x -
          expirySourceEvolution p (heatSpot p p.strike) t x) -
        premiumStieltjesVelocity p hb t x) t := by
  let u := normalizedBoundaryGap p b
  have hu := continuous_normalizedGap p hb
  have hp := hasDerivAt_heatFlow_expiryPayoff p ht x
  have hvel := hasDerivAt_dividendTailPotential_of_ne p (normalizedBoundaryGap_antitone p hb) hu ht hx
  have he (s : ℝ) (hs : 0 < s) : normalizedPremiumPrice p b s x =
      heatFlow s (heatExpiryPayoff p) x + dividendTailPotential p u s x := by
    unfold normalizedPremiumPrice
    rw [premiumPut_eq_heatPotential p hb hs x, dividendTailPotential_eq_heatFlow p hu.measurable hs x]
  have hnear : (fun s ↦ normalizedPremiumPrice p b s x) =ᶠ[𝓝 t]
      fun s ↦ heatFlow s (heatExpiryPayoff p) x + dividendTailPotential p u s x := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact he s hs
  refine ((hp.add hvel).congr_of_eventuallyEq hnear).congr_deriv ?_
  rw [he t ht]
  unfold expirySourceEvolution premiumStieltjesVelocity
  ring

/-- Below the exercise level the derivative of the normalized payoff is the
payoff itself. Cancelling it leaves the Stieltjes equation. -/
theorem premiumStieltjesVelocity_eq_expiry_of_exercise (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hexercise : ∀ stock > 0, ∀ t > 0, stock ≤ b t → premiumPut p b stock t = p.strike - stock)
    {t x : ℝ} (ht : 0 < t) (hx : x < normalizedBoundaryGap p b t) :
    premiumStieltjesVelocity p hb t x =
      expiryPayoffJump p * heatGaussian t (x - heatSpot p p.strike) +
        (expirySourceEvolution p (normalizedBoundaryGap p b 0) t x -
          expirySourceEvolution p (heatSpot p p.strike) t x) := by
  let u := normalizedBoundaryGap p b
  let a := (heatTimeScale p)⁻¹
  let S := stockAtHeatCoordinate p x
  let C := heatPriceFactor p S * (p.strike - S)
  have ha : 0 < a := inv_pos.mpr (heatTimeScale_pos p)
  have hu : Continuous u := continuous_normalizedGap p hb
  have hmono : Monotone (stockAtHeatCoordinate p) := by
    intro y z hyz
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyz (heatLengthScale_pos p).le))
      (perpetualBoundary_pos p).le
  have hvalue : (fun s ↦ normalizedPremiumPrice p b s x) =ᶠ[𝓝 t]
      fun s ↦ Real.exp s * C := by
    filter_upwards [Ioi_mem_nhds ht, continuousAt_const.eventually_lt hu.continuousAt hx] with s hs hs'
    have hs₁ : 0 < a * s := mul_pos ha hs
    have hu₁ : stockAtHeatCoordinate p (u s) = b (a * s) := by
      rw [show u s = heatSpot p (b (a * s)) from ite_eq_left (mem_Ioi.mp hs),
        stockAtHeatCoordinate_heatSpot p (hb.interior _ hs₁).1]
    have hS : S ≤ b (a * s) := (hmono hs'.le).trans_eq hu₁
    change Real.exp s * (heatPriceFactor p S * premiumPut p b S (a * s)) = Real.exp s * C
    rw [hexercise S (stockAtHeatCoordinate_pos p x) (a * s) hs₁ hS]
  have hpayoff := ((Real.hasDerivAt_exp t).mul_const C).congr_of_eventuallyEq hvalue
  have h := (hasDerivAt_normalizedPremiumPrice p hb ht hx.ne).unique hpayoff
  rw [hvalue.eq_of_nhds] at h
  linarith only [h]

theorem normalizedBoundaryGap_zero_le_heatSpot_strike (p : Parameters) (b : ℝ → ℝ) :
    normalizedBoundaryGap p b 0 ≤ heatSpot p p.strike := by
  have hlimit : expiryBoundaryLimit p ≤ p.strike := by
    unfold expiryBoundaryLimit
    split
    · exact le_rfl
    · rename_i h
      have hq : 0 < p.dividend := p.rate_pos.trans (lt_of_not_ge h)
      exact (div_le_iff₀ hq).mpr (by
        rw [mul_comm p.strike p.dividend]
        exact mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge h)) p.strike_pos.le)
  rw [normalizedBoundaryGap, ite_eq_right (lt_irrefl (0 : ℝ)), heatSpot, heatSpot]
  exact div_le_div_of_nonneg_right (Real.log_le_log
    (div_pos (expiryBoundaryLimit_pos p) (perpetualBoundary_pos p))
    (div_le_div_of_nonneg_right hlimit (perpetualBoundary_pos p).le)) (heatLengthScale_pos p).le

/-- The exercise-side velocity is the strike impulse minus the initial
source on the strip between the expiry boundary and the strike. -/
theorem premiumStieltjesVelocity_eq_expiryStrip_of_exercise (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hexercise : ∀ stock > 0, ∀ t > 0, stock ≤ b t → premiumPut p b stock t = p.strike - stock)
    {t x : ℝ} (ht : 0 < t) (hx : x < normalizedBoundaryGap p b t) :
    premiumStieltjesVelocity p hb t x =
      expiryPayoffJump p * heatGaussian t (x - heatSpot p p.strike) -
        ∫ y in Ioc (normalizedBoundaryGap p b 0) (heatSpot p p.strike),
          heatSourceWeight p y * heatGaussian t (x - y) := by
  have hi := expirySourceEvolution_sub_eq_integral p ht (normalizedBoundaryGap_zero_le_heatSpot_strike p b) x
  have hv := premiumStieltjesVelocity_eq_expiry_of_exercise p hb hexercise ht hx
  linear_combination hv - hi

private theorem norm_heatGaussian_sub_le {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) (a b : ℝ) :
    ‖heatGaussian t a - heatGaussian t b‖ ≤
      ((Real.sqrt (4 * Real.pi))⁻¹ / ε) * ‖a - b‖ := by
  exact (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := heatGaussian t) (fun z _ ↦ (hasDerivAt_heatGaussian_space t z).differentiableAt)
    (fun z _ ↦ (Real.norm_eq_abs _).trans_le ((abs_deriv_heatGaussian_le (hε.trans_le ht) z).trans
      (div_le_div_of_nonneg_left (by positivity) hε ht))) (mem_univ b) (mem_univ a)

/-- The exercise-side Stieltjes potential is uniformly Lipschitz in the
observation point on every positive maturity tail. -/
theorem premiumStieltjesVelocity_lipschitz_of_exercise (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hexercise : ∀ stock > 0, ∀ t > 0, stock ≤ b t → premiumPut p b stock t = p.strike - stock)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L ≥ (0 : ℝ), ∀ t ≥ ε, ∀ x y, x < normalizedBoundaryGap p b t →
      y < normalizedBoundaryGap p b t → ‖premiumStieltjesVelocity p hb t x -
        premiumStieltjesVelocity p hb t y‖ ≤ L * ‖x - y‖ := by
  let a := normalizedBoundaryGap p b 0
  let c := heatSpot p p.strike
  let I := Ioc a c
  let K := (Real.sqrt (4 * Real.pi))⁻¹ / ε
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc a c)).exists_bound_of_continuousOn
    (heatSourceWeight_continuous p).continuousOn
  let B := max 0 C
  have hB : 0 ≤ B := le_max_left _ _
  let L := |expiryPayoffJump p| * K + (volume.real I) * (B * K)
  refine ⟨L, add_nonneg (mul_nonneg (abs_nonneg _) hK)
    (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hB hK)), ?_⟩
  intro t ht x y hx hy
  have ht₀ := hε.trans_le ht
  rw [premiumStieltjesVelocity_eq_expiryStrip_of_exercise p hb hexercise ht₀ hx,
    premiumStieltjesVelocity_eq_expiryStrip_of_exercise p hb hexercise ht₀ hy]
  let F (x v : ℝ) := heatSourceWeight p v * heatGaussian t (x - v)
  let J := expiryPayoffJump p
  have hi (x : ℝ) : IntegrableOn (F x) I := by
    have h : Continuous (F x) := (heatSourceWeight_continuous p).mul
      (by unfold heatGaussian; fun_prop)
    exact h.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change ‖(J * heatGaussian t (x - c) - ∫ v in I, F x v) -
    (J * heatGaussian t (y - c) - ∫ v in I, F y v)‖ ≤ _
  rw [show ∀ f g i j : ℝ, (f - i) - (g - j) = (f - g) - (i - j) by intros; ring,
    ← mul_sub, ← integral_sub (hi x) (hi y)]
  refine (norm_sub_le _ _).trans ?_
  have hPt (v : ℝ) : ‖heatGaussian t (x - v) - heatGaussian t (y - v)‖ ≤ K * ‖x - y‖ := by
    simpa only [K, sub_sub_sub_cancel_right] using norm_heatGaussian_sub_le hε ht (x - v) (y - v)
  have hbnd : ‖∫ v in I, F x v - F y v‖ ≤ volume.real I * ((B * K) * ‖x - y‖) := by
    let C₁ := (B * K) * ‖x - y‖
    have hInt : IntegrableOn (fun _ : ℝ ↦ C₁) I :=
      integrableOn_const (ne_of_lt measure_Ioc_lt_top)
    refine (norm_integral_le_of_norm_le hInt ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := c))] with v hv
      dsimp only [F]
      rw [← mul_sub, norm_mul]
      exact (mul_le_mul ((hC v (Ioc_subset_Icc_self hv)).trans (le_max_right _ _))
        (hPt v) (norm_nonneg _) hB).trans_eq (by unfold C₁; ring)
    · rw [setIntegral_const, smul_eq_mul]
  rw [norm_mul, Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hPt c) (abs_nonneg _)) hbnd).trans_eq
    (by unfold J L; ring)

/-- The exercise-side Stieltjes equation upgrades a half-Hölder modulus on a
positive maturity tail to a Lipschitz modulus on the same tail. -/
theorem normalizedBoundaryGap_lipschitz_of_halfHolder (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hexercise : ∀ stock > 0, ∀ t > 0, stock ≤ b t → premiumPut p b stock t = p.strike - stock)
    {ε H : ℝ} (hε : 0 < ε) (hH : 0 ≤ H)
    (hHolder : ∀ s ≥ ε, ∀ t ≥ s,
      normalizedBoundaryGap p b s - normalizedBoundaryGap p b t ≤ H * Real.sqrt (t - s)) :
    ∃ C ≥ (0 : ℝ), ∀ s ≥ ε, ∀ t ≥ s,
      normalizedBoundaryGap p b s - normalizedBoundaryGap p b t ≤ C * (t - s) := by
  let u := normalizedBoundaryGap p b
  let c := -u
  let w (r : ℝ) := Real.exp r * heatSourceWeight p (u r)
  let G (t x : ℝ) := premiumStieltjesVelocity p hb t (-x)
  have hu := continuous_normalizedGap p hb
  have hmono := normalizedBoundaryGap_antitone p hb
  have hcontact (t : ℝ) (ht : 0 < t) : premiumPut p b (b t) t = p.strike - b t :=
    hexercise (b t) (hb.interior t ht).1 t ht le_rfl
  have hpos {t y : ℝ} (ht : 0 < t) (hy : y ≤ u t) : 0 < heatSourceWeight p y :=
    heatSourceWeight_pos_below_boundary_of_premium_contact p hb hcontact ht hy
  obtain ⟨y, hy, hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) (u ε))).exists_isMinOn
    ⟨0, le_rfl, normalizedBoundaryGap_nonneg p hb ε⟩ (heatSourceWeight_continuous p).continuousOn
  let W := heatSourceWeight p y
  have hW : 0 < W := hpos hε hy.2
  have hweight (r : ℝ) (hr : ε ≤ r) : W ≤ w r := by
    have hr₀ := hε.trans_le hr
    exact (hmin ⟨normalizedBoundaryGap_nonneg p hb r, hmono hr⟩).trans
      (le_mul_of_one_le_left (hpos hr₀ le_rfl).le (Real.one_le_exp_iff.mpr hr₀.le))
  obtain ⟨L, hL, hLip⟩ := premiumStieltjesVelocity_lipschitz_of_exercise p hb hexercise hε
  have hHolder' (s : ℝ) (hs : ε ≤ s) (t : ℝ) (ht : s ≤ t) :
      c t - c s ≤ H * Real.sqrt (t - s) := by
    change -u t - -u s ≤ _
    rw [neg_sub_neg]
    exact hHolder s hs t ht
  have hG (t : ℝ) (ht : ε ≤ t) (x : ℝ) (hx : c t < x) (y : ℝ) (hxy : x ≤ y) :
      G t x - G t y ≤ L * (y - x) := by
    have hx' : -x < u t := by simpa only [c, Pi.neg_apply, neg_neg] using neg_lt_neg hx
    have hy' : -y < u t := (neg_le_neg hxy).trans_lt hx'
    have h := hLip t ht (-x) (-y) hx' hy'
    rw [neg_sub_neg, Real.norm_eq_abs (y - x), abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    exact (le_abs_self _).trans h
  have hId (t : ℝ) (ht : ε ≤ t) (x : ℝ) (hx : c t < x) :
      let μ := (continuousStieltjes c hmono.neg hu.neg).measure
      IntegrableOn (fun r ↦ w r * heatGaussian (t - r) (x - c r)) (Ioc 0 t) μ ∧
        (∫ r in Ioc 0 t, w r * heatGaussian (t - r) (x - c r) ∂μ) = G t x := by
    let μ := (continuousStieltjes c hmono.neg hu.neg).measure
    let F (z r : ℝ) := Real.exp (r + z * u r) * heatGaussian (t - r) (x - c r)
    have hx' : -x < u t := by simpa only [c, Pi.neg_apply, neg_neg] using neg_lt_neg hx
    have hi (z : ℝ) : IntegrableOn (F z) (Ioc 0 t) μ := by
      have h := integrableOn_heatTailStieltjesKernel (c := c) hmono.neg hu.neg (-1) z
        (t := t) (x := -x) (by simpa only [c, Pi.neg_apply, neg_one_mul, neg_neg] using hx')
      simpa only [F, μ, c, Pi.neg_apply, neg_one_mul, neg_neg, sub_neg_eq_add,
        show ∀ r, -x - u r = -(x + u r) by intro r; ring, heatGaussian_neg] using h
    have hwF : (fun r ↦ w r * heatGaussian (t - r) (x - c r)) =
        fun r ↦ cashSourceAmplitude p * F (-heatDrift p) r -
          stockSourceAmplitude p * F (heatLengthScale p - heatDrift p) r := by
      funext r
      dsimp only [w, F]
      rw [heatSourceWeight_eq_exponentials, Real.exp_add, Real.exp_add, neg_sub]
      ring
    constructor
    · rw [hwF]
      exact ((hi _).const_mul _).sub ((hi _).const_mul _)
    · change (∫ r in Ioc 0 t, w r * heatGaussian (t - r) (x - c r) ∂μ) =
        premiumStieltjesVelocity p hb t (-x)
      unfold premiumStieltjesVelocity
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      dsimp only [w, c, Pi.neg_apply]
      rw [show -x - u r = -(x - -u r) by ring, heatGaussian_neg]
  obtain ⟨C, hC₀, hC⟩ := stieltjesCutoff_sub_le_of_halfHolder hmono.neg hu.neg hε hH hW hL
    hHolder' (fun r hr ↦ mul_nonneg (Real.exp_nonneg _) (hpos hr le_rfl).le) hweight hG hId
  refine ⟨C, hC₀, fun s hs t ht ↦ ?_⟩
  have h := hC s hs t ht
  change -u t - -u s ≤ _ at h
  rwa [neg_sub_neg] at h

end AmericanPut.Dividends
