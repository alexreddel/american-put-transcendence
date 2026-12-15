import AmericanPut.Analysis.PremiumBoundaryDensity
import AmericanPut.Analysis.StefanRegularTraceContinuity
import AmericanPut.Dividends.PremiumVelocity

/-! # Real velocity profile for the dividend exercise boundary -/

namespace AmericanPut.Dividends

open Analysis Filter MeasureTheory Set
open scoped NNReal Topology

/-- The free evolution of the expiry impulse and the initial exercise strip,
with the time exponential removed from the normalized premium velocity. -/
noncomputable def dividendStefanFree (p : Parameters) (b : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (-t) * (expiryPayoffJump p * heatGaussian t (x - heatSpot p p.strike) +
    (expirySourceEvolution p (normalizedBoundaryGap p b 0) t x -
      expirySourceEvolution p (heatSpot p p.strike) t x))

/-- Weighted Lebesgue density of the moving exercise level, with negative
sign for a decreasing boundary. -/
noncomputable def dividendStefanDensity (p : Parameters) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  heatSourceWeight p (normalizedBoundaryGap p b t) * deriv (normalizedBoundaryGap p b) t

/-- The bounded normalized premium velocity in the moving frame. -/
noncomputable def dividendStefanProfile (p : Parameters) (b : ℝ → ℝ) (t y : ℝ) : ℝ :=
  let u := normalizedBoundaryGap p b
  stefanProfileWithFree t (fun y ↦ dividendStefanFree p b t (u t + y))
    (fun h ↦ u t - u (t - h)) (fun h ↦ dividendStefanDensity p b (t - h)) y

theorem dividendStefanFree_eq_expiryStrip (p : Parameters) (b : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    dividendStefanFree p b t x = Real.exp (-t) *
      (expiryPayoffJump p * heatGaussian t (x - heatSpot p p.strike) -
        ∫ y in Ioc (normalizedBoundaryGap p b 0) (heatSpot p p.strike),
          heatSourceWeight p y * heatGaussian t (x - y)) := by
  have hi := expirySourceEvolution_sub_eq_integral p ht
    (normalizedBoundaryGap_zero_le_heatSpot_strike p b) x
  unfold dividendStefanFree
  rw [← hi]
  ring

/-- In calendar time the source of the weighted velocity is its density on
the graph of the moving boundary. -/
theorem dividendStefanProfile_eq_calendar (p : Parameters) (b : ℝ → ℝ) (t y : ℝ) :
    dividendStefanProfile p b t y =
      dividendStefanFree p b t (normalizedBoundaryGap p b t + y) +
        ∫ r in (0 : ℝ)..t, Real.exp (-(t - r)) *
          heatGaussian (t - r) (normalizedBoundaryGap p b t + y - normalizedBoundaryGap p b r) *
          dividendStefanDensity p b r := by
  let u := normalizedBoundaryGap p b
  let F (r : ℝ) := Real.exp (-(t - r)) * heatGaussian (t - r) (u t + y - u r) * dividendStefanDensity p b r
  have hF : (∫ h in (0 : ℝ)..t, F (t - h)) = ∫ r in (0 : ℝ)..t, F r := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have he (h : ℝ) : stefanSource 1 (fun h ↦ u t - u (t - h))
      (fun h ↦ dividendStefanDensity p b (t - h)) y h = F (t - h) := by
    simp only [F, stefanSource, stefanGaussian, sub_self, zero_mul, add_zero, sub_sub_cancel, neg_one_mul]
    rw [show y + (u t - u (t - h)) = u t + y - u (t - h) by ring]
  have hI : (∫ h in (0 : ℝ)..t, stefanSource 1 (fun h ↦ u t - u (t - h))
      (fun h ↦ dividendStefanDensity p b (t - h)) y h) = ∫ r in (0 : ℝ)..t, F r := by
    simpa only [he] using hF
  exact congrArg (dividendStefanFree p b t (u t + y) + ·) hI

private noncomputable def expiryTailSpaceDerivative (z c t x : ℝ) : ℝ :=
  -(z * heatGaussianTail z (-c) t (-x) + Real.exp (z * -c) * heatGaussian t (-x - -c))

private noncomputable def expirySourceSpaceDerivative (p : Parameters) (c t x : ℝ) : ℝ :=
  cashSourceAmplitude p * expiryTailSpaceDerivative (heatDrift p) c t x -
    stockSourceAmplitude p * expiryTailSpaceDerivative (heatDrift p - heatLengthScale p) c t x

noncomputable def dividendStefanFreeDx (p : Parameters) (b : ℝ → ℝ) (t x : ℝ) : ℝ :=
  let c := heatSpot p p.strike
  Real.exp (-t) * (expiryPayoffJump p * (-((x - c) / (2 * t)) * heatGaussian t (x - c)) +
    (expirySourceSpaceDerivative p (normalizedBoundaryGap p b 0) t x -
      expirySourceSpaceDerivative p c t x))

private theorem hasDerivAt_expiryTailSpace (z c : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun x ↦ heatGaussianTail z (-c) t (-x)) (expiryTailSpaceDerivative z c t x) x := by
  have h := (hasDerivAt_heatGaussianTail_space ht z (-c) (-x)).comp x (hasDerivAt_id x).neg
  simpa only [expiryTailSpaceDerivative, Function.comp_def, id_eq, neg_mul, mul_one, mul_neg] using h

private theorem hasDerivAt_expirySourceSpace (p : Parameters) (c : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (expirySourceEvolution p c t) (expirySourceSpaceDerivative p c t x) x :=
  ((hasDerivAt_expiryTailSpace (heatDrift p) c ht x).const_mul _).sub
    ((hasDerivAt_expiryTailSpace (heatDrift p - heatLengthScale p) c ht x).const_mul _)

theorem hasDerivAt_dividendStefanFree (p : Parameters) (b : ℝ → ℝ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (dividendStefanFree p b t) (dividendStefanFreeDx p b t x) x := by
  let c := heatSpot p p.strike
  have hG := (hasDerivAt_heatGaussian_space t (x - c)).comp x ((hasDerivAt_id x).sub_const c)
  have h := ((hG.const_mul (expiryPayoffJump p)).add
    ((hasDerivAt_expirySourceSpace p (normalizedBoundaryGap p b 0) ht x).sub
      (hasDerivAt_expirySourceSpace p c ht x))).const_mul (Real.exp (-t))
  change HasDerivAt (fun y ↦ Real.exp (-t) * (expiryPayoffJump p * heatGaussian t (y - c) +
    (expirySourceEvolution p (normalizedBoundaryGap p b 0) t y - expirySourceEvolution p c t y))) _ x
  simpa only [dividendStefanFree, dividendStefanFreeDx, c, Function.comp_def, id_eq, mul_one,
    Pi.add_apply, Pi.sub_apply] using h

theorem continuousAt_dividendStefanFreeDx (p : Parameters) (b : ℝ → ℝ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ dividendStefanFreeDx p b q.1 q.2) (t, x) := by
  have hCDF : Continuous normalCDF := continuous_iff_continuousAt.mpr
    fun r ↦ (hasDerivAt_normalCDF r).continuousAt
  have hTail (z c : ℝ) :
      ContinuousAt (fun q : ℝ × ℝ ↦ heatGaussianTail z (-c) q.1 (-q.2)) (t, x) := by
    have hD : Real.sqrt (2 * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    unfold heatGaussianTail
    fun_prop (disch := assumption)
  have hDx (z c : ℝ) :
      ContinuousAt (fun q : ℝ × ℝ ↦ expiryTailSpaceDerivative z c q.1 q.2) (t, x) := by
    have hG : ContinuousAt (fun q : ℝ × ℝ ↦ heatGaussian q.1 (-q.2 - -c)) (t, x) := by
      unfold heatGaussian
      fun_prop (disch := positivity)
    unfold expiryTailSpaceDerivative
    exact (((hTail z c).const_mul z).add (hG.const_mul _)).neg
  have hS (c : ℝ) :
      ContinuousAt (fun q : ℝ × ℝ ↦ expirySourceSpaceDerivative p c q.1 q.2) (t, x) :=
    ((hDx _ c).const_mul _).sub ((hDx _ c).const_mul _)
  let c := heatSpot p p.strike
  have hG : ContinuousAt (fun q : ℝ × ℝ ↦ heatGaussian q.1 (q.2 - c)) (t, x) := by
    unfold heatGaussian
    fun_prop (disch := positivity)
  have hB : ContinuousAt (fun q : ℝ × ℝ ↦ -((q.2 - c) / (2 * q.1))) (t, x) :=
    ((continuous_snd.sub continuous_const).continuousAt.div
      (continuous_const.mul continuous_fst).continuousAt (show 2 * t ≠ 0 by positivity)).neg
  unfold dividendStefanFreeDx
  exact (Real.continuous_exp.comp continuous_fst.neg).continuousAt.mul
    (((hB.mul hG).const_mul _).add ((hS _).sub (hS c)))

private theorem derivative_dividendStefanFree_shift (p : Parameters) (b : ℝ → ℝ)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    deriv (fun y ↦ dividendStefanFree p b t (x + y)) y = dividendStefanFreeDx p b t (x + y) := by
  simpa only [Function.comp_def, mul_one] using
    ((hasDerivAt_dividendStefanFree p b ht (x + y)).comp y ((hasDerivAt_id y).const_add x)).deriv

private theorem differentiable_dividendStefanFree_shift (p : Parameters) (b : ℝ → ℝ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) : Differentiable ℝ (fun y ↦ dividendStefanFree p b t (x + y)) := by
  intro y
  exact ((hasDerivAt_dividendStefanFree p b ht (x + y)).comp y ((hasDerivAt_id y).const_add x)).differentiableAt

private theorem continuousAt_deriv_dividendStefanFree_shift (p : Parameters) (b : ℝ → ℝ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) : ContinuousAt (deriv (fun y ↦ dividendStefanFree p b t (x + y))) 0 := by
  rw [funext (derivative_dividendStefanFree_shift p b ht x)]
  let m : ℝ → ℝ × ℝ := fun y ↦ (t, x + y)
  let D : ℝ × ℝ → ℝ := fun q ↦ dividendStefanFreeDx p b q.1 q.2
  change ContinuousAt (D ∘ m) 0
  have hc : Continuous m := continuous_const.prodMk (continuous_const.add continuous_id)
  exact (continuousAt_dividendStefanFreeDx p b ht (x + 0)).comp_of_eq hc.continuousAt rfl

theorem normalizedBoundaryGap_lipschitzOnWith_of_sub_le (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {ε C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s ≥ ε, ∀ t ≥ s, normalizedBoundaryGap p b s - normalizedBoundaryGap p b t ≤ C * (t - s)) :
    LipschitzOnWith ⟨C, hC⟩ (normalizedBoundaryGap p b) (Ici ε) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hm := normalizedBoundaryGap_antitone p hb
  simp only [Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (hm hxy)), abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact h x hx y hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr (hm hyx)), neg_sub, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h y hy x hyx

private theorem integral_dividendCutoffMeasure_eq_integral_density (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hLip : ∀ ε > 0, ∃ C : ℝ≥0, LipschitzOnWith C (normalizedBoundaryGap p b) (Ici ε))
    (t : ℝ) (f : ℝ → ℝ) :
    (∫ r in Ioc 0 t, f r
      ∂dividendCutoffMeasure (normalizedBoundaryGap_antitone p hb) (continuous_normalizedGap p hb)) =
      ∫ r in Ioc 0 t, f r * (-deriv (normalizedBoundaryGap p b) r) := by
  let u := normalizedBoundaryGap p b
  have hu := continuous_normalizedGap p hb
  have hm : Monotone (-u) := (normalizedBoundaryGap_antitone p hb).neg
  have hEq := continuousStieltjes_restrict_positive_eq_withDensity_deriv (c := -u) hm hu.neg
    (fun a ha z haz ↦ by
      obtain ⟨C, hC⟩ := hLip a ha
      exact (hC.neg.mono (by rw [uIcc_of_le haz]; exact Icc_subset_Ici_self)).absolutelyContinuousOnInterval)
  have hp := Measure.restrict_congr_mono (show Ioc (0 : ℝ) t ⊆ Ioi 0 from fun _ hr ↦ hr.1) hEq
  change (∫ r in Ioc 0 t, f r ∂(continuousStieltjes (-u) hm hu.neg).measure) = _
  rw [hp, setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_deriv (-u)).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f measurableSet_Ioc]
  apply integral_congr_ae
  refine Eventually.of_forall fun r ↦ ?_
  change (ENNReal.ofReal (deriv (-u) r)).toReal • f r = f r * (-deriv u r)
  have hn : 0 ≤ deriv (-u) r := hm.deriv_nonneg
  rw [ENNReal.toReal_ofReal hn, smul_eq_mul, mul_comm, deriv.neg']

set_option maxHeartbeats 1000000 in
private theorem premiumStieltjesVelocity_eq_layer (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hLip : ∀ ε > 0, ∃ C : ℝ≥0, LipschitzOnWith C (normalizedBoundaryGap p b) (Ici ε))
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    premiumStieltjesVelocity p hb t (normalizedBoundaryGap p b t + y) =
      -(Real.exp t * (∫ h in (0 : ℝ)..t, stefanSource 1
        (fun h ↦ normalizedBoundaryGap p b t - normalizedBoundaryGap p b (t - h))
        (fun h ↦ dividendStefanDensity p b (t - h)) y h)) := by
  let u := normalizedBoundaryGap p b
  let F (r : ℝ) := stefanSource 1 (fun h ↦ u t - u (t - h))
    (fun h ↦ dividendStefanDensity p b (t - h)) y (t - r)
  unfold premiumStieltjesVelocity
  rw [integral_dividendCutoffMeasure_eq_integral_density p hb hLip]
  have he : (∫ h in (0 : ℝ)..t,
        stefanSource 1 (fun h ↦ u t - u (t - h))
          (fun h ↦ dividendStefanDensity p b (t - h)) y h) =
      ∫ r in Ioc (0 : ℝ) t, F r := by
    have hF : (∫ h in (0 : ℝ)..t, F (t - h)) = ∫ r in Ioc (0 : ℝ) t, F r := by
      rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero, intervalIntegral.integral_of_le ht.le]
    simpa only [F, sub_sub_cancel] using hF
  rw [he, ← integral_const_mul, ← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  unfold F stefanSource stefanGaussian dividendStefanDensity
  simp only [sub_sub_cancel, sub_self, zero_mul, add_zero, neg_one_mul]
  have hE : Real.exp t * Real.exp (-(t - r)) = Real.exp r := by
    rw [← Real.exp_add, show t + -(t - r) = r by ring]
  have hD : y + (u t - u r) = u t + y - u r := by ring
  rw [hD]
  linear_combination
    (heatSourceWeight p (u r) * heatGaussian (t - r) (u t + y - u r) * deriv u r) * hE

theorem dividendStefanProfile_eq_zero_of_neg (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hexercise : ∀ stock > 0, ∀ t > 0, stock ≤ b t → premiumPut p b stock t = p.strike - stock)
    (hLip : ∀ ε > 0, ∃ C : ℝ≥0, LipschitzOnWith C (normalizedBoundaryGap p b) (Ici ε))
    {t y : ℝ} (ht : 0 < t) (hy : y < 0) :
    dividendStefanProfile p b t y = 0 := by
  let u := normalizedBoundaryGap p b
  have hx : u t + y < u t := by linarith
  have heq := premiumStieltjesVelocity_eq_expiry_of_exercise p hb hexercise ht hx
  rw [premiumStieltjesVelocity_eq_layer p hb hLip ht y] at heq
  unfold dividendStefanProfile stefanProfileWithFree dividendStefanFree
  have hexp : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h := congrArg (Real.exp (-t) * ·) heq
  rw [mul_neg, ← mul_assoc, hexp, one_mul] at h
  linarith only [h]

theorem dividendStefanWeight_bound (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b) :
    ∃ M ≥ 0, ∀ t, |heatSourceWeight p (normalizedBoundaryGap p b t)| ≤ M := by
  let u := normalizedBoundaryGap p b
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) (u 0))).exists_bound_of_continuousOn
    (heatSourceWeight_continuous p).continuousOn
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro t
  have ht : u t ≤ u 0 := by
    rcases le_or_gt 0 t with ht | ht
    · exact normalizedBoundaryGap_antitone p hb ht
    · simp [u, normalizedBoundaryGap, not_lt.mpr ht.le]
  exact (Real.norm_eq_abs _).symm.trans_le
    ((hM _ ⟨normalizedBoundaryGap_nonneg p hb t, ht⟩).trans (le_max_right _ _))

theorem measurable_dividendStefanDensity (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : Measurable (dividendStefanDensity p b) :=
  ((heatSourceWeight_continuous p).measurable.comp (continuous_normalizedGap p hb).measurable).mul
    (measurable_deriv _)

theorem intervalIntegrable_dividendStefanDensity (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (a c : ℝ) : IntervalIntegrable (dividendStefanDensity p b) volume a c := by
  let u := normalizedBoundaryGap p b
  have h := ((normalizedBoundaryGap_antitone p hb).neg.monotoneOn (s := uIcc a c)).intervalIntegrable_deriv.neg
  have hi : IntervalIntegrable (deriv u) volume a c := by
    change IntervalIntegrable (-deriv (-u)) volume a c at h
    rw [deriv.neg'] at h
    simpa only [Pi.neg_def, neg_neg] using h
  obtain ⟨M, _, hM⟩ := dividendStefanWeight_bound p hb
  rw [intervalIntegrable_iff] at hi ⊢
  refine (hi.norm.const_mul M).mono' (measurable_dividendStefanDensity p hb).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only [dividendStefanDensity, Pi.mul_apply]
  rw [norm_mul, Real.norm_eq_abs (heatSourceWeight p (u t))]
  exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)

theorem dividendStefanDensity_bound_on_tail (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hLip : ∀ ε > 0, ∃ C : ℝ≥0, LipschitzOnWith C (normalizedBoundaryGap p b) (Ici ε))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M ≥ 0, ∀ t ≥ ε, |dividendStefanDensity p b t| ≤ M := by
  obtain ⟨M, hM, hW⟩ := dividendStefanWeight_bound p hb
  obtain ⟨C, hC⟩ := hLip (ε / 2) (half_pos hε)
  refine ⟨M * C, mul_nonneg hM C.2, fun t ht ↦ ?_⟩
  have hN : Ici (ε / 2) ∈ 𝓝 t := Ici_mem_nhds ((half_lt_self hε).trans_le ht)
  rw [dividendStefanDensity, abs_mul, ← Real.norm_eq_abs (deriv (normalizedBoundaryGap p b) t)]
  exact mul_le_mul (hW t) (norm_deriv_le_of_lipschitzOn hN hC) (norm_nonneg _) hM

set_option maxHeartbeats 1000000 in
/-- The weighted Stefan trace gives a continuous derivative of the log
exercise level from local Lipschitz regularity and exercise payoff equality. -/
theorem normalizedBoundaryGap_contDiff_of_lipschitz (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hexercise : ∀ stock > 0, ∀ t > 0, stock ≤ b t → premiumPut p b stock t = p.strike - stock)
    (hLip : ∀ ε > 0, ∃ C : ℝ≥0, LipschitzOnWith C (normalizedBoundaryGap p b) (Ici ε)) :
    (∀ t > 0, DifferentiableAt ℝ (normalizedBoundaryGap p b) t) ∧
      ContinuousOn (deriv (normalizedBoundaryGap p b)) (Ioi 0) := by
  let a := normalizedBoundaryGap p b
  let f (t y : ℝ) := dividendStefanFree p b t (a t + y)
  have ha : Continuous a := continuous_normalizedGap p hb
  have hm := normalizedBoundaryGap_antitone p hb
  have hLocal (u v : ℝ) (hu : 0 < u) (_ : u < v) :
      ∃ C : ℝ≥0, LipschitzOnWith C a (Icc u v) := by
    obtain ⟨C, hC⟩ := hLip u hu
    exact ⟨C, hC.mono Icc_subset_Ici_self⟩
  have hf (t : ℝ) (ht : 0 < t) : Differentiable ℝ (f t) :=
    differentiable_dividendStefanFree_shift p b ht (a t)
  have hfx (t : ℝ) (ht : 0 < t) : ContinuousAt (deriv (f t)) 0 :=
    continuousAt_deriv_dividendStefanFree_shift p b ht (a t)
  have hft : ContinuousOn (fun t ↦ deriv (f t) 0) (Ioi 0) := by
    apply ContinuousOn.congr (f := fun t ↦ dividendStefanFreeDx p b t (a t))
    · intro t ht
      change ContinuousWithinAt ((fun q : ℝ × ℝ ↦ dividendStefanFreeDx p b q.1 q.2) ∘
        (fun r : ℝ ↦ (r, a r))) (Ioi 0) t
      exact ((continuousAt_dividendStefanFreeDx p b ht (a t)).comp_of_eq
        (continuous_id.prodMk ha).continuousAt rfl).continuousWithinAt
    · intro t ht
      simpa only [f, add_zero] using derivative_dividendStefanFree_shift p b ht (a t) 0
  have hgb (u v : ℝ) (hu : 0 < u) (_ : u < v) :
      ∃ M ≥ 0, ∀ r ∈ Icc u v, |dividendStefanDensity p b r| ≤ M := by
    obtain ⟨M, hM, hB⟩ := dividendStefanDensity_bound_on_tail p hb hLip hu
    exact ⟨M, hM, fun r hr ↦ hB r hr.1⟩
  obtain ⟨v, hv, hAE⟩ := exists_continuousOn_ae_density_of_stefanProfileWithFree_zero ha hm hLocal
    hf hfx hft (measurable_dividendStefanDensity p hb) (intervalIntegrable_dividendStefanDensity p hb)
    hgb (fun s hs y hy ↦ dividendStefanProfile_eq_zero_of_neg p hb hexercise hLip hs hy)
  have hω (t : ℝ) (ht : 0 < t) : heatSourceWeight p (a t) ≠ 0 :=
    (heatSourceWeight_pos_below_boundary_of_premium_contact p hb
      (fun t ht ↦ hexercise (b t) (hb.interior t ht).1 t ht le_rfl) ht le_rfl).ne'
  let d (t : ℝ) := v t / heatSourceWeight p (a t)
  have hd : ContinuousOn d (Ioi 0) := hv.div ((heatSourceWeight_continuous p).comp ha).continuousOn hω
  have hdAE : ∀ᵐ t, 0 < t → deriv a t = d t := by
    filter_upwards [hAE] with t ht ht₀
    exact (eq_div_iff (hω t ht₀)).mpr (by
      rw [mul_comm]
      exact ht ht₀)
  have hD (t : ℝ) (ht : 0 < t) : HasDerivAt a (d t) t :=
    Analysis.hasDerivAt_of_locallyLipschitz_of_ae_eq_deriv hLocal hd hdAE ht
  exact ⟨fun t ht ↦ (hD t ht).differentiableAt, hd.congr fun t ht ↦ (hD t ht).deriv⟩

theorem continuousOn_dividendStefanDensity (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hderiv : ContinuousOn (deriv (normalizedBoundaryGap p b)) (Ioi 0)) :
    ContinuousOn (dividendStefanDensity p b) (Ioi 0) :=
  ((heatSourceWeight_continuous p).comp (continuous_normalizedGap p hb)).continuousOn.mul hderiv

set_option maxHeartbeats 1000000 in
/-- The continuation-side derivative of the normalized velocity is the
negative weighted rate of motion of the exercise level. -/
theorem dividendStefanProfile_inward_trace (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hexercise : ∀ stock > 0, ∀ t > 0, stock ≤ b t → premiumPut p b stock t = p.strike - stock)
    (hLip : ∀ ε > 0, ∃ C : ℝ≥0, LipschitzOnWith C (normalizedBoundaryGap p b) (Ici ε))
    (hderiv : ContinuousOn (deriv (normalizedBoundaryGap p b)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    dividendStefanProfile p b t 0 = 0 ∧
      Tendsto (deriv (dividendStefanProfile p b t)) (𝓝[>] 0) (𝓝 (-dividendStefanDensity p b t)) ∧
      HasDerivWithinAt (dividendStefanProfile p b t) (-dividendStefanDensity p b t) (Ici 0) 0 := by
  let u := normalizedBoundaryGap p b
  let f (y : ℝ) := dividendStefanFree p b t (u t + y)
  let d (h : ℝ) := u t - u (t - h)
  let g (h : ℝ) := dividendStefanDensity p b (t - h)
  have hu := continuous_normalizedGap p hb
  obtain ⟨C, hC⟩ := hLip (t / 4) (by positivity)
  have hL (q : ℝ) (hq : q ∈ Icc (t / 4) (2 * t)) (r : ℝ) (hr : r ∈ Icc (t / 4) (2 * t)) :
      |u q - u r| ≤ (C : ℝ) * |q - r| := by
    simpa only [Real.dist_eq] using hC.dist_le_mul q hq.1 r hr.1
  obtain ⟨B, hB, hD⟩ := stefan_elapsed_shift_le_of_locallyLipschitz ht C.2
    (normalizedBoundaryGap_antitone p hb) hL 1
  have hdm : Measurable d := (continuous_const.sub (hu.comp (continuous_const.sub continuous_id))).measurable
  have hgm : Measurable g := (measurable_dividendStefanDensity p hb).comp
    (continuous_const.sub continuous_id).measurable
  have hf : Differentiable ℝ f := differentiable_dividendStefanFree_shift p b ht (u t)
  have hfc : ContinuousAt (deriv f) 0 := continuousAt_deriv_dividendStefanFree_shift p b ht (u t)
  have hgAt := (continuousOn_dividendStefanDensity p hb hderiv t ht).continuousAt (Ioi_mem_nhds ht)
  have hgc : ContinuousWithinAt g (Ici 0) 0 := by
    exact (hgAt.comp_of_eq (continuous_const.sub continuous_id).continuousAt (sub_zero t)).continuousWithinAt
  have hgi (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ t) : IntervalIntegrable (fun h ↦ |g h|) volume δ t := by
    have hi := ((intervalIntegrable_dividendStefanDensity p hb 0 (t - δ)).abs.comp_sub_left t).symm
    simpa only [g, sub_sub_cancel, sub_zero] using hi
  have ht' := stefanProfileWithFree_inward_trace ht hB hdm hgm
    (by simpa only [d, sub_self, zero_mul, add_zero] using hD) hf hfc hgc hgi
    (fun y hy ↦ dividendStefanProfile_eq_zero_of_neg p hb hexercise hLip ht hy)
  have he : dividendStefanProfile p b t = stefanProfileWithFree t f d g := rfl
  rw [he]
  simpa only [g, sub_zero] using ht'

end AmericanPut.Dividends
