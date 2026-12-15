import AmericanPut.Dividends.InitialHeat
import AmericanPut.Dividends.SlitContinuation
import Mathlib.Analysis.Complex.Liouville

/-! # The first moment in the square-root branch -/

namespace AmericanPut.Dividends

open Complex Filter MeasureTheory Metric Set
open scoped Topology

private theorem sourcePrimitive_eq (a : ℂ) (v : ℝ) :
    a * (v : ℂ) ^ 2 * cexpRemainderFactor 1 (-a * (v : ℂ)) =
      ∫ y in (0 : ℝ)..v, (1 - exp (-a * (y : ℂ))) := by
  by_cases ha : a = 0
  · simp [ha]
  have h := cexp_sub_partialSum (-a * (v : ℂ)) 1
  norm_num [Finset.sum_range_succ] at h
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous (fun y : ℝ ↦ exp (-a * (y : ℂ)))).intervalIntegrable _ _),
    integral_exp_mul_complex (neg_ne_zero.mpr ha), intervalIntegral.integral_const]
  simp only [sub_zero, real_smul, ofReal_zero, mul_zero, exp_zero, mul_one]
  field_simp [ha]
  linear_combination -h

private theorem hasDerivAt_sourcePrimitive_zero (a : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt (fun z : ℂ ↦ ∫ y in (0 : ℝ)..v, (1 - exp (-(a + z) * (y : ℂ))))
      (∫ y in (0 : ℝ)..v, (y : ℂ) * exp (-a * (y : ℂ))) 0 := by
  let F (z : ℂ) (y : ℝ) := 1 - exp (-(a + z) * (y : ℂ))
  let D (z : ℂ) (y : ℝ) := (y : ℂ) * exp (-(a + z) * (y : ℂ))
  let C := v * Real.exp ((‖a‖ + 1) * v)
  have hF (z : ℂ) : Continuous (F z) := by unfold F; fun_prop
  have hD (z : ℂ) : Continuous (D z) := by unfold D; fun_prop
  have hdiff (y : ℝ) (z : ℂ) : HasDerivAt (fun w ↦ F w y) (D z y) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ -(a + w) * (y : ℂ)) (-(y : ℂ)) z := by
      simpa using (((hasDerivAt_id z).const_add a).neg.mul_const (y : ℂ))
    simpa only [F, D, neg_mul, neg_neg, mul_comm] using (hlin.cexp.const_sub 1)
  have hbound : ∀ᵐ y ∂(volume : Measure ℝ),
      y ∈ uIoc 0 v → ∀ z ∈ ball (0 : ℂ) 1, ‖D z y‖ ≤ C := by
    apply Eventually.of_forall
    intro y hy z hz
    rw [uIoc_of_le hv] at hy
    have hz' : ‖z‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < 1).le
    have hnorm : ‖a + z‖ ≤ ‖a‖ + 1 :=
      (norm_add_le a z).trans (by linarith only [hz'])
    have hre : (-(a + z) * (y : ℂ)).re ≤ (‖a‖ + 1) * v := by
      calc
        _ ≤ ‖-(a + z) * (y : ℂ)‖ := re_le_norm _
        _ = ‖a + z‖ * y := by
          simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hy.1.le]
        _ ≤ _ := mul_le_mul hnorm hy.2 hy.1.le (by positivity)
    change ‖(y : ℂ) * exp (-(a + z) * (y : ℂ))‖ ≤ C
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hy.1.le]
    exact mul_le_mul hy.2 (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) hv
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := v) (F := F) (F' := D) (bound := fun _ ↦ C)
    (ball_mem_nhds _ zero_lt_one)
    (Eventually.of_forall fun z ↦ (hF z).aestronglyMeasurable.restrict)
    ((hF 0).intervalIntegrable 0 v) (hD 0).aestronglyMeasurable
    hbound intervalIntegrable_const (Eventually.of_forall fun y _ z _ ↦ hdiff y z)
  simpa only [F, D, add_zero] using hmain.2

private theorem hasDerivAt_continuedRemainderIntegrand_one_zero
    (u : ℝ → ℝ) (a : ℂ) (t : ℝ) (hu : 0 ≤ u t) :
    HasDerivAt (fun z ↦ continuedRemainderIntegrand u 1 a z t)
      (exp (t : ℂ) * ∫ y in (0 : ℝ)..u t, (y : ℂ) * exp (-a * (y : ℂ))) 0 := by
  have hweight : HasDerivAt (fun z : ℂ ↦ laplaceWeight (z ^ 2) t) 0 0 := by
    have hpoly := ((hasDerivAt_id (0 : ℂ)).pow 2).sub_const 1
    simpa [laplaceWeight] using (hpoly.neg.mul_const (t : ℂ)).cexp
  have h := hweight.mul (hasDerivAt_sourcePrimitive_zero a hu)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), laplaceWeight, zero_sub, neg_neg,
    one_mul, zero_mul, zero_add] at h
  convert h using 1
  ext z
  change continuedRemainderIntegrand u 1 a z t =
    laplaceWeight (z ^ 2) t * ∫ y in (0 : ℝ)..u t, (1 - exp (-(a + z) * (y : ℂ)))
  unfold continuedRemainderIntegrand
  rw [← sourcePrimitive_eq (a + z) (u t)]
  ring

private theorem differentiable_continuedRemainderIntegrand (u : ℝ → ℝ) (a : ℂ) (t : ℝ) :
    Differentiable ℂ (fun z ↦ continuedRemainderIntegrand u 1 a z t) := by
  intro z
  have hfactor : AnalyticAt ℂ (fun w ↦ cexpRemainderFactor 1 (-(a + w) * (u t : ℂ))) z :=
    ((analyticOnNhd_cexpRemainderFactor 1) _ (mem_univ _)).comp (by fun_prop)
  apply AnalyticAt.differentiableAt
  unfold continuedRemainderIntegrand laplaceWeight
  fun_prop

private theorem norm_continuedRemainderIntegrand_one_le
    {u : ℝ → ℝ} (a : ℂ) {M t : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (hu : |u t| ≤ M * Real.exp (-t)) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖continuedRemainderIntegrand u 1 a z t‖ ≤
      ((‖a‖ + 1) * M ^ 2 * Real.exp ((‖a‖ + 1) * M)) * Real.exp (-(1 / 2) * t) := by
  let A := ‖a‖ + 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have haz : ‖a + z‖ ≤ A := (norm_add_le _ _).trans (by dsimp [A]; linarith only [hz])
  have huM : |u t| ≤ M := hu.trans
    (mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)))
  have hfactor : ‖cexpRemainderFactor 1 (-(a + z) * (u t : ℂ))‖ ≤ Real.exp (A * M) :=
    (norm_cexpRemainderFactor_le _ _).trans (Real.exp_le_exp.mpr (max_le (mul_nonneg hA hM) (by
      calc
        _ ≤ ‖-(a + z) * (u t : ℂ)‖ := re_le_norm _
        _ = ‖a + z‖ * |u t| := by
          simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ _ := mul_le_mul haz huM (abs_nonneg _) hA)))
  have hpow : ‖z ^ 2‖ ≤ (1 / 2 : ℝ) := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans (by norm_num)
  have hre : -(1 / 2 : ℝ) ≤ (z ^ 2).re := by
    have h := (re_le_norm (-(z ^ 2))).trans (by simpa only [norm_neg] using hpow)
    rw [neg_re] at h
    linarith
  have htWeight : ‖laplaceWeight (z ^ 2) t‖ ≤ Real.exp ((3 / 2) * t) := by
    simp only [laplaceWeight, norm_exp, mul_re, neg_re, sub_re, one_re, ofReal_re, ofReal_im,
      mul_zero, sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht.le)
  simp only [continuedRemainderIntegrand, Nat.reduceAdd, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, mul_one, pow_one, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ Real.exp ((3 / 2) * t) * A * (M * Real.exp (-t)) ^ 2 * Real.exp (A * M) := by
      gcongr
    _ = _ := by
      change _ = A * M ^ 2 * Real.exp (A * M) * Real.exp (-(1 / 2) * t)
      rw [mul_pow, ← Real.exp_nat_mul, show (-(1 / 2) : ℝ) * t = (3 / 2) * t + 2 * -t by ring,
        Real.exp_add]
      push_cast
      ring

set_option maxHeartbeats 600000 in
private theorem hasDerivAt_continuedGapRemainder_one_zero
    {u : ℝ → ℝ} (a : ℂ) (hu : ContinuousOn u (Ici 0)) {M : ℝ}
    (hM : 0 ≤ M) (hpos : ∀ t > 0, 0 ≤ u t) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    IntegrableOn (fun t : ℝ ↦ exp (t : ℂ) * ∫ y in (0 : ℝ)..u t, (y : ℂ) * exp (-a * (y : ℂ)))
      (Ioi (0 : ℝ)) ∧
    HasDerivAt (continuedGapRemainder u 1 a)
      (∫ t in Ioi (0 : ℝ), exp (t : ℂ) * ∫ y in (0 : ℝ)..u t, (y : ℂ) * exp (-a * (y : ℂ))) 0 := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F := continuedRemainderIntegrand u 1 a
  let D (z : ℂ) (t : ℝ) := deriv (fun w ↦ F w t) z
  let J (t : ℝ) := exp (t : ℂ) * ∫ y in (0 : ℝ)..u t, (y : ℂ) * exp (-a * (y : ℂ))
  let C := (‖a‖ + 1) * M ^ 2 * Real.exp ((‖a‖ + 1) * M)
  have hcexp : Continuous (cexpRemainderFactor 1) :=
    continuousOn_univ.mp (analyticOnNhd_cexpRemainderFactor 1).continuousOn
  have hF (z : ℂ) : AEStronglyMeasurable (F z) μ := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    have huv : ContinuousOn (fun t : ℝ ↦ (u t : ℂ)) (Ioi (0 : ℝ)) :=
      Complex.continuous_ofReal.comp_continuousOn (hu.mono Ioi_subset_Ici_self)
    unfold F continuedRemainderIntegrand laplaceWeight
    fun_prop
  have hJ : AEStronglyMeasurable J μ := by
    have hcond : Continuous (fun y : ℝ ↦ (y : ℂ) * exp (-a * (y : ℂ))) := by fun_prop
    have hprim : Continuous (fun v ↦ ∫ y in (0 : ℝ)..v, (y : ℂ) * exp (-a * (y : ℂ))) :=
      intervalIntegral.continuous_primitive (fun x y ↦ hcond.intervalIntegrable x y) 0
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact (by fun_prop : Continuous (fun t : ℝ ↦ exp (t : ℂ))).continuousOn.mul
      ((hprim.comp_continuousOn hu).mono Ioi_subset_Ici_self)
  have hdiff (t : ℝ) (ht : 0 < t) : HasDerivAt (fun z ↦ F z t) (J t) 0 :=
    hasDerivAt_continuedRemainderIntegrand_one_zero u a t (hpos t ht)
  have hD0 : D 0 =ᵐ[μ] J := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact (hdiff t ht).deriv
  have hbound₁ : Integrable (fun t ↦ C * Real.exp (-(1 / 2) * t)) μ :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _
  have hFint : Integrable (F 0) μ := by
    apply hbound₁.mono' (hF 0)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact norm_continuedRemainderIntegrand_one_le a ht hM (hdecay t ht) (by norm_num)
  have hboundD : ∀ᵐ t ∂μ, ∀ z ∈ ball (0 : ℂ) (1 / 4), ‖D z t‖ ≤
      (C * Real.exp (-(1 / 2) * t)) / (1 / 4) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht z hz
    apply norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
      (differentiable_continuedRemainderIntegrand u a t).diffContOnCl
    intro w hw
    have hwz := mem_sphere.mp hw
    have hz₀ : dist z (0 : ℂ) < 1 / 4 := mem_ball.mp hz
    have hw₀ : ‖w‖ ≤ (1 / 2 : ℝ) := by
      rw [← dist_zero_right]
      linarith only [dist_triangle w z 0, hwz, hz₀]
    exact norm_continuedRemainderIntegrand_one_le a ht hM (hdecay t ht) hw₀
  have hmain : Integrable (D 0) μ ∧
      HasDerivAt (continuedGapRemainder u 1 a) (∫ t, D 0 t ∂μ) 0 :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := F) (F' := D) (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4))
      (Eventually.of_forall hF) hFint (hJ.congr hD0.symm)
      hboundD (hbound₁.div_const _) (Eventually.of_forall fun t z _ ↦
        ((differentiable_continuedRemainderIntegrand u a t) z).hasDerivAt)
  refine ⟨hmain.1.congr hD0, ?_⟩
  simpa only [μ, J, integral_congr_ae hD0] using hmain.2

/-- The first spatial moment of the normalized exercise source at a fixed time. -/
noncomputable def dividendSourceFirstMomentDensity (p : Parameters) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp t * ∫ y in (0 : ℝ)..u t, y * heatSourceWeight p y

private theorem dividendSourceFirstMoment_integrable_and_deriv (p : Parameters)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) {M : ℝ}
    (hM : 0 ≤ M) (hpos : ∀ t > 0, 0 ≤ u t) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    IntegrableOn (dividendSourceFirstMomentDensity p u) (Ioi 0) ∧
    HasDerivAt (dividendGapRemainder u 1 (cashSourceAmplitude p) (stockSourceAmplitude p)
      (heatDrift p) (heatLengthScale p))
      ((∫ t in Ioi (0 : ℝ), dividendSourceFirstMomentDensity p u t : ℝ) : ℂ) 0 := by
  let g (a t : ℝ) := Real.exp t * ∫ y in (0 : ℝ)..u t, y * Real.exp (-a * y)
  have hg (a : ℝ) : IntegrableOn (g a) (Ioi 0) ∧
      HasDerivAt (continuedGapRemainder u 1 (a : ℂ))
        ((∫ t in Ioi (0 : ℝ), g a t : ℝ) : ℂ) 0 := by
    have h := hasDerivAt_continuedGapRemainder_one_zero (a : ℂ) hu hM hpos hdecay
    have hcast : (fun t : ℝ ↦ exp (t : ℂ) * ∫ y in (0 : ℝ)..u t,
        (y : ℂ) * exp (-(a : ℂ) * (y : ℂ))) = fun t : ℝ ↦ (g a t : ℂ) := by
      funext t
      unfold g
      rw [ofReal_mul, ofReal_exp, ← intervalIntegral.integral_ofReal]
      simp only [ofReal_mul, ofReal_exp, ofReal_neg]
    rw [hcast] at h
    exact ⟨by simpa using h.1.re, by simpa only [integral_complex_ofReal] using h.2⟩
  have hstrip (t : ℝ) : dividendSourceFirstMomentDensity p u t =
      cashSourceAmplitude p * g (heatDrift p) t -
        stockSourceAmplitude p * g (heatDrift p - heatLengthScale p) t := by
    have hInt (a : ℝ) : IntervalIntegrable (fun y ↦ y * Real.exp (-a * y)) volume 0 (u t) :=
      (by fun_prop : Continuous (fun y : ℝ ↦ y * Real.exp (-a * y))).intervalIntegrable _ _
    have heq : (fun y : ℝ ↦ y * heatSourceWeight p y) =
        fun y : ℝ ↦ cashSourceAmplitude p * (y * Real.exp (-heatDrift p * y)) -
          stockSourceAmplitude p * (y * Real.exp (-(heatDrift p - heatLengthScale p) * y)) := by
      funext y
      rw [heatSourceWeight_eq_exponentials]
      ring
    dsimp only [dividendSourceFirstMomentDensity, g]
    rw [heq, intervalIntegral.integral_sub ((hInt _).const_mul _) ((hInt _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have ha := hg (heatDrift p)
  have hd := hg (heatDrift p - heatLengthScale p)
  have hi : IntegrableOn (dividendSourceFirstMomentDensity p u) (Ioi 0) := by
    change IntegrableOn (fun t ↦ dividendSourceFirstMomentDensity p u t) (Ioi 0)
    simp_rw [hstrip]
    exact (ha.1.const_mul _).sub (hd.1.const_mul _)
  have hmoment : ((∫ t in Ioi (0 : ℝ), dividendSourceFirstMomentDensity p u t : ℝ) : ℂ) =
      (cashSourceAmplitude p : ℂ) * ((∫ t in Ioi (0 : ℝ), g (heatDrift p) t : ℝ) : ℂ) -
        (stockSourceAmplitude p : ℂ) *
          ((∫ t in Ioi (0 : ℝ), g (heatDrift p - heatLengthScale p) t : ℝ) : ℂ) := by
    simp_rw [hstrip]
    rw [integral_sub (ha.1.const_mul _) (hd.1.const_mul _), integral_const_mul, integral_const_mul,
      ofReal_sub, ofReal_mul, ofReal_mul]
  refine ⟨hi, ?_⟩
  rw [hmoment]
  unfold dividendGapRemainder
  rw [← ofReal_sub]
  exact (ha.2.const_mul (cashSourceAmplitude p : ℂ)).sub (hd.2.const_mul (stockSourceAmplitude p : ℂ))

theorem integrableOn_dividendSourceFirstMomentDensity (p : Parameters) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hpos : ∀ t > 0, 0 ≤ u t) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    IntegrableOn (dividendSourceFirstMomentDensity p u) (Ioi 0) :=
  (dividendSourceFirstMoment_integrable_and_deriv p hu hM hpos hdecay).1

/-- The negative branch derivative is the initial first moment minus total exercise absorption. -/
theorem neg_deriv_gapSquareRootBranch_zero_eq_moments (p : Parameters) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hpos : ∀ t > 0, 0 ≤ u t) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    -deriv (gapSquareRootBranch u (initialHeatTransform p)
      (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)) 0 =
      (((∫ y in Ioi (0 : ℝ), y * initialHeatProfile p y) -
        ∫ t in Ioi (0 : ℝ), dividendSourceFirstMomentDensity p u t : ℝ) : ℂ) := by
  have hI := (analyticOnNhd_initialHeatTransform p 0 (by norm_num)).differentiableAt.hasDerivAt
  rw [deriv_initialHeatTransform_zero] at hI
  have hS := (dividendSourceFirstMoment_integrable_and_deriv p hu hM hpos hdecay).2
  change -deriv (initialHeatTransform p + dividendGapRemainder u 1 (cashSourceAmplitude p)
    (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)) 0 = _
  rw [(hI.add hS).deriv, ofReal_sub]
  ring

/-- The leading derivative of the jump in the square-root variable is the moment gap divided by pi. -/
theorem deriv_dividendJumpPullback_zero_eq_moments (p : Parameters) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hpos : ∀ t > 0, 0 ≤ u t) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    deriv (dividendJumpPullback u (initialHeatTransform p)
      (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)) 0 =
      (((∫ y in Ioi (0 : ℝ), y * initialHeatProfile p y) -
        ∫ t in Ioi (0 : ℝ), dividendSourceFirstMomentDensity p u t : ℝ) : ℂ) / (Real.pi : ℂ) := by
  rw [deriv_dividendJumpPullback_zero _ _ _ _ (analyticOnNhd_initialHeatTransform p) hu hM hdecay,
    neg_deriv_gapSquareRootBranch_zero_eq_moments p hu hM hpos hdecay]

/-- A sufficient condition on the finite-time moment balance for a nonzero first jump. -/
theorem deriv_dividendJumpPullback_zero_ne_zero_of_firstMoment (p : Parameters) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hpos : ∀ t > 0, 0 ≤ u t) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    {c : ℝ} (hc : 0 < c)
    (hbalance : ∀ᶠ T : ℝ in atTop, c ≤ (∫ y in Ioi (0 : ℝ), y * initialHeatProfile p y) -
      ∫ t in (0 : ℝ)..T, dividendSourceFirstMomentDensity p u t) :
    deriv (dividendJumpPullback u (initialHeatTransform p)
      (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)) 0 ≠ 0 := by
  have hI := integrableOn_dividendSourceFirstMomentDensity p hu hM hpos hdecay
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hI tendsto_id
  have hpos' := hc.trans_le (ge_of_tendsto (tendsto_const_nhds.sub hlim) hbalance)
  rw [deriv_dividendJumpPullback_zero_eq_moments p hu hM hpos hdecay]
  exact div_ne_zero (ofReal_ne_zero.mpr hpos'.ne') (ofReal_ne_zero.mpr Real.pi_pos.ne')

/-- The finite-time balance and a uniform positive terminal moment give a nonzero jump slope. -/
theorem deriv_dividendJumpPullback_zero_ne_zero_of_terminalMoment (p : Parameters)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hpos : ∀ t > 0, 0 ≤ u t) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    {H : ℝ → ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlower : ∀ T > 0, c ≤ ∫ y in Ioi (0 : ℝ), y * H y T)
    (hbalance : ∀ T > 0, (∫ y in Ioi (0 : ℝ), y * H y T) +
      (∫ t in (0 : ℝ)..T, dividendSourceFirstMomentDensity p u t) =
        ∫ y in Ioi (0 : ℝ), y * initialHeatProfile p y) :
    deriv (dividendJumpPullback u (initialHeatTransform p)
      (cashSourceAmplitude p) (stockSourceAmplitude p) (heatDrift p) (heatLengthScale p)) 0 ≠ 0 := by
  apply deriv_dividendJumpPullback_zero_ne_zero_of_firstMoment p hu hM hpos hdecay hc
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  linarith only [hlower T hT, hbalance T hT]

end AmericanPut.Dividends
