import AmericanPut.Analysis.PremiumGapInputs
import AmericanPut.Analysis.LogStockBoundary
import AmericanPut.Analysis.StefanPotential
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Smooth fit directly from the premium representation

The first spatial derivative of the discounted heat source has an
integrable reciprocal-square-root singularity in elapsed time. This gives
spatial differentiability through the exercise boundary.
-/

namespace AmericanPut

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Interval Topology

private noncomputable def cutAtLag (p : Parameters) (b : ℝ → ℝ) (t s : ℝ) : ℝ :=
  mu p - extendedBoundaryGap p b (t - s)

private theorem cutAtLag_eq {p : Parameters} {b : ℝ → ℝ} {t s : ℝ} (h : s ≤ t) :
    cutAtLag p b t s = logBoundary p b (t - s) := by
  rw [cutAtLag, extendedBoundaryGap_eq (sub_nonneg.mpr h), boundaryGap, sub_sub_cancel]

private theorem continuous_cutAtLag {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (t : ℝ) : Continuous (cutAtLag p b t) :=
  continuous_const.sub ((continuous_extendedBoundaryGap hb).comp (continuous_const.sub continuous_id))

private theorem cutAtLag_mem_Icc {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (t s : ℝ) : cutAtLag p b t s ∈ Icc 0 (mu p) := by
  have h := extendedBoundaryGap_mem_Icc hb (t - s)
  exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

noncomputable def weightedLagTail (p : Parameters) (b : ℝ → ℝ) (t X s : ℝ) : ℝ :=
  Real.exp (t - s) * heatGaussianTail (rho p) (cutAtLag p b t s) s X

noncomputable def weightedLagTailSpatialDeriv (p : Parameters) (b : ℝ → ℝ) (t X s : ℝ) : ℝ :=
  rho p * weightedLagTail p b t X s +
    Real.exp (t - s + rho p * cutAtLag p b t s) * heatGaussian s (X - cutAtLag p b t s)

private theorem measurable_weightedLagTail {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (t X : ℝ) : Measurable (weightedLagTail p b t X) := by
  have hΦ : Continuous normalCDF := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_normalCDF x).continuousAt
  have hc := (continuous_cutAtLag hb t).measurable
  unfold weightedLagTail heatGaussianTail
  fun_prop

private theorem measurable_weightedLagTailSpatialDeriv {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (t X : ℝ) : Measurable (weightedLagTailSpatialDeriv p b t X) := by
  have hc := (continuous_cutAtLag hb t).measurable
  have hF := measurable_weightedLagTail hb t X
  unfold weightedLagTailSpatialDeriv heatGaussian
  fun_prop

private theorem norm_weightedLagTail_le {p : Parameters} {b : ℝ → ℝ} {t s : ℝ}
    (hs : 0 ≤ s) (x : ℝ) : ‖weightedLagTail p b t x s‖ ≤ Real.exp (t + rho p * x) := by
  unfold weightedLagTail heatGaussianTail normalCDF
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (Real.exp_pos _).le (cdf_nonneg _ _))), ← mul_assoc, ← Real.exp_add]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (cdf_le_one _ _)).trans ?_
  apply Real.exp_le_exp.mpr
  have hk : 0 ≤ 1 - rho p ^ 2 := by
    nlinarith only [mul_pos (one_add_rho_pos p) (one_sub_rho_pos p)]
  linarith only [mul_nonneg hk hs]

private theorem hasDerivAt_weightedLagTail {p : Parameters} {b : ℝ → ℝ} {t s : ℝ}
    (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun X ↦ weightedLagTail p b t X s) (weightedLagTailSpatialDeriv p b t x s) x := by
  have h := (hasDerivAt_heatGaussianTail_space hs (rho p) (cutAtLag p b t s) x).const_mul
    (Real.exp (t - s))
  refine h.congr_deriv ?_
  simp only [weightedLagTailSpatialDeriv, weightedLagTail, Real.exp_add]
  ring

private theorem heatGaussian_le_invSqrt {s : ℝ} (hs : 0 < s) (X : ℝ) :
    heatGaussian s X ≤ (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt s)⁻¹ := by
  rw [heatGaussian, Real.sqrt_mul (by positivity [Real.pi_pos] : 0 ≤ 4 * Real.pi), mul_inv_rev,
    mul_comm (Real.sqrt s)⁻¹]
  exact mul_le_of_le_one_right (mul_nonneg (by positivity) (by positivity))
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

private theorem integrableOn_invSqrt {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (Real.sqrt s)⁻¹) (Ioo 0 t) := by
  refine ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(1 / 2 : ℝ)) ht).mpr
    (by norm_num)).congr_fun ?_ measurableSet_Ioo
  intro s hs
  change s ^ (-(1 / 2 : ℝ)) = (Real.sqrt s)⁻¹
  rw [Real.rpow_neg hs.1.le, Real.sqrt_eq_rpow]

private theorem norm_weightedLagTailSpatialDeriv_le {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t T s : ℝ} (hs : 0 < s) (ht : t ≤ T)
    {X x : ℝ} (hx : x ∈ ball X 1) :
    ‖weightedLagTailSpatialDeriv p b t x s‖ ≤
      |rho p| * Real.exp (T + |rho p| * (|X| + 1)) +
        (Real.exp (T + |rho p| * mu p) * (Real.sqrt (4 * Real.pi))⁻¹) * (Real.sqrt s)⁻¹ := by
  have hx' : |x| ≤ |X| + 1 := by
    rw [mem_ball, Real.dist_eq] at hx
    calc
      |x| = |(x - X) + X| := by ring_nf
      _ ≤ |x - X| + |X| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hrx : rho p * x ≤ |rho p| * (|X| + 1) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx' (abs_nonneg _))
  have hc := cutAtLag_mem_Icc hb t s
  have hcut : rho p * cutAtLag p b t s ≤ |rho p| * mu p := by
    calc
      _ ≤ |rho p| * cutAtLag p b t s := mul_le_mul_of_nonneg_right (le_abs_self _) hc.1
      _ ≤ _ := mul_le_mul_of_nonneg_left hc.2 (abs_nonneg _)
  unfold weightedLagTailSpatialDeriv
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_weightedLagTail_le hs.le x).trans
      (Real.exp_le_exp.mpr (by linarith only [hrx, ht]))) (abs_nonneg _)
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (heatGaussian_nonneg _ _)), mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hcut, hs.le, ht]))
      (heatGaussian_le_invSqrt hs _) (heatGaussian_nonneg _ _) (Real.exp_pos _).le

private theorem hasDerivAt_weightedLagPotential {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (X : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in Ioo (0 : ℝ) t, weightedLagTail p b t x s)
      (∫ s in Ioo (0 : ℝ) t, weightedLagTailSpatialDeriv p b t X s) X := by
  let K := |rho p| * Real.exp (t + |rho p| * (|X| + 1))
  let C := Real.exp (t + |rho p| * mu p) * (Real.sqrt (4 * Real.pi))⁻¹
  have hC : IntegrableOn (fun s ↦ C * (Real.sqrt s)⁻¹) (Ioo (0 : ℝ) t) :=
    (integrableOn_invSqrt ht).const_mul C
  have hbound : IntegrableOn (fun s ↦ K + C * (Real.sqrt s)⁻¹) (Ioo (0 : ℝ) t) :=
    ((integrableOn_const (ne_of_lt measure_Ioo_lt_top) :
      IntegrableOn (fun _ : ℝ ↦ K) (Ioo (0 : ℝ) t)).add hC)
  have hI₀ : IntegrableOn (weightedLagTail p b t X) (Ioo (0 : ℝ) t) := by
    have hE : IntegrableOn (fun _ : ℝ ↦ Real.exp (t + rho p * X)) (Ioo (0 : ℝ) t) :=
      integrableOn_const (ne_of_lt measure_Ioo_lt_top)
    refine hE.mono' (measurable_weightedLagTail hb t X).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact norm_weightedLagTail_le hs.1.le X
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (0 : ℝ) t)) (F := weightedLagTail p b t)
    (F' := weightedLagTailSpatialDeriv p b t)
    (bound := fun s ↦ K + C * (Real.sqrt s)⁻¹)
    (ball_mem_nhds X one_pos)
    (Eventually.of_forall fun x ↦ (measurable_weightedLagTail hb t x).aestronglyMeasurable)
    hI₀ (measurable_weightedLagTailSpatialDeriv hb t X).aestronglyMeasurable ?_ hbound ?_).2
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact fun x hx ↦ norm_weightedLagTailSpatialDeriv_le hb hs.1 le_rfl hx
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact fun x _ ↦ hasDerivAt_weightedLagTail hs.1 x

private theorem continuous_weightedLagTailSpatialDeriv {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (s : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ weightedLagTailSpatialDeriv p b q.1 q.2 s) := by
  have hΦ : Continuous normalCDF := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_normalCDF x).continuousAt
  have hc : Continuous (fun q : ℝ × ℝ ↦ cutAtLag p b q.1 s) :=
    continuous_const.sub ((continuous_extendedBoundaryGap hb).comp
      (continuous_fst.sub continuous_const))
  unfold weightedLagTailSpatialDeriv weightedLagTail heatGaussianTail heatGaussian
  fun_prop

private theorem continuousAt_weightedLagPotentialSpatialDeriv {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (X : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ ∫ s in Ioo (0 : ℝ) q.1,
      weightedLagTailSpatialDeriv p b q.1 q.2 s) (t, X) := by
  let T := t + 1
  let F (q : ℝ × ℝ) := (Iio q.1).indicator (weightedLagTailSpatialDeriv p b q.1 q.2)
  let K := |rho p| * Real.exp (T + |rho p| * (|X| + 1))
  let C := Real.exp (T + |rho p| * mu p) * (Real.sqrt (4 * Real.pi))⁻¹
  have hT : t < T := by dsimp [T]; linarith
  have he (q : ℝ × ℝ) (hq : q.1 ≤ T) : (∫ s in Ioo (0 : ℝ) q.1,
      weightedLagTailSpatialDeriv p b q.1 q.2 s) = ∫ s in Ioo (0 : ℝ) T, F q s := by
    have hi : Ioo (0 : ℝ) q.1 = Ioo (0 : ℝ) T ∩ Iio q.1 := by
      ext s
      exact ⟨fun hs ↦ ⟨⟨hs.1, hs.2.trans_le hq⟩, hs.2⟩, fun hs ↦ ⟨hs.1.1, hs.2⟩⟩
    simp only [F, setIntegral_indicator measurableSet_Iio, ← hi]
  have hqT : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, X), q.1 < T :=
    continuous_fst.continuousAt.eventually_lt continuousAt_const hT
  have he' : (fun q : ℝ × ℝ ↦ ∫ s in Ioo (0 : ℝ) q.1,
      weightedLagTailSpatialDeriv p b q.1 q.2 s) =ᶠ[𝓝 (t, X)]
      fun q ↦ ∫ s in Ioo (0 : ℝ) T, F q s := hqT.mono fun q hq ↦ he q hq.le
  have hC : IntegrableOn (fun s ↦ C * (Real.sqrt s)⁻¹) (Ioo (0 : ℝ) T) :=
    (integrableOn_invSqrt (ht.trans hT)).const_mul C
  have hbound : IntegrableOn (fun s ↦ K + C * (Real.sqrt s)⁻¹) (Ioo (0 : ℝ) T) :=
    ((integrableOn_const measure_Ioo_lt_top.ne :
      IntegrableOn (fun _ : ℝ ↦ K) (Ioo (0 : ℝ) T)).add hC)
  change Tendsto _ _ (𝓝 (∫ s in Ioo (0 : ℝ) (t, X).1,
    weightedLagTailSpatialDeriv p b (t, X).1 (t, X).2 s))
  rw [he (t, X) hT.le]
  apply Tendsto.congr' he'.symm
  refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioo 0 T))
    (fun s ↦ K + C * (Real.sqrt s)⁻¹) ?_ ?_ hbound ?_
  · exact .of_forall fun q ↦ ((measurable_weightedLagTailSpatialDeriv hb q.1 q.2).indicator
      measurableSet_Iio).aestronglyMeasurable
  · have hX : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, X), q.2 ∈ ball X 1 :=
      continuous_snd.continuousAt (ball_mem_nhds X one_pos)
    filter_upwards [hqT, hX] with q hqT hqX
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    have h := norm_weightedLagTailSpatialDeriv_le hb hs.1 hqT.le hqX
    by_cases hqs : s < q.1
    · simpa only [F, indicator_of_mem (show s ∈ Iio q.1 from hqs)] using h
    · simp only [F, indicator_of_notMem (show s ∉ Iio q.1 from hqs), norm_zero]
      exact (norm_nonneg _).trans h
  · filter_upwards [(volume.restrict (Ioo 0 T)).ae_ne t] with s hs
    rcases lt_or_gt_of_ne hs with hs' | hs'
    · have hmem : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, X), s < q.1 :=
        continuousAt_const.eventually_lt continuous_fst.continuousAt hs'
      simp only [F, indicator_of_mem (show s ∈ Iio (t, X).1 from hs')]
      apply Tendsto.congr' _ (continuous_weightedLagTailSpatialDeriv hb s).continuousAt.tendsto
      exact hmem.mono fun q hq ↦ (indicator_of_mem (show s ∈ Iio q.1 from hq) _).symm
    · have hmem : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, X), q.1 < s :=
        continuous_fst.continuousAt.eventually_lt continuousAt_const hs'
      simp only [F, indicator_of_notMem (show s ∉ Iio (t, X).1 from not_lt.mpr hs'.le)]
      apply Tendsto.congr' _ tendsto_const_nhds
      exact hmem.mono fun q hq ↦
        (indicator_of_notMem (show s ∉ Iio q.1 from not_lt.mpr hq.le) _).symm

private theorem heatPremiumPut_eq_weightedLagTail {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (X : ℝ) :
    heatPremiumPut p b t X =
      heatGaussianTail (rho p) 0 t X - heatGaussianTail (-1) 0 t X +
        (1 - rho p ^ 2) * (∫ s in Ioo (0 : ℝ) t, weightedLagTail p b t X s) := by
  have hinit : (∫ Y : ℝ, heatPayoff p 0 Y * heatGaussian t (X - Y)) =
      heatGaussianTail (rho p) 0 t X - heatGaussianTail (-1) 0 t X := by
    have he (Y : ℝ) : heatPayoff p 0 Y * heatGaussian t (X - Y) =
        (Ici (0 : ℝ)).indicator
          (fun Y ↦ (Real.exp (rho p * Y) - Real.exp (-Y)) * heatGaussian t (X - Y)) Y := by
      by_cases hY : 0 ≤ Y
      · have hY' : Y ∈ Ici (0 : ℝ) := hY
        simp only [indicator_of_mem hY', heatPayoff_eq_of_nonneg hY, zero_add, zero_sub]
      · rw [indicator_of_notMem hY, heatPayoff_zero_of_nonpos (le_of_not_ge hY), zero_mul]
    have hIntegrable (z : ℝ) : Integrable (fun Y ↦ Real.exp (z * Y) * heatGaussian t (X - Y)) := by
      simpa only [← neg_sub X, heatGaussian_neg] using integrable_exp_mul_heatGaussian ht z X
    have hI : IntegrableOn (fun Y ↦ Real.exp (-Y) * heatGaussian t (X - Y)) (Ici (0 : ℝ)) := by
      simpa only [neg_one_mul] using (hIntegrable (-1)).integrableOn (s := Ici (0 : ℝ))
    have htail : (∫ Y in Ici (0 : ℝ), Real.exp (-Y) * heatGaussian t (X - Y)) =
        heatGaussianTail (-1) 0 t X := by
      simpa only [neg_one_mul] using (heatGaussianTail_eq_integral ht (-1) 0 X).symm
    simp_rw [he, integral_indicator measurableSet_Ici, sub_mul]
    rw [integral_sub (hIntegrable (rho p)).integrableOn hI,
      ← heatGaussianTail_eq_integral ht, htail]
  rw [heatPremiumPut_eq_heatPotential hb ht, hinit]
  congr 1
  rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  apply congrArg (fun y ↦ (1 - rho p ^ 2) * y)
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [weightedLagTail, cutAtLag_eq hs.2.le, heatGaussianTail_eq_integral hs.1]

private theorem hasDerivAt_heatPremiumPut_space {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (X : ℝ) :
    HasDerivAt (heatPremiumPut p b t)
      (rho p * heatGaussianTail (rho p) 0 t X + heatGaussianTail (-1) 0 t X +
        (1 - rho p ^ 2) * (∫ s in Ioo (0 : ℝ) t, weightedLagTailSpatialDeriv p b t X s)) X := by
  have he := funext (heatPremiumPut_eq_weightedLagTail hb ht)
  rw [he]
  apply (((hasDerivAt_heatGaussianTail_space ht (rho p) 0 X).sub
    (hasDerivAt_heatGaussianTail_space ht (-1) 0 X)).add
      ((hasDerivAt_weightedLagPotential hb ht X).const_mul (1 - rho p ^ 2))).congr_deriv
  simp only [mul_zero, Real.exp_zero, one_mul, sub_zero, neg_one_mul]
  ring

/-- The premium candidate has a spatial derivative across the moving
boundary at each positive maturity. -/
theorem differentiableAt_heatPremiumPut_space {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (X : ℝ) :
    DifferentiableAt ℝ (heatPremiumPut p b t) X :=
  (hasDerivAt_heatPremiumPut_space hb ht X).differentiableAt

/-- The premium's first spatial derivative is jointly continuous in time
and space at every positive maturity, including at the exercise boundary. -/
theorem continuousAt_deriv_heatPremiumPut_space {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (X : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ deriv (heatPremiumPut p b q.1) q.2) (t, X) := by
  have htail (z : ℝ) : ContinuousAt (fun q : ℝ × ℝ ↦ heatGaussianTail z 0 q.1 q.2) (t, X) := by
    have hΦ : Continuous normalCDF := continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_normalCDF x).continuousAt
    have hden : Real.sqrt (2 * t) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    unfold heatGaussianTail
    fun_prop (disch := exact hden)
  let D (q : ℝ × ℝ) := rho p * heatGaussianTail (rho p) 0 q.1 q.2 +
    heatGaussianTail (-1) 0 q.1 q.2 + (1 - rho p ^ 2) *
      (∫ s in Ioo (0 : ℝ) q.1, weightedLagTailSpatialDeriv p b q.1 q.2 s)
  have hD : ContinuousAt D (t, X) := (((htail (rho p)).const_mul (rho p)).add (htail (-1))).add
    ((continuousAt_weightedLagPotentialSpatialDeriv hb ht X).const_mul (1 - rho p ^ 2))
  apply hD.congr
  filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt ht] with q hq
  exact (hasDerivAt_heatPremiumPut_space hb hq q.2).deriv.symm

theorem continuousAt_heatPremiumPut {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (X : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ heatPremiumPut p b q.1 q.2) (t, X) := by
  have he : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, X), 0 < q.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt ht
  have h := (continuousOn_heatPremiumPutWithExpiry hb (t, X) ⟨ht.le, mem_univ X⟩).continuousAt
    (he.mono fun q hq ↦ (show q ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) from ⟨hq.le, mem_univ _⟩))
  exact h.congr (he.mono fun q hq ↦ heatPremiumPutWithExpiry_of_pos p b hq q.2)

/-- The unweighted premium price minus the affine intrinsic value, in
normalized spatial coordinates. The affine value extends to all stocks. -/
noncomputable def normalizedPremiumExcess (p : Parameters) (b : ℝ → ℝ) (t X : ℝ) : ℝ :=
  Real.exp (-t - rho p * X) * heatPremiumPutWithExpiry p b t X -
    (1 - Real.exp (-(1 + rho p) * X))

private theorem hasDerivAt_normalizedPremiumExcess {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (normalizedPremiumExcess p b t)
      (Real.exp (-t - rho p * x) *
        (deriv (heatPremiumPut p b t) x - rho p * heatPremiumPut p b t x) -
        (1 + rho p) * Real.exp (-(1 + rho p) * x)) x := by
  have hu := (differentiableAt_heatPremiumPut_space hb ht x).hasDerivAt
  have he := (((hasDerivAt_id x).const_mul (rho p)).const_sub (-t)).exp
  have hf := ((hasDerivAt_id x).const_mul (-(1 + rho p))).exp.const_sub (1 : ℝ)
  have h := (he.mul hu).sub hf
  unfold normalizedPremiumExcess
  simp_rw [heatPremiumPutWithExpiry_of_pos p b ht]
  convert h using 1
  · rfl
  · simp only [id_eq]
    ring

theorem differentiableAt_normalizedPremiumExcess {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    DifferentiableAt ℝ (normalizedPremiumExcess p b t) x :=
  (hasDerivAt_normalizedPremiumExcess hb ht x).differentiableAt

theorem continuousAt_deriv_normalizedPremiumExcess {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ ↦ deriv (normalizedPremiumExcess p b z.1) z.2) (t, x) := by
  have hU := continuousAt_heatPremiumPut hb ht x
  have hD := continuousAt_deriv_heatPremiumPut_space hb ht x
  have hweight : Continuous (fun z : ℝ × ℝ ↦ Real.exp (-z.1 - rho p * z.2)) := by fun_prop
  have hf : Continuous (fun z : ℝ × ℝ ↦ (1 + rho p) * Real.exp (-(1 + rho p) * z.2)) := by fun_prop
  have h := (hweight.continuousAt.mul (hD.sub (hU.const_mul (rho p)))).sub hf.continuousAt
  apply h.congr
  filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt ht] with z hz
  exact (hasDerivAt_normalizedPremiumExcess hb hz z.2).deriv.symm

set_option maxHeartbeats 800000 in
/-- The possible positive slope of the premium excess at short maturities
is bounded by a constant times the square root of time. -/
theorem deriv_normalizedPremiumExcess_le_sqrt {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) :
    ∃ C ≥ 0, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (-1 : ℝ) (mu p),
      deriv (normalizedPremiumExcess p b t) x ≤ C * Real.sqrt t := by
  let R := |rho p| * mu p
  let D := Real.exp (1 + R) * (Real.sqrt (4 * Real.pi))⁻¹
  let E := Real.exp (|rho p| * (1 + mu p))
  have hD : 0 ≤ D := by unfold D; positivity
  have hk := one_sub_rho_sq_pos p
  refine ⟨E * (1 - rho p ^ 2) * (2 * D), by positivity, fun t ht x hx ↦ ?_⟩
  let F := weightedLagTail p b t x
  let G := fun s ↦ Real.exp (t - s + rho p * cutAtLag p b t s) *
    heatGaussian s (x - cutAtLag p b t s)
  have hG_nonneg s : 0 ≤ G s := mul_nonneg (Real.exp_pos _).le (heatGaussian_nonneg _ _)
  have hG s (hs : s ∈ Ioo 0 t) : G s ≤ D * (Real.sqrt s)⁻¹ := by
    have hc := cutAtLag_mem_Icc hb t s
    have hr : rho p * cutAtLag p b t s ≤ R :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hc.1).trans
        (mul_le_mul_of_nonneg_left hc.2 (abs_nonneg _))
    unfold G D
    rw [mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hs.1, ht.2]))
      (heatGaussian_le_invSqrt hs.1 _) (heatGaussian_nonneg _ _) (Real.exp_pos _).le
  have hiG : IntegrableOn G (Ioo 0 t) := by
    have hc := (continuous_cutAtLag hb t).measurable
    have hm : Measurable G := by unfold G heatGaussian; fun_prop
    exact ((integrableOn_invSqrt ht.1).const_mul D).mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        rw [Real.norm_of_nonneg (hG_nonneg s)]
        exact hG s hs)
  have hiF : IntegrableOn F (Ioo 0 t) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) :=
      ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
    exact (integrable_const (Real.exp (t + rho p * x))).mono'
      (measurable_weightedLagTail hb t x).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ norm_weightedLagTail_le hs.1.le _)
  have hi : (∫ s in Ioo (0 : ℝ) t, weightedLagTailSpatialDeriv p b t x s) =
      rho p * (∫ s in Ioo (0 : ℝ) t, F s) + ∫ s in Ioo (0 : ℝ) t, G s := by
    change (∫ s in Ioo (0 : ℝ) t, rho p * F s + G s) = _
    rw [integral_add (hiF.const_mul _) hiG, integral_const_mul]
  have hD₁ : deriv (heatPremiumPut p b t) x - rho p * heatPremiumPut p b t x =
      (1 + rho p) * heatGaussianTail (-1) 0 t x + (1 - rho p ^ 2) * ∫ s in Ioo (0 : ℝ) t, G s := by
    rw [(hasDerivAt_heatPremiumPut_space hb ht.1 x).deriv,
      heatPremiumPut_eq_weightedLagTail hb ht.1 x, hi]
    dsimp only [F]
    ring
  have htail : heatGaussianTail (-1) 0 t x ≤ Real.exp (t - x) := by
    unfold heatGaussianTail
    convert mul_le_of_le_one_right (Real.exp_pos (t - x)).le
      (ProbabilityTheory.cdf_le_one (ProbabilityTheory.gaussianReal 0 1)
        ((x + 2 * (-1) * t - 0) / Real.sqrt (2 * t))) using 1
    congr 2
    ring
  have hGint : (∫ s in Ioo (0 : ℝ) t, G s) ≤ 2 * D * Real.sqrt t := by
    refine (setIntegral_mono_on hiG ((integrableOn_invSqrt ht.1).const_mul D)
      measurableSet_Ioo hG).trans_eq ?_
    rw [integral_const_mul]
    have hiRoot : (∫ s in Ioo (0 : ℝ) t, (Real.sqrt s)⁻¹) = 2 * Real.sqrt t := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le]
      exact integral_inv_sqrt_of_nonneg ht.1.le
    rw [hiRoot]
    ring
  have hw : Real.exp (-t - rho p * x) ≤ E := by
    apply Real.exp_le_exp.mpr
    have hx₀ : |x| ≤ 1 + mu p := abs_le.mpr ⟨by linarith [hx.1, mu_pos p], by linarith [hx.2]⟩
    have hh : -(rho p * x) ≤ |rho p| * (1 + mu p) :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx₀ (abs_nonneg _))
    linarith [ht.1]
  rw [(hasDerivAt_normalizedPremiumExcess hb ht.1 x).deriv, hD₁, mul_add]
  have hfirst : Real.exp (-t - rho p * x) * ((1 + rho p) * heatGaussianTail (-1) 0 t x) ≤
      (1 + rho p) * Real.exp (-(1 + rho p) * x) := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htail (one_add_rho_pos p).le) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hsecond := mul_le_mul hw (mul_le_mul_of_nonneg_left hGint hk.le)
    (mul_nonneg hk.le (integral_nonneg hG_nonneg)) (Real.exp_pos _).le
  nlinarith only [hfirst, hsecond]

/-- Spatial smooth fit follows from the first derivative of the premium
potential and equality with the payoff on the exercise side. -/
theorem hasDerivAt_heatPremiumPut_smoothFit {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t)
    (hstop : ∀ X ≥ logBoundary p b t, heatPremiumPut p b t X = heatPayoff p t X) :
    HasDerivAt (heatPremiumPut p b t)
      (rho p * Real.exp (t + rho p * logBoundary p b t) + Real.exp (t - logBoundary p b t))
      (logBoundary p b t) := by
  let a := logBoundary p b t
  have ha : 0 ≤ a := by
    have h := (boundaryGap_mem_Icc hb ht.le).2
    change mu p - logBoundary p b t ≤ mu p at h
    dsimp [a]
    linarith
  have hE : HasDerivAt (fun X : ℝ ↦ Real.exp (t + rho p * X))
      (rho p * Real.exp (t + rho p * a)) a := by
    simpa only [id_eq, mul_one, mul_comm] using
      (((hasDerivAt_id a).const_mul (rho p)).const_add t).exp
  have hF : HasDerivAt (fun X : ℝ ↦ Real.exp (t - X)) (-Real.exp (t - a)) a := by
    simpa [id_eq] using (((hasDerivAt_const a t).sub (hasDerivAt_id a)).exp)
  have hp : HasDerivWithinAt (heatPremiumPut p b t)
      (rho p * Real.exp (t + rho p * a) + Real.exp (t - a)) (Ici a) a := by
    have h := (hE.sub hF).hasDerivWithinAt (s := Ici a)
    rw [sub_neg_eq_add] at h
    apply h.congr_of_mem ?_ self_mem_Ici
    intro X hX
    exact (hstop X hX).trans (heatPayoff_eq_of_nonneg (ha.trans hX))
  have hdiff := (differentiableAt_heatPremiumPut_space hb ht a).hasDerivAt
  have huniq := uniqueDiffWithinAt_Ici a
  have he := (hdiff.hasDerivWithinAt.derivWithin huniq).symm.trans (hp.derivWithin huniq)
  exact hdiff.congr_deriv he

/-- The premium candidate in diffusion time and log-stock coordinates,
with values divided by the strike. -/
noncomputable def premiumPutLogStock (p : Parameters) (b : ℝ → ℝ) (s x : ℝ) : ℝ :=
  premiumPut p b (p.strike * Real.exp x) (s / diffusionTimeScale p) / p.strike

theorem premiumPutLogStock_eq_heatPremiumPut (p : Parameters) (b : ℝ → ℝ) (s x : ℝ) :
    let t := timeScale p * (s / diffusionTimeScale p)
    let X := -x / (1 + rho p)
    premiumPutLogStock p b s x = Real.exp (-(t + rho p * X)) * heatPremiumPut p b t X := by
  dsimp only
  have htime : timeScale p * (s / diffusionTimeScale p) / timeScale p =
      s / diffusionTimeScale p := by field_simp [(timeScale_pos p).ne']
  have hspace : -(1 + rho p) * (-x / (1 + rho p)) = x := by
    field_simp [(one_add_rho_pos p).ne']
  rw [heatPremiumPut, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
    heatStock, hspace, htime]
  rfl

private theorem hasDerivAt_premiumPutLogStock_space {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    let t := timeScale p * (s / diffusionTimeScale p)
    let X := -x / (1 + rho p)
    HasDerivAt (premiumPutLogStock p b s)
      (Real.exp (-(t + rho p * X)) *
        ((rho p * heatPremiumPut p b t X - deriv (heatPremiumPut p b t) X) / (1 + rho p))) x := by
  let t := timeScale p * (s / diffusionTimeScale p)
  let Y := fun x : ℝ ↦ -x / (1 + rho p)
  have ht : 0 < t := mul_pos (timeScale_pos p) (div_pos hs (diffusionTimeScale_pos p))
  have hY : HasDerivAt Y (-1 / (1 + rho p)) x := by
    simpa only [Y, Pi.neg_apply, id_eq] using (hasDerivAt_id x).neg.div_const (1 + rho p)
  have hE := (((hY.const_mul (rho p)).const_add t).neg).exp
  have hU := ((differentiableAt_heatPremiumPut_space hb ht (Y x)).hasDerivAt.comp x hY)
  dsimp only
  rw [funext (premiumPutLogStock_eq_heatPremiumPut p b s)]
  refine (hE.mul hU).congr_deriv ?_
  simp only [t, Y, Pi.neg_apply, Function.comp_apply]
  ring

/-- The premium's first log-stock derivative is jointly continuous at
every positive diffusion time, including on the exercise boundary. -/
theorem continuousAt_deriv_premiumPutLogStock_space {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ deriv (premiumPutLogStock p b q.1) q.2) (s, x) := by
  let Q (q : ℝ × ℝ) := (timeScale p * (q.1 / diffusionTimeScale p), -q.2 / (1 + rho p))
  have hQ : Continuous Q := by unfold Q; fun_prop
  have ht : 0 < (Q (s, x)).1 := mul_pos (timeScale_pos p) (div_pos hs (diffusionTimeScale_pos p))
  have hU := (continuousAt_heatPremiumPut hb ht (Q (s, x)).2).comp (x := (s, x)) hQ.continuousAt
  have hUx := (continuousAt_deriv_heatPremiumPut_space hb ht (Q (s, x)).2).comp
    (x := (s, x)) hQ.continuousAt
  have hE : ContinuousAt (fun q : ℝ × ℝ ↦ Real.exp (-((Q q).1 + rho p * (Q q).2))) (s, x) :=
    by fun_prop
  have h := hE.mul (((hU.const_mul (rho p)).sub hUx).div_const (1 + rho p))
  apply h.congr
  filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hs] with q hq
  exact (hasDerivAt_premiumPutLogStock_space hb hq q.2).deriv.symm

/-- In diffusion time the log-stock spatial trace of the premium
candidate is the derivative of the normalized intrinsic payoff. -/
theorem hasDerivAt_premiumPutLogStock_smoothFit {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 0 < s)
    (hstop : ∀ t > 0, ∀ X ≥ logBoundary p b t, heatPremiumPut p b t X = heatPayoff p t X) :
    HasDerivAt (premiumPutLogStock p b s) (-Real.exp (logStockBoundary p b s))
      (logStockBoundary p b s) := by
  let a := logStockBoundary p b s
  let τ := s / diffusionTimeScale p
  let t := timeScale p * τ
  let Y := fun x : ℝ ↦ - x / (1 + rho p)
  have hτ : 0 < τ := div_pos hs (diffusionTimeScale_pos p)
  have ht : 0 < t := mul_pos (timeScale_pos p) hτ
  have htτ : t / timeScale p = τ := by
    dsimp [t]
    field_simp [(timeScale_pos p).ne']
  have ha : logBoundary p b t = Y a := by simp [logBoundary, htτ, Y, a, logStockBoundary, τ]
  have hρ : 0 < 1 + rho p := one_add_rho_pos p
  have hY (x : ℝ) : -(1 + rho p) * Y x = x := by
    dsimp [Y]
    field_simp [hρ.ne']
  have htransform (x : ℝ) : premiumPutLogStock p b s x =
      Real.exp (-(t + rho p * Y x)) * heatPremiumPut p b t (Y x) :=
    premiumPutLogStock_eq_heatPremiumPut p b s x
  have hfd : DifferentiableAt ℝ (premiumPutLogStock p b s) a := by
    exact (hasDerivAt_premiumPutLogStock_space hb hs a).differentiableAt
  have ha₀ : a ≤ 0 :=
    Real.log_nonpos (div_pos (boundary_pos_of_nonneg hb hτ.le) p.strike_pos).le
      ((div_le_one p.strike_pos).2 (boundary_le_strike_of_nonneg hb hτ.le))
  have hvalue (x : ℝ) (hx : x ∈ Iic a) : premiumPutLogStock p b s x = 1 - Real.exp x := by
    have hxy : logBoundary p b t ≤ Y x := by
      rw [ha]
      exact div_le_div_of_nonneg_right (neg_le_neg hx) hρ.le
    have he : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr ((show x ≤ a from hx).trans ha₀)
    rw [htransform, hstop t ht (Y x) hxy, heatPayoff, hY,
      max_eq_left (sub_nonneg.mpr he), ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
  have hp : HasDerivWithinAt (premiumPutLogStock p b s) (-Real.exp a) (Iic a) a := by
    simpa only [zero_sub] using
      (((hasDerivAt_const a (1 : ℝ)).sub (Real.hasDerivAt_exp a)).hasDerivWithinAt).congr_of_mem
        hvalue self_mem_Iic
  have huniq := uniqueDiffWithinAt_Iic a
  have he := (hfd.hasDerivAt.hasDerivWithinAt.derivWithin huniq).symm.trans (hp.derivWithin huniq)
  exact hfd.hasDerivAt.congr_deriv he

/-- The premium candidate satisfies smooth fit in diffusion time and
log-stock coordinates at every positive maturity. -/
theorem hasDerivAt_premiumPutLogStock_at_boundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (premiumPutLogStock p b s) (-Real.exp (logStockBoundary p b s))
      (logStockBoundary p b s) :=
  hasDerivAt_premiumPutLogStock_smoothFit hb hs fun _ ht _ hx ↦
    heatPremiumPut_eq_payoff_of_logBoundary_le hb ht hx

end AmericanPut
