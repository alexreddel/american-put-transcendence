import AmericanPut.Analysis.HeatTailPotential
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Expiry extension of the normalized premium price

The Gaussian premium formula applies at positive times. At time zero the
normalized price is the weighted intrinsic payoff.
-/

namespace AmericanPut

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

set_option maxHeartbeats 600000

/-- The normalized premium price with its financial value at expiry. -/
noncomputable def heatPremiumPutWithExpiry (p : Parameters) (b : ℝ → ℝ) (t X : ℝ) : ℝ :=
  if 0 < t then heatPremiumPut p b t X else heatPayoff p 0 X

theorem heatPremiumPutWithExpiry_of_pos (p : Parameters) (b : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (X : ℝ) :
    heatPremiumPutWithExpiry p b t X = heatPremiumPut p b t X := by
  simp [heatPremiumPutWithExpiry, ht]

@[simp] theorem heatPremiumPutWithExpiry_zero (p : Parameters) (b : ℝ → ℝ) (X : ℝ) :
    heatPremiumPutWithExpiry p b 0 X = heatPayoff p 0 X := by
  simp [heatPremiumPutWithExpiry]

/-- A continuous extension of the normalized log boundary to all real times. -/
noncomputable def extendedLogBoundary (p : Parameters) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  mu p - extendedBoundaryGap p b t

theorem continuous_extendedLogBoundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : Continuous (extendedLogBoundary p b) :=
  continuous_const.sub (continuous_extendedBoundaryGap hb)

theorem extendedLogBoundary_eq (p : Parameters) (b : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    extendedLogBoundary p b t = logBoundary p b t := by
  rw [extendedLogBoundary, extendedBoundaryGap_eq ht, boundaryGap, sub_sub_cancel]

/-- The two opposite tails add to the full exponential heat evolution. -/
theorem heatGaussianTail_add_reflected {t : ℝ} (ht : 0 < t) (z c x : ℝ) :
    heatGaussianTail z c t x + heatGaussianTail (-z) (-c) t (-x) =
      Real.exp (z * x + z ^ 2 * t) := by
  let f := fun Y : ℝ ↦ Real.exp (z * Y) * heatGaussian t (x - Y)
  have hf : Integrable f := by
    have he (Y : ℝ) : heatGaussian t (x - Y) = heatGaussian t (Y - x) := by
      rw [← neg_sub, heatGaussian_neg]
    simpa only [f, he] using integrable_exp_mul_heatGaussian ht z x
  have hU : heatGaussianTail z c t x = ∫ Y in Ici c, f Y :=
    heatGaussianTail_eq_integral ht z c x
  have hL : heatGaussianTail (-z) (-c) t (-x) = ∫ Y in Iio c, f Y := by
    have hneg := integral_comp_neg_Ioi (-c) f
    rw [neg_neg] at hneg
    rw [← integral_Iic_eq_integral_Iio, ← hneg, ← integral_Ici_eq_integral_Ioi,
      heatGaussianTail_eq_integral ht]
    apply setIntegral_congr_fun measurableSet_Ici
    intro Y _
    dsimp [f]
    rw [neg_mul, mul_neg, show -x - Y = -(x - -Y) by ring, heatGaussian_neg]
  rw [hU, hL, ← compl_Ici, integral_add_compl measurableSet_Ici hf]
  have he (Y : ℝ) : heatGaussian t (x - Y) = heatGaussian t (Y - x) := by
    rw [← neg_sub, heatGaussian_neg]
  simpa only [f, he] using integral_exp_mul_heatGaussian ht z x

/-- The initial heat evolution with the time-zero payoff specified separately. -/
noncomputable def heatInitialEvolution (p : Parameters) (t x : ℝ) : ℝ :=
  if 0 < t then heatGaussianTail (rho p) 0 t x - heatGaussianTail (-1) 0 t x else heatPayoff p 0 x

theorem heatPremiumPutWithExpiry_eq_tailPotential {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    heatPremiumPutWithExpiry p b t x = heatInitialEvolution p t x +
      (1 - rho p ^ 2) * heatTailPotential (rho p) (extendedLogBoundary p b) t x := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · simp [heatInitialEvolution, heatTailPotential]
  rw [heatPremiumPutWithExpiry_of_pos p b ht' x, heatPremiumPut_eq_heatPotential hb ht',
    heatInitialEvolution, ite_eq_left ht']
  have hinit : (∫ Y : ℝ, heatPayoff p 0 Y * heatGaussian t (x - Y)) =
      heatGaussianTail (rho p) 0 t x - heatGaussianTail (-1) 0 t x := by
    rw [heatGaussianTail_eq_integral ht', heatGaussianTail_eq_integral ht']
    have hi (z : ℝ) : Integrable (fun Y ↦ Real.exp (z * Y) * heatGaussian t (x - Y)) := by
      have he (Y : ℝ) : heatGaussian t (x - Y) = heatGaussian t (Y - x) := by
        rw [← neg_sub, heatGaussian_neg]
      simpa only [he] using integrable_exp_mul_heatGaussian ht' z x
    rw [← integral_sub (hi (rho p)).integrableOn (hi (-1)).integrableOn,
      ← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro Y
    by_cases hY : Y ∈ Ici (0 : ℝ)
    · rw [indicator_of_mem hY]
      change heatPayoff p 0 Y * heatGaussian t (x - Y) = _
      rw [heatPayoff_eq_of_nonneg hY]
      simp only [zero_add, zero_sub, neg_one_mul, sub_mul]
    · rw [indicator_of_notMem hY]
      change heatPayoff p 0 Y * heatGaussian t (x - Y) = 0
      rw [heatPayoff_zero_of_nonpos (le_of_not_ge hY), zero_mul]
  rw [hinit]
  congr 2
  let F := fun s : ℝ ↦ Real.exp s *
    heatTailExtension (rho p) (extendedLogBoundary p b s) (t - s) x
  calc
    _ = ∫ s in (0 : ℝ)..t, F (t - s) := by
      rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      dsimp [F]
      rw [extendedLogBoundary_eq p b (sub_nonneg.mpr hs.2.le), sub_sub_cancel,
        heatTailExtension_of_pos _ _ _ hs.1, heatGaussianTail_eq_integral hs.1]
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
      rfl

private theorem norm_normalCDF_sub_le (a b : ℝ) :
    ‖normalCDF a - normalCDF b‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ‖a - b‖ := by
  apply (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hasDerivAt_normalCDF x).differentiableAt) _ (mem_univ b) (mem_univ a)
  intro x _
  rw [(hasDerivAt_normalCDF x).deriv, Real.norm_eq_abs,
    abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

private theorem tendsto_heatInitialEvolution_at_strike (p : Parameters) :
    Tendsto (fun q : ℝ × ℝ ↦ heatInitialEvolution p q.1 q.2)
      (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)] ((0 : ℝ), (0 : ℝ))) (𝓝 0) := by
  let S := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  let l := 𝓝[S] ((0 : ℝ), (0 : ℝ))
  let E (z : ℝ) (q : ℝ × ℝ) := Real.exp (z * q.2 + z ^ 2 * q.1)
  let A (z : ℝ) (q : ℝ × ℝ) := (q.2 + 2 * z * q.1) / Real.sqrt (2 * q.1)
  let C := (Real.sqrt (2 * Real.pi))⁻¹
  have hE (z : ℝ) : Tendsto (E z) l (𝓝 1) := by
    have hh : Continuous (E z) := by dsimp [E]; fun_prop
    simpa [E] using (hh.continuousAt.tendsto (x := ((0 : ℝ), (0 : ℝ)))).mono_left nhdsWithin_le_nhds
  have hS : Tendsto (fun q : ℝ × ℝ ↦ Real.sqrt (2 * q.1)) l (𝓝 0) := by
    have hh : Continuous (fun q : ℝ × ℝ ↦ Real.sqrt (2 * q.1)) := by fun_prop
    simpa using (hh.continuousAt.tendsto (x := ((0 : ℝ), (0 : ℝ)))).mono_left nhdsWithin_le_nhds
  have hE' := (hE (rho p)).sub (hE (-1))
  rw [sub_self] at hE'
  have hb : Tendsto (fun q ↦ ‖E (rho p) q - E (-1) q‖ + E (-1) q *
      (C * |rho p + 1| * Real.sqrt (2 * q.1))) l (𝓝 0) := by
    simpa only [norm_zero, mul_zero, zero_add] using
      hE'.norm.add ((hE (-1)).mul (hS.const_mul (C * |rho p + 1|)))
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [self_mem_nhdsWithin (s := S)] with q hq
  have hq₁ : 0 < q.1 := hq.1
  have hs : 0 < 2 * q.1 := by positivity
  have harg : A (rho p) q - A (-1) q = (rho p + 1) * Real.sqrt (2 * q.1) := by
    dsimp [A]
    rw [← sub_div]
    apply (div_eq_iff (Real.sqrt_pos.mpr hs).ne').2
    rw [mul_assoc (rho p + 1), ← pow_two, Real.sq_sqrt hs.le]
    ring
  have hdiff : ‖normalCDF (A (rho p) q) - normalCDF (A (-1) q)‖ ≤
      C * |rho p + 1| * Real.sqrt (2 * q.1) := by
    apply (norm_normalCDF_sub_le _ _).trans_eq
    rw [harg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_assoc _ _ _).symm
  have hΦ : ‖normalCDF (A (rho p) q)‖ ≤ 1 := by
    unfold normalCDF
    rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  have he : 0 < E (-1) q := Real.exp_pos _
  rw [show heatInitialEvolution p q.1 q.2 =
      (E (rho p) q - E (-1) q) * normalCDF (A (rho p) q) +
        E (-1) q * (normalCDF (A (rho p) q) - normalCDF (A (-1) q)) by
      simp only [heatInitialEvolution, ite_eq_left hq₁, heatGaussianTail, E, A, sub_zero]
      ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs (E (-1) q), abs_of_pos he]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hΦ) (mul_le_mul_of_nonneg_left hdiff he.le)

private theorem tendsto_heatInitialEvolution_pos_side (p : Parameters) (x : ℝ) :
    Tendsto (fun q : ℝ × ℝ ↦ heatInitialEvolution p q.1 q.2)
      (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)] ((0 : ℝ), x)) (𝓝 (heatPayoff p 0 x)) := by
  let S := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  let l := 𝓝[S] ((0 : ℝ), x)
  have ht (z : ℝ) {y : ℝ → ℝ} (hy : Continuous y) (hxy : y x < 0) :
      Tendsto (fun q : ℝ × ℝ ↦ heatGaussianTail z 0 q.1 (y q.2)) l (𝓝 0) := by
    have H := continuousAt_heatTailExtension z (t := 0) (c := 0) (x := y x) (fun _ ↦ hxy)
    have hmap : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1, (0 : ℝ), y q.2)) ((0 : ℝ), x) := by
      fun_prop
    have h : Tendsto (fun q : ℝ × ℝ ↦ heatTailExtension z 0 q.1 (y q.2)) l (𝓝 0) := by
      have hh := (H.comp (x := ((0 : ℝ), x)) hmap).tendsto.mono_left
        (nhdsWithin_le_nhds (s := S))
      simpa only [Function.comp_def, heatTailExtension_of_nonpos z 0 _ le_rfl] using hh
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := S)] with q hq
    exact heatTailExtension_of_pos z 0 (y q.2) hq.1
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [heatPayoff_zero_of_nonpos hx.le]
    have h := (ht (rho p) continuous_id hx).sub (ht (-1) continuous_id hx)
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := S)] with q hq
    exact (ite_eq_left (show 0 < q.1 from hq.1)).symm
  · rw [heatPayoff_zero_of_nonpos le_rfl]
    exact tendsto_heatInitialEvolution_at_strike p
  · rw [heatPayoff_eq_of_nonneg hx.le, zero_add, zero_sub]
    have hL (z : ℝ) := ht (-z) (continuous_id.neg) (neg_lt_zero.mpr hx)
    have hE (z : ℝ) : Tendsto (fun q : ℝ × ℝ ↦ Real.exp (z * q.2 + z ^ 2 * q.1)) l
        (𝓝 (Real.exp (z * x))) := by
      have h : Continuous (fun q : ℝ × ℝ ↦ Real.exp (z * q.2 + z ^ 2 * q.1)) := by fun_prop
      simpa only [mul_zero, add_zero] using
        (h.continuousAt.tendsto (x := ((0 : ℝ), x))).mono_left nhdsWithin_le_nhds
    have h := ((hE (rho p)).sub (hL (rho p))).sub ((hE (-1)).sub (hL (-1)))
    simp only [sub_zero, neg_one_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := S)] with q hq
    have hq' : 0 < q.1 := hq.1
    have hR := eq_sub_of_add_eq (heatGaussianTail_add_reflected hq' (rho p) 0 q.2)
    have hN := eq_sub_of_add_eq (heatGaussianTail_add_reflected hq' (-1) 0 q.2)
    simp only [heatInitialEvolution, ite_eq_left hq', Pi.neg_apply, id_eq, neg_zero, neg_one_mul] at hR hN ⊢
    rw [hR, hN]

theorem continuousOn_heatInitialEvolution (p : Parameters) :
    ContinuousOn (fun q : ℝ × ℝ ↦ heatInitialEvolution p q.1 q.2) (Ici 0 ×ˢ univ) := by
  rintro ⟨t,x⟩ ht
  have ht₀ : 0 ≤ t := ht.1
  rcases eq_or_lt_of_le ht₀ with rfl | ht'
  · have hS : Ici (0 : ℝ) ×ˢ (univ : Set ℝ) =
        (Ioi 0 ×ˢ univ) ∪ (({0} : Set ℝ) ×ˢ univ) := by
      ext q
      simp only [mem_prod, mem_union, mem_Ici, mem_Ioi, mem_univ, and_true, mem_singleton_iff]
      exact le_iff_lt_or_eq.trans (by rw [eq_comm])
    rw [hS, continuousWithinAt_union]
    have he : heatInitialEvolution p 0 x = heatPayoff p 0 x := by simp [heatInitialEvolution]
    constructor
    · simpa only [ContinuousWithinAt, he] using tendsto_heatInitialEvolution_pos_side p x
    · have hcont : Continuous (fun q : ℝ × ℝ ↦ heatPayoff p 0 q.2) := by
        unfold heatPayoff
        fun_prop
      apply hcont.continuousAt.continuousWithinAt.congr ?_ ?_
      · intro q hq
        rw [show q.1 = 0 from hq.1]
        simp [heatInitialEvolution]
      · exact he
  · apply ContinuousAt.continuousWithinAt
    have h (z : ℝ) : ContinuousAt (fun q : ℝ × ℝ ↦ heatTailExtension z 0 q.1 q.2) (t,x) := by
      have h₀ := continuousAt_heatTailExtension z (t := t) (c := 0) (x := x)
        (fun he ↦ (ht'.ne' he).elim)
      exact h₀.comp (x := (t,x)) (show ContinuousAt (fun q : ℝ × ℝ ↦ (q.1,(0 : ℝ),q.2)) (t,x) by fun_prop)
    apply ((h (rho p)).sub (h (-1))).congr
    filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt ht'] with q hq
    simp [heatInitialEvolution, hq, heatTailExtension_of_pos]

/-- The normalized price is continuous through expiry. -/
theorem continuousOn_heatPremiumPutWithExpiry {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) :
    ContinuousOn (fun q : ℝ × ℝ ↦ heatPremiumPutWithExpiry p b q.1 q.2) (Ici 0 ×ˢ univ) := by
  refine ((continuousOn_heatInitialEvolution p).add
    ((continuousOn_heatTailPotential (rho p) (continuous_extendedLogBoundary hb)).const_mul
      (1 - rho p ^ 2))).congr ?_
  intro q hq
  exact heatPremiumPutWithExpiry_eq_tailPotential hb hq.1 q.2

end AmericanPut
