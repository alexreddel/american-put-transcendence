import AmericanPut.Analysis.GlobalContinuation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # The spatial kernel in the American put price transform -/

namespace AmericanPut

open Complex Set

/-- The entire kernel obtained by solving the transformed heat equation in space. -/
noncomputable def priceSpatialKernelSeries (d : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun n ↦ (d : ℂ) ^ (2 * n + 1) / (↑(2 * n + 1).factorial : ℂ)

noncomputable def priceSpatialKernel (d : ℝ) (s : ℂ) : ℂ :=
  (priceSpatialKernelSeries d).sum s

theorem priceSpatialKernel_eq_tsum (d : ℝ) (s : ℂ) :
    priceSpatialKernel d s = ∑' n : ℕ, (d : ℂ) ^ (2 * n + 1) /
      (↑(2 * n + 1).factorial : ℂ) * s ^ n := by
  exact FormalMultilinearSeries.ofScalars_sum_eq _ _

theorem priceSpatialKernelSeries_radius (d : ℝ) : (priceSpatialKernelSeries d).radius = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  let k := Real.sqrt ((r : ℝ) + 1)
  have hk : 0 < k := Real.sqrt_pos.mpr (by positivity)
  have hk₂ : k ^ 2 = (r : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hmajor := (Real.hasSum_sinh (|d| * k)).summable.div_const k
  refine Summable.of_norm_bounded hmajor (fun n ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [priceSpatialKernelSeries, FormalMultilinearSeries.ofScalars_norm, norm_div,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  have hk' : (r : ℝ) ≤ k ^ 2 := by rw [hk₂]; linarith
  calc
    _ ≤ |d| ^ (2 * n + 1) / (↑(2 * n + 1).factorial : ℝ) * (k ^ 2) ^ n := by
      gcongr
    _ = _ := by
      rw [mul_pow, pow_add k, pow_one, pow_mul k]
      field_simp

theorem analyticOnNhd_priceSpatialKernel (d : ℝ) :
    AnalyticOnNhd ℂ (priceSpatialKernel d) univ := by
  have hr := priceSpatialKernelSeries_radius d
  have h := (priceSpatialKernelSeries d).hasFPowerSeriesOnBall (show 0 < (priceSpatialKernelSeries d).radius by
    rw [hr]; exact WithTop.top_pos)
  change AnalyticOnNhd ℂ (priceSpatialKernelSeries d).sum univ
  simpa only [hr, Metric.eball_top] using h.analyticOnNhd

@[simp] theorem priceSpatialKernel_zero (d : ℝ) : priceSpatialKernel d 0 = (d : ℂ) := by
  change FormalMultilinearSeries.ofScalarsSum _ (0 : ℂ) = _
  rw [FormalMultilinearSeries.ofScalarsSum_zero]
  simp

theorem priceSpatialKernel_eq_sinh_div (d : ℝ) {z : ℂ} (hz : z ≠ 0) :
    priceSpatialKernel d (z ^ 2) = sinh ((d : ℂ) * z) / z := by
  rw [priceSpatialKernel_eq_tsum, sinh_eq_tsum, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  rw [mul_pow, pow_add z, pow_one, pow_mul z]
  field_simp

/-- On the negative Laplace cut the spatial kernel is the entire sine multiplier. -/
noncomputable def priceJumpMultiplier (d : ℝ) (z : ℂ) : ℂ := priceSpatialKernel d (-z)

theorem analyticOnNhd_priceJumpMultiplier (d : ℝ) :
    AnalyticOnNhd ℂ (priceJumpMultiplier d) univ :=
  (analyticOnNhd_priceSpatialKernel d).comp analyticOnNhd_id.neg (mapsTo_univ _ _)

@[simp] theorem priceJumpMultiplier_zero (d : ℝ) : priceJumpMultiplier d 0 = (d : ℂ) := by
  simp [priceJumpMultiplier]

theorem priceJumpMultiplier_eq_sin_div (d : ℝ) {x : ℝ} (hx : 0 < x) :
    priceJumpMultiplier d (x : ℂ) = (Real.sin (d * Real.sqrt x) / Real.sqrt x : ℝ) := by
  let z : ℂ := (Real.sqrt x : ℂ) * I
  have hs : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by exact_mod_cast Real.sq_sqrt hx.le
  have hz : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne') I_ne_zero
  have hsq : z ^ 2 = -(x : ℂ) := by dsimp [z]; rw [mul_pow, hs, I_sq, mul_neg_one]
  rw [priceJumpMultiplier, ← hsq, priceSpatialKernel_eq_sinh_div d hz]
  dsimp [z]
  rw [← mul_assoc, sinh_mul_I]
  push_cast
  field_simp [ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne', I_ne_zero]

/-- The half-line Dirichlet Green kernel in the square-root coordinate. -/
noncomputable def priceDirichletGreen (d v : ℝ) (z : ℂ) : ℂ :=
  (∫ a in |d - v|..d + v, exp (-z * (a : ℂ))) / 2

theorem priceDirichletGreen_eq (d v : ℝ) {z : ℂ} (hz : z ≠ 0) :
    priceDirichletGreen d v z =
      (exp (-z * (|d - v| : ℝ)) - exp (-z * (↑(d + v) : ℂ))) / (2 * z) := by
  rw [priceDirichletGreen, integral_exp_mul_complex (neg_ne_zero.mpr hz)]
  field_simp
  ring

theorem priceDirichletGreen_unitInterval (d v : ℝ) (z : ℂ) :
    priceDirichletGreen d v z =
      ((d + v - |d - v| : ℝ) : ℂ) / 2 *
        ∫ w in (0 : ℝ)..1, exp (-z * (↑((d + v - |d - v|) * w + |d - v|) : ℂ)) := by
  have h := intervalIntegral.smul_integral_comp_mul_add
    (f := fun a : ℝ ↦ exp (-z * (a : ℂ))) (a := (0 : ℝ)) (b := 1)
    (d + v - |d - v|) |d - v|
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, Complex.real_smul] at h
  rw [priceDirichletGreen, ← h]
  ring

theorem continuous_priceDirichletGreen (d : ℝ) :
    Continuous (fun w : ℂ × ℝ ↦ priceDirichletGreen d w.2 w.1) := by
  simp_rw [priceDirichletGreen_unitInterval]
  apply Continuous.mul (by fun_prop)
  exact continuousOn_univ.mp (continuousOn_intervalIntegral_closed isClosed_univ (by
    unfold Function.uncurry
    fun_prop))

theorem analyticOnNhd_priceDirichletGreen (d v : ℝ) :
    AnalyticOnNhd ℂ (priceDirichletGreen d v) univ := by
  apply (analyticOnNhd_intervalIntegral (a := |d - v|) (b := d + v) isOpen_univ
    (F := fun (z : ℂ) (a : ℝ) ↦ exp (-z * (a : ℂ))) (by unfold Function.uncurry; fun_prop)
    (fun _ _ _ _ ↦ by fun_prop)).div_const

theorem norm_priceDirichletGreen_le_exp {d v R : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hR : 0 ≤ R) {z : ℂ} (hz : -R ≤ z.re) :
    ‖priceDirichletGreen d v z‖ ≤ min d v * Real.exp (R * (d + v)) := by
  have hle : |d - v| ≤ d + v := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (R * (d + v)))
    (f := fun a : ℝ ↦ exp (-z * (a : ℂ))) (a := |d - v|) (b := d + v) (by
      intro a ha
      rw [uIoc_of_le hle] at ha
      rw [norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact Real.exp_le_exp.mpr
        (mul_le_mul (neg_le_of_neg_le hz) ha.2 ((abs_nonneg _).trans ha.1.le) hR))
  rw [priceDirichletGreen, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num,
    div_le_iff₀ (by norm_num)]
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
  rcases le_total d v with h₁ | h₁
  · rw [min_eq_left h₁, abs_of_nonpos (sub_nonpos.mpr h₁)]
    rw [abs_of_nonpos (sub_nonpos.mpr h₁)] at h
    exact h.trans_eq (by ring)
  · rw [min_eq_right h₁, abs_of_nonneg (sub_nonneg.mpr h₁)]
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at h
    exact h.trans_eq (by ring)

theorem norm_priceDirichletGreen_le {d v : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v)
    {z : ℂ} (hz : 0 ≤ z.re) : ‖priceDirichletGreen d v z‖ ≤ min d v := by
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    norm_priceDirichletGreen_le_exp (R := 0) hd hv le_rfl (by simpa only [neg_zero] using hz)

/-- The Green kernel separates into a decaying homogeneous solution and the
kernel for the spatial initial value problem. -/
theorem priceDirichletGreen_eq_spatialKernel (d v : ℝ) {z : ℂ} (hz : z ≠ 0) :
    priceDirichletGreen d v z = exp (-z * (v : ℂ)) * priceSpatialKernel d (z ^ 2) -
      if v ≤ d then priceSpatialKernel (d - v) (z ^ 2) else 0 := by
  rw [priceDirichletGreen_eq d v hz, priceSpatialKernel_eq_sinh_div d hz]
  by_cases hv : v ≤ d
  · rw [ite_eq_left hv, abs_of_nonneg (sub_nonneg.mpr hv), priceSpatialKernel_eq_sinh_div (d - v) hz]
    simp only [ofReal_sub, ofReal_add, Complex.sinh]
    rw [show -z * ((d : ℂ) + (v : ℂ)) = -z * v + -((d : ℂ) * z) by ring, exp_add,
      show ((d : ℂ) - (v : ℂ)) * z = -z * v + (d : ℂ) * z by ring, exp_add,
      show -z * ((d : ℂ) - (v : ℂ)) = -(((d : ℂ) - (v : ℂ)) * z) by ring]
    field_simp
    ring
  · rw [ite_eq_right hv, abs_of_neg (sub_neg.mpr (lt_of_not_ge hv))]
    simp only [ofReal_neg, ofReal_sub, ofReal_add, sub_zero, Complex.sinh]
    rw [show -z * -((d : ℂ) - (v : ℂ)) = -z * v + (d : ℂ) * z by ring, exp_add,
      show -z * ((d : ℂ) + (v : ℂ)) = -z * v + -((d : ℂ) * z) by ring, exp_add]
    field_simp

/-- Subtracting opposite banks removes the spatial initial-value kernel. -/
theorem priceDirichletGreen_sub_of_sq_eq (d v : ℝ) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hs : w ^ 2 = z ^ 2) :
    priceDirichletGreen d v z - priceDirichletGreen d v w =
      priceSpatialKernel d (z ^ 2) * (exp (-z * (v : ℂ)) - exp (-w * (v : ℂ))) := by
  rw [priceDirichletGreen_eq_spatialKernel d v hz, priceDirichletGreen_eq_spatialKernel d v hw, hs]
  ring

/-- An additive remainder that has equal values on the two banks contributes no jump. -/
theorem priceBanksJump_eq_mul (d : ℝ) (G : Bool → ℂ → ℂ) (R : ℂ → ℂ) (x : ℝ) :
    gapBanksJump (fun upper s ↦ priceSpatialKernel d (gapBankArgument upper s) * G upper s +
      R (gapBankArgument upper s)) x = priceJumpMultiplier d (x : ℂ) * gapBanksJump G x := by
  by_cases hx : 0 ≤ x
  · simp [gapBanksJump, hx, gapBankArgument, priceJumpMultiplier]
    ring
  · simp [gapBanksJump, hx]

end AmericanPut
