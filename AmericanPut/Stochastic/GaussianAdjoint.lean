import AmericanPut.Analysis.RealHeatApproximation

/-! # Adjoint Gaussian tests for the discounted log-price equation -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

/-- The discounted log-price transition density from `x` to `y` over `T - t`. -/
noncomputable def adjointPutKernel (k x T y t : ℝ) : ℝ :=
  Real.exp (-k * (T - t)) * heatGaussian (T - t) (y - (x + (k - 1) * (T - t)))

theorem adjointPutKernel_nonneg (k x T y t : ℝ) : 0 ≤ adjointPutKernel k x T y t :=
  mul_nonneg (Real.exp_pos _).le (heatGaussian_nonneg _ _)

theorem adjointPutKernel_contDiffAt (k x T : ℝ) {y t : ℝ} (ht : t < T) :
    ContDiffAt ℝ ∞ (Function.uncurry (adjointPutKernel k x T)) (y, t) := by
  change ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ Real.exp (-k * (T - z.2)) *
    ((Real.sqrt (4 * Real.pi * (T - z.2)))⁻¹ *
      Real.exp (-((z.1 - (x + (k - 1) * (T - z.2))) ^ 2) / (4 * (T - z.2))))) (y, t)
  have hv : 0 < T - t := sub_pos.mpr ht
  fun_prop (disch := positivity)

private theorem adjointPutKernel_exp_mul (k x T y : ℝ) {t : ℝ} (ht : t < T) :
    adjointPutKernel k x T y t =
      Real.exp ((k - 1) / 2 * (y - x) - (k + (k - 1) ^ 2 / 4) * (T - t)) *
        heatGaussian (T - t) (y - x) := by
  let s := T - t
  let d := k - 1
  let z := y - x
  have hs : 0 < s := sub_pos.mpr ht
  have he : -k * s - (z - d * s) ^ 2 / (4 * s) =
      d / 2 * z - (k + d ^ 2 / 4) * s - z ^ 2 / (4 * s) := by
    field_simp [hs.ne']
    ring
  change Real.exp (-k * s) * heatGaussian s (y - (x + d * s)) = _
  rw [show y - (x + d * s) = z - d * s by dsimp [z]; ring]
  change Real.exp (-k * s) * heatGaussian s (z - d * s) =
    Real.exp (d / 2 * z - (k + d ^ 2 / 4) * s) * heatGaussian s z
  simp only [heatGaussian]
  rw [mul_left_comm (Real.exp (-k * s)), mul_left_comm (Real.exp (d / 2 * z - _)),
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  simpa only [sub_eq_add_neg, neg_div] using he

theorem adjointPutKernel_deriv_space (k x T y t : ℝ) :
    deriv (fun u ↦ adjointPutKernel k x T u t) y =
      -((y - (x + (k - 1) * (T - t))) / (2 * (T - t))) * adjointPutKernel k x T y t := by
  let s := T - t
  let m := x + (k - 1) * s
  have h := ((hasDerivAt_heatGaussian_space s (y - m)).comp y
    ((hasDerivAt_id y).sub_const m)).const_mul (Real.exp (-k * s))
  change deriv (fun u ↦ Real.exp (-k * s) * heatGaussian s (u - m)) y =
    -((y - m) / (2 * s)) * (Real.exp (-k * s) * heatGaussian s (y - m))
  rw [show deriv (fun u ↦ Real.exp (-k * s) * heatGaussian s (u - m)) y =
    Real.exp (-k * s) * (-((y - m) / (2 * s)) * heatGaussian s (y - m) * 1) from h.deriv]
  ring

theorem adjointPutKernel_deriv_space₂ (k x T y t : ℝ) :
    deriv (deriv (fun u ↦ adjointPutKernel k x T u t)) y =
      (((y - (x + (k - 1) * (T - t))) ^ 2 / (4 * (T - t) ^ 2)) -
        1 / (2 * (T - t))) * adjointPutKernel k x T y t := by
  let s := T - t
  let m := x + (k - 1) * s
  have h₁ (u : ℝ) : deriv (fun v ↦ adjointPutKernel k x T v t) u =
      Real.exp (-k * s) * deriv (heatGaussian s) (u - m) := by
    rw [adjointPutKernel_deriv_space, (hasDerivAt_heatGaussian_space s (u - m)).deriv]
    simp only [adjointPutKernel, s, m]
    ring
  rw [show deriv (fun v ↦ adjointPutKernel k x T v t) =
    (fun u ↦ Real.exp (-k * s) * deriv (heatGaussian s) (u - m)) from funext h₁]
  have h := ((hasDerivAt_heatGaussian_space₂ s (y - m)).comp y
    ((hasDerivAt_id y).sub_const m)).const_mul (Real.exp (-k * s))
  change deriv (fun u ↦ Real.exp (-k * s) * deriv (heatGaussian s) (u - m)) y =
    ((y - m) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) *
      (Real.exp (-k * s) * heatGaussian s (y - m))
  rw [show deriv (fun u ↦ Real.exp (-k * s) * deriv (heatGaussian s) (u - m)) y =
    Real.exp (-k * s) * (((y - m) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) *
      heatGaussian s (y - m) * 1) from h.deriv]
  ring

theorem adjointPutKernel_equation (k x T y : ℝ) {t : ℝ} (ht : t < T) :
    deriv (adjointPutKernel k x T y) t +
      deriv (deriv (fun u ↦ adjointPutKernel k x T u t)) y -
      (k - 1) * deriv (fun u ↦ adjointPutKernel k x T u t) y -
      k * adjointPutKernel k x T y t = 0 := by
  let s := T - t
  let d := k - 1
  let z := y - x
  let c := k + d ^ 2 / 4
  have hs : 0 < s := sub_pos.mpr ht
  have htime : HasDerivAt (fun v : ℝ ↦ T - v) (-1) t := by
    simpa only [sub_eq_add_neg] using (hasDerivAt_neg' t).const_add T
  have hE' := ((htime.const_mul (-c)).const_add (d / 2 * z)).exp
  have hE : HasDerivAt (fun v : ℝ ↦ Real.exp (d / 2 * z - c * (T - v)))
      (Real.exp (d / 2 * z - c * s) * c) t := by
    convert hE' using 1 <;> simp [s, sub_eq_add_neg]
  have hG := (hasDerivAt_heatGaussian_time hs z).comp t htime
  have hprod := hE.mul hG
  have hEq : (fun v : ℝ ↦ Real.exp (d / 2 * z - c * (T - v)) *
      heatGaussian (T - v) z) =ᶠ[𝓝 t] adjointPutKernel k x T y := by
    filter_upwards [gt_mem_nhds ht] with v hv
    exact (adjointPutKernel_exp_mul k x T y hv).symm
  have hbase : Real.exp (d / 2 * z - c * s) * heatGaussian s z = adjointPutKernel k x T y t :=
    (adjointPutKernel_exp_mul k x T y ht).symm
  have hder := hprod.deriv
  change deriv (fun v : ℝ ↦ Real.exp (d / 2 * z - c * (T - v)) *
      heatGaussian (T - v) z) t = _ at hder
  rw [hEq.symm.deriv_eq, hder, adjointPutKernel_deriv_space₂,
    adjointPutKernel_deriv_space]
  change Real.exp (d / 2 * z - c * s) * c * heatGaussian s z +
      Real.exp (d / 2 * z - c * s) * (((z ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) *
        heatGaussian s z) * (-1)) + _ - _ - _ = _
  rw [show Real.exp (d / 2 * z - c * s) * c * heatGaussian s z +
        Real.exp (d / 2 * z - c * s) * (((z ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) *
          heatGaussian s z) * (-1)) = (c - z ^ 2 / (4 * s ^ 2) + 1 / (2 * s)) *
            (Real.exp (d / 2 * z - c * s) * heatGaussian s z) by ring,
    hbase]
  have hz : y - (x + (k - 1) * (T - t)) = z - d * s := by dsimp [z, d, s]; ring
  rw [hz]
  change _ + _ - d * _ - k * _ = _
  dsimp only [c]
  field_simp [hs.ne']
  ring

/-- Rescaling an adjoint convolution reduces it to an integral against one fixed Gaussian. -/
theorem adjointPutKernel_integral (k x T : ℝ) {t : ℝ} (ht : t < T) (f : ℝ → ℝ) :
    (∫ y : ℝ, f y * adjointPutKernel k x T y t) =
      Real.exp (-k * (T - t)) * ∫ z : ℝ,
        f (x + (k - 1) * (T - t) + Real.sqrt (T - t) * z) * heatGaussian 1 z := by
  let s := T - t
  let m := x + (k - 1) * s
  have hs : 0 < s := sub_pos.mpr ht
  have hS := Real.sqrt_pos.mpr hs
  let F (y : ℝ) := f y * heatGaussian s (y - m)
  have hscale : (∫ y : ℝ, F y) = Real.sqrt s * ∫ z : ℝ, F (Real.sqrt s * z + m) := by
    rw [Measure.integral_comp_mul_left (fun y ↦ F (y + m)), integral_add_right_eq_self F,
      abs_of_pos (inv_pos.mpr hS), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul]
  calc
    (∫ y : ℝ, f y * adjointPutKernel k x T y t) = Real.exp (-k * s) * ∫ y : ℝ, F y := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      dsimp only [F, adjointPutKernel, m, s]
      ring
    _ = Real.exp (-k * s) * (Real.sqrt s * ∫ z : ℝ, F (Real.sqrt s * z + m)) := by rw [hscale]
    _ = _ := by
      congr 1
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with z
      dsimp only [F]
      rw [add_sub_cancel_right, mul_left_comm (Real.sqrt s),
        Analysis.heatGaussian_scale_sqrt hs, add_comm (Real.sqrt s * z) m]

theorem adjointPutKernel_integrable (k x T : ℝ) {t : ℝ} (ht : t < T) :
    Integrable (fun y ↦ adjointPutKernel k x T y t) := by
  have hs : 0 < T - t := sub_pos.mpr ht
  simpa only [zero_mul, Real.exp_zero, one_mul, adjointPutKernel] using
    (integrable_exp_mul_heatGaussian hs 0 (x + (k - 1) * (T - t))).const_mul
      (Real.exp (-k * (T - t)))

theorem adjointPutKernel_mass (k x T : ℝ) {t : ℝ} (ht : t < T) :
    (∫ y : ℝ, adjointPutKernel k x T y t) = Real.exp (-k * (T - t)) := by
  simp only [adjointPutKernel, integral_const_mul, integral_heatGaussian (sub_pos.mpr ht), mul_one]

end AmericanPut.Stochastic
