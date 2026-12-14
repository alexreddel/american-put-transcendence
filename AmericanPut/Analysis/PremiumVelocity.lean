import AmericanPut.Analysis.PremiumExpiry
import AmericanPut.Analysis.PremiumSmoothFit

/-!
# Time differentiation of the premium source

Inside the continuation region the zero-lag source vanishes. Differentiating
the Gaussian potential and then integrating by parts transfers the time
derivative to the moving exercise level, with an explicit term at expiry.
-/

namespace AmericanPut

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

private theorem tailPDF_heatTilt {t : ℝ} (ht : 0 < t) (z c x : ℝ) :
    Real.exp (z * x + z ^ 2 * t) *
      (gaussianPDFReal 0 1 ((x + 2 * z * t - c) / Real.sqrt (2 * t)) / Real.sqrt (2 * t)) =
        Real.exp (z * c) * heatGaussian t (x - c) := by
  let S := Real.sqrt (2 * t)
  have hA : HasDerivAt (fun y : ℝ ↦ (y + 2 * z * t - c) / S) (1 / S) x :=
    (((hasDerivAt_id x).add_const _).sub_const _).div_const _
  have hE : HasDerivAt (fun y : ℝ ↦ Real.exp (z * y + z ^ 2 * t))
      (Real.exp (z * x + z ^ 2 * t) * z) x := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id x).const_mul z).add_const (z ^ 2 * t)).exp
  have h := hE.mul ((hasDerivAt_normalCDF ((x + 2 * z * t - c) / S)).comp x hA)
  have h' := (hasDerivAt_heatGaussianTail_space ht z c x).unique h
  simp only [heatGaussianTail, S, Function.comp_apply, one_div] at h'
  rw [div_eq_mul_inv]
  linear_combination -h'

private theorem hasDerivAt_heatGaussianTail_lag_moving_cut (z x t : ℝ)
    {c : ℝ → ℝ} {s v : ℝ} (hs : s < t) (hc : HasDerivAt c v s) :
    HasDerivAt (fun r ↦ heatGaussianTail z (c r) (t - r) x)
      (-z ^ 2 * heatGaussianTail z (c s) (t - s) x +
        (-z + (x - c s) / (2 * (t - s)) - v) *
          (Real.exp (z * c s) * heatGaussian (t - s) (x - c s))) s := by
  let T := t - s
  let S := Real.sqrt (2 * T)
  let q := x + 2 * z * T - c s
  let d := -z + (x - c s) / (2 * T) - v
  have hT : 0 < T := sub_pos.mpr hs
  have h2T : 0 < 2 * T := mul_pos two_pos hT
  have hS : 0 < S := Real.sqrt_pos.mpr h2T
  have hS₂ : S ^ 2 = 2 * T := Real.sq_sqrt h2T.le
  have ht : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := by
    simpa only [id_eq, neg_one_mul, mul_one, sub_eq_add_neg] using
      ((hasDerivAt_id s).const_mul (-1 : ℝ)).const_add t
  have hDen : HasDerivAt (fun r : ℝ ↦ Real.sqrt (2 * (t - r))) (-1 / S) s := by
    have h := (ht.const_mul 2).sqrt h2T.ne'
    refine h.congr_deriv ?_
    change (2 * (-1)) / (2 * S) = -1 / S
    field_simp [hS.ne']
  have hNum : HasDerivAt (fun r ↦ x + 2 * z * (t - r) - c r) (-2 * z - v) s := by
    have h := ((ht.const_mul (2 * z)).const_add x).sub hc
    exact h.congr_deriv (by ring)
  have hQuot : HasDerivAt (fun r ↦ (x + 2 * z * (t - r) - c r) / Real.sqrt (2 * (t - r)))
      (d / S) s := by
    refine (hNum.div hDen hS.ne').congr_deriv ?_
    change ((-2 * z - v) * S - q * (-1 / S)) / S ^ 2 = d / S
    dsimp [q, d]
    rw [hS₂]
    field_simp [hT.ne', hS.ne']
    rw [hS₂]
    ring
  have hE : HasDerivAt (fun r ↦ Real.exp (z * x + z ^ 2 * (t - r)))
      (Real.exp (z * x + z ^ 2 * T) * (-z ^ 2)) s := by
    simpa only [T, mul_neg_one] using (((ht.const_mul (z ^ 2)).const_add (z * x)).exp)
  have h := hE.mul ((hasDerivAt_normalCDF (q / S)).comp s hQuot)
  refine h.congr_deriv ?_
  change Real.exp (z * x + z ^ 2 * T) * (-z ^ 2) * normalCDF (q / S) +
      Real.exp (z * x + z ^ 2 * T) * (gaussianPDFReal 0 1 (q / S) * (d / S)) =
        -z ^ 2 * heatGaussianTail z (c s) (t - s) x + d *
          (Real.exp (z * c s) * heatGaussian (t - s) (x - c s))
  have he := tailPDF_heatTilt hT z (c s) x
  change Real.exp (z * x + z ^ 2 * T) * (gaussianPDFReal 0 1 (q / S) / S) = _ at he
  rw [← he]
  change _ = -z ^ 2 * (Real.exp (z * x + z ^ 2 * T) * normalCDF (q / S)) + _
  ring

private theorem heatTailExtensionDx_of_pos (z c x : ℝ) {t : ℝ} (ht : 0 < t) :
    heatTailExtensionDx z c t x =
      z * heatGaussianTail z c t x + Real.exp (z * c) * heatGaussian t (x - c) := by
  change (if 0 < t then _ else 0) = _
  rw [ite_eq_left ht]
  rfl

private theorem heatTailExtensionDxx_of_pos (z c x : ℝ) {t : ℝ} (ht : 0 < t) :
    heatTailExtensionDxx z c t x =
      z ^ 2 * heatGaussianTail z c t x +
        (z - (x - c) / (2 * t)) * (Real.exp (z * c) * heatGaussian t (x - c)) := by
  change (if 0 < t then _ else 0) = _
  rw [ite_eq_left ht]
  rfl

private theorem continuousOn_tailPath {f : ℝ × ℝ × ℝ → ℝ} {c : ℝ → ℝ}
    (hc : Continuous c) {t x : ℝ} (hx : x < c t)
    (hf : ∀ {u a X : ℝ}, (u = 0 → X < a) → ContinuousAt f (u, a, X)) :
    ContinuousOn (fun r ↦ Real.exp r * f (t - r, c r, x)) (Icc 0 t) := by
  intro r _
  have hsep (h : t - r = 0) : x < c r := by rwa [← sub_eq_zero.mp h]
  have hpath : Continuous (fun r : ℝ ↦ (t - r, c r, x)) := by fun_prop
  have hp : ContinuousAt (fun r : ℝ ↦ (t - r, c r, x)) r := hpath.continuousAt
  have hh : ContinuousAt (fun r ↦ f (t - r, c r, x)) r :=
    (hf hsep).comp_of_eq (f := fun r ↦ (t - r, c r, x)) hp rfl
  exact (Real.continuous_exp.continuousAt.mul hh).continuousWithinAt

set_option maxHeartbeats 1000000 in
private theorem heatTailPotential_time_eq_boundaryVelocity {c : ℝ → ℝ} (hc : Continuous c)
    (z : ℝ) {t x : ℝ} (ht : 0 < t) (hx : x < c t)
    (hDiff : ∀ r ∈ Ioo 0 t, DifferentiableAt ℝ c r)
    (hI : IntervalIntegrable (deriv c) volume 0 t) :
    (∫ r in (0 : ℝ)..t, Real.exp r * heatTailExtensionDxx z (c r) (t - r) x) =
      heatTailPotential z c t x + heatGaussianTail z (c 0) t x -
        ∫ r in (0 : ℝ)..t, Real.exp (r + z * c r) * heatGaussian (t - r) (x - c r) * deriv c r := by
  let F := fun r ↦ Real.exp r * heatTailExtension z (c r) (t - r) x
  let D := fun r ↦ Real.exp r * heatTailExtensionDxx z (c r) (t - r) x
  let V := fun r ↦ Real.exp r * heatTailExtensionDx z (c r) (t - r) x - z * F r
  have hF : ContinuousOn F (Icc 0 t) :=
    continuousOn_tailPath hc hx (continuousAt_heatTailExtension z)
  have hD : ContinuousOn D (Icc 0 t) :=
    continuousOn_tailPath hc hx (continuousAt_heatTailExtensionDxx z)
  have hV : ContinuousOn V (Icc 0 t) :=
    (continuousOn_tailPath hc hx (continuousAt_heatTailExtensionDx z)).sub (hF.const_mul z)
  have hv (r : ℝ) (hr : r < t) :
      V r = Real.exp (r + z * c r) * heatGaussian (t - r) (x - c r) := by
    have ht' := sub_pos.mpr hr
    dsimp [V, F]
    rw [heatTailExtensionDx_of_pos _ _ _ ht', heatTailExtension_of_pos _ _ _ ht', Real.exp_add]
    ring
  have hderiv (r : ℝ) (hr : r ∈ Ioo 0 t) :
      HasDerivAt F (F r - D r - V r * deriv c r) r := by
    have h := (hasDerivAt_heatGaussianTail_lag_moving_cut z x t hr.2 (hDiff r hr).hasDerivAt)
    have h' := (Real.hasDerivAt_exp r).mul h
    have hEq : F =ᶠ[𝓝 r] fun r ↦ Real.exp r * heatGaussianTail z (c r) (t - r) x := by
      filter_upwards [Iio_mem_nhds hr.2] with u hu
      exact congrArg (Real.exp u * ·) (heatTailExtension_of_pos _ _ _ (sub_pos.mpr hu))
    refine (h'.congr_of_eventuallyEq hEq).congr_deriv ?_
    rw [hv r hr.2]
    unfold F D
    rw [heatTailExtension_of_pos _ _ _ (sub_pos.mpr hr.2),
      heatTailExtensionDxx_of_pos _ _ _ (sub_pos.mpr hr.2), Real.exp_add]
    ring
  have hiF : IntervalIntegrable F volume 0 t := hF.intervalIntegrable_of_Icc ht.le
  have hiD : IntervalIntegrable D volume 0 t := hD.intervalIntegrable_of_Icc ht.le
  have hiV : IntervalIntegrable (fun r ↦ V r * deriv c r) volume 0 t :=
    hI.continuousOn_mul (by simpa only [uIcc_of_le ht.le] using hV)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hF hderiv
    ((hiF.sub hiD).sub hiV)
  rw [intervalIntegral.integral_sub (hiF.sub hiD) hiV, intervalIntegral.integral_sub hiF hiD] at hFTC
  have he₂ : F t = 0 := by
    simp only [F, sub_self, heatTailExtension_of_nonpos _ _ _ le_rfl, mul_zero]
  have he₀ : F 0 = heatGaussianTail z (c 0) t x := by
    simp only [F, Real.exp_zero, sub_zero, one_mul, heatTailExtension_of_pos _ _ _ ht]
  have heV : (∫ r in (0 : ℝ)..t, V r * deriv c r) =
      ∫ r in (0 : ℝ)..t, Real.exp (r + z * c r) * heatGaussian (t - r) (x - c r) * deriv c r := by
    simp only [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ congrArg (· * deriv c r) (hv r hr.2)
  rw [he₂, he₀, heV] at hFTC
  change (∫ r in (0 : ℝ)..t, D r) = (∫ r in (0 : ℝ)..t, F r) + _ - _
  linarith only [hFTC]

private theorem intervalIntegrable_deriv_extendedLogBoundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ r > 0, DifferentiableAt ℝ (extendedLogBoundary p b) r)
    {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable (deriv (extendedLogBoundary p b)) volume 0 t := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
  · exact (continuous_extendedLogBoundary hb).continuousOn
  · intro r hr
    exact (hDiff r ((min_eq_left ht).symm ▸ hr.1)).hasDerivAt
  · have hmono : MonotoneOn (extendedLogBoundary p b) (Ici 0) := by
      intro s hs u hu hsu
      have h := (antitoneOn_boundaryGap hb) hs hu hsu
      rw [extendedLogBoundary_eq p b hs, extendedLogBoundary_eq p b hu]
      unfold boundaryGap at h
      linarith
    intro r hr
    rw [min_eq_left ht] at hr
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hr.1)]
    exact hmono.derivWithin_nonneg

/-- The time derivative of the normalized premium price in the continuation
region is the price plus a Gaussian and the Gaussian potential of the
boundary velocity. Differentiability of the cutoff is needed only at
positive maturities. -/
theorem hasDerivAt_heatPremiumPut_time_eq_boundaryVelocity {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ r > 0, DifferentiableAt ℝ (extendedLogBoundary p b) r)
    {t x : ℝ} (ht : 0 < t) (hx : x < logBoundary p b t) :
    HasDerivAt (fun s ↦ heatPremiumPut p b s x)
      (heatPremiumPut p b t x + (1 + rho p) * heatGaussian t x -
        (1 - rho p ^ 2) *
          ∫ r in (0 : ℝ)..t, Real.exp (r + rho p * extendedLogBoundary p b r) *
            heatGaussian (t - r) (x - extendedLogBoundary p b r) *
              deriv (extendedLogBoundary p b) r) t := by
  let c := extendedLogBoundary p b
  have hcx : x < c t := by
    rw [show c t = logBoundary p b t from extendedLogBoundary_eq p b ht.le]
    exact hx
  have hc := continuous_extendedLogBoundary hb
  have hPot := hasDerivAt_heatTailPotential_time (rho p) hc ht hcx
  have hVel := heatTailPotential_time_eq_boundaryVelocity hc (rho p) ht hcx
    (fun r hr ↦ hDiff r hr.1) (intervalIntegrable_deriv_extendedLogBoundary hb hDiff ht.le)
  rw [hVel] at hPot
  have hc₀ : extendedLogBoundary p b 0 = 0 := by
    rw [extendedLogBoundary_eq p b (t := 0) le_rfl]
    simp [logBoundary, hb.expiry, p.strike_pos.ne']
  change HasDerivAt (fun s ↦ heatTailPotential (rho p) c s x) _ t at hPot
  rw [hc₀] at hPot
  have hInit := (hasDerivAt_heatGaussianTail_time ht (rho p) 0 x).sub
    (hasDerivAt_heatGaussianTail_time ht (-1) 0 x)
  have h := hInit.add (hPot.const_mul (1 - rho p ^ 2))
  have hEq : (fun s ↦ heatPremiumPut p b s x) =ᶠ[𝓝 t]
      fun s ↦ heatGaussianTail (rho p) 0 s x - heatGaussianTail (-1) 0 s x +
        (1 - rho p ^ 2) * heatTailPotential (rho p) c s x := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    have hr' : 0 < r := hr
    have hp := heatPremiumPutWithExpiry_eq_tailPotential hb hr'.le x
    rw [heatPremiumPutWithExpiry_of_pos p b hr' x, heatInitialEvolution, ite_eq_left hr'] at hp
    exact hp
  refine (h.congr_of_eventuallyEq hEq).congr_deriv ?_
  have htEq := hEq.eq_of_nhds
  rw [htEq]
  norm_num; ring

/-- The same Gaussian velocity formula holds on the open stopping side.
The complementary tail keeps the lag endpoint separated from the cutoff. -/
theorem hasDerivAt_heatPremiumPut_time_eq_boundaryVelocity_of_logBoundary_lt
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hDiff : ∀ r > 0, DifferentiableAt ℝ (extendedLogBoundary p b) r)
    {t x : ℝ} (ht : 0 < t) (hx : logBoundary p b t < x) :
    HasDerivAt (fun s ↦ heatPremiumPut p b s x)
      (heatPremiumPut p b t x + (1 + rho p) * heatGaussian t x -
        (1 - rho p ^ 2) *
          ∫ r in (0 : ℝ)..t, Real.exp (r + rho p * extendedLogBoundary p b r) *
            heatGaussian (t - r) (x - extendedLogBoundary p b r) *
              deriv (extendedLogBoundary p b) r) t := by
  let c := extendedLogBoundary p b
  have hcx : c t < x := by
    rwa [show c t = logBoundary p b t from extendedLogBoundary_eq p b ht.le]
  have hx₀ : 0 ≤ x := (sub_nonneg.mpr (extendedBoundaryGap_mem_Icc hb t).2).trans hcx.le
  have hc : Continuous (-c) := (continuous_extendedLogBoundary hb).neg
  have hI : IntervalIntegrable (deriv (-c)) volume 0 t := by
    rw [deriv.neg']
    exact (intervalIntegrable_deriv_extendedLogBoundary hb hDiff ht.le).neg
  have hPot := hasDerivAt_heatTailPotential_time (-rho p) hc ht (neg_lt_neg hcx)
  have hVel := heatTailPotential_time_eq_boundaryVelocity hc (-rho p) ht (neg_lt_neg hcx)
    (fun r hr ↦ (hDiff r hr.1).neg) hI
  rw [hVel] at hPot
  have hc₀ : (-c) 0 = 0 := by
    rw [Pi.neg_apply, show c 0 = logBoundary p b 0 from extendedLogBoundary_eq p b le_rfl]
    simp [logBoundary, hb.expiry, p.strike_pos.ne']
  have hV : (∫ r in (0 : ℝ)..t, Real.exp (r + -rho p * (-c) r) *
        heatGaussian (t - r) (-x - (-c) r) * deriv (-c) r) =
      -(∫ r in (0 : ℝ)..t, Real.exp (r + rho p * c r) *
        heatGaussian (t - r) (x - c r) * deriv c r) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [deriv.neg, Pi.neg_apply, show -x - -c r = -(x - c r) by ring,
      heatGaussian_neg, mul_neg, neg_mul, neg_neg]
  rw [hc₀, hV] at hPot
  have hInit := (hasDerivAt_heatGaussianTail_time ht 1 0 (-x)).sub
    (hasDerivAt_heatGaussianTail_time ht (-rho p) 0 (-x))
  have hPayoff : HasDerivAt (fun s ↦ heatPayoff p s x) (heatPayoff p t x) t := by
    simp_rw [heatPayoff_eq_of_nonneg hx₀]
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id t).add_const (rho p * x)).exp.fun_sub
        (((hasDerivAt_id t).sub_const x).exp))
  have h := hPayoff.add (hInit.sub (hPot.const_mul (1 - rho p ^ 2)))
  have hEq : (fun s ↦ heatPremiumPut p b s x) =ᶠ[𝓝 t]
      fun s ↦ heatPayoff p s x + (heatGaussianTail 1 0 s (-x) -
        heatGaussianTail (-rho p) 0 s (-x) -
        (1 - rho p ^ 2) * heatTailPotential (-rho p) (-c) s (-x)) := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    have hr' : 0 < r := hr
    have he := premium_sub_payoff_eq_reflected hb hr' hx₀
    rw [heatPremiumPutWithExpiry_of_pos p b hr' x, heatTailExtension_of_pos _ _ _ hr',
      heatTailExtension_of_pos _ _ _ hr'] at he
    linarith only [he]
  refine (h.congr_of_eventuallyEq hEq).congr_deriv ?_
  rw [hEq.eq_of_nhds]
  simp only [sub_zero, mul_zero, Real.exp_zero, one_mul, one_pow, neg_sq, heatGaussian_neg]
  ring

end AmericanPut
