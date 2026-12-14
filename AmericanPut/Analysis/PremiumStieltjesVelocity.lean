import AmericanPut.Analysis.PremiumSmoothFit
import AmericanPut.Analysis.PremiumStopping
import AmericanPut.Analysis.StieltjesPath
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Velocity of the premium through the Stieltjes measure of the cutoff

At spatial points separated from the exercise boundary, the Gaussian
representation of the time derivative is available before any
differentiability of the exercise boundary has been established.
-/

namespace AmericanPut

open Analysis Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

private theorem contDiff_normalCDF : ContDiff ℝ 1 normalCDF := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_normalCDF x).differentiableAt, ?_⟩
  rw [show deriv normalCDF = gaussianPDFReal 0 1 from funext fun x ↦ (hasDerivAt_normalCDF x).deriv,
    gaussianPDFReal_def]
  fun_prop

private theorem contDiffAt_movingTail (z t x : ℝ) (r u : ℝ) (hr : r < t) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ Real.exp q.1 * heatTailExtension z q.2 (t - q.1) x) (r, u) := by
  let q₀ : ℝ × ℝ := (r, u)
  have hlag : 0 < 2 * (t - r) := by positivity
  have hd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ 2 * (t - q.1)) q₀ := by fun_prop
  have hden := hd.sqrt (show 2 * (t - r) ≠ 0 from hlag.ne')
  have hnum : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ x + 2 * z * (t - q.1) - q.2) q₀ := by fun_prop
  have hE : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ Real.exp (z * x + z ^ 2 * (t - q.1))) q₀ := by
    fun_prop
  have hE' : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ Real.exp q.1) q₀ := by fun_prop
  have h := hE'.mul (hE.mul (contDiff_normalCDF.contDiffAt.comp q₀
    (hnum.div hden (Real.sqrt_pos.mpr hlag).ne')))
  apply h.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const hr] with q hq
  simp only [heatTailExtension_of_pos _ _ _ (sub_pos.mpr hq), heatGaussianTail,
    Function.comp_apply, Pi.div_apply]

private theorem hasDerivAt_heatGaussianTail_cut (z T x u : ℝ) (hT : 0 < T) :
    HasDerivAt (fun v ↦ heatGaussianTail z v T x)
      (z * heatGaussianTail z u T x - deriv (heatGaussianTail z u T) x) u := by
  have htrans : HasDerivAt (fun v : ℝ ↦ x + u - v) (-1) u := by
    simpa only [zero_sub, id_eq] using (hasDerivAt_const u (x + u)).fun_sub (hasDerivAt_id u)
  have hExp : HasDerivAt (fun v : ℝ ↦ Real.exp (z * (v - u))) z u := by
    simpa only [id_eq, sub_self, mul_zero, Real.exp_zero, one_mul, mul_one] using
      (((hasDerivAt_id u).sub_const u).const_mul z).exp
  have hDx := (hasDerivAt_heatGaussianTail_space hT z u x).differentiableAt.hasDerivAt
  have hh := hExp.mul (hDx.comp_of_eq u htrans (by ring : x = x + u - u))
  have hh' := hh.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by
    change heatGaussianTail z v T x = Real.exp (z * (v - u)) * heatGaussianTail z u T (x + u - v)
    rw [heatGaussianTail, heatGaussianTail, ← mul_assoc, ← Real.exp_add]
    congr 2 <;> ring)
  convert hh' using 1; simp [Function.comp_apply]; ring

private theorem continuousOn_movingTail {F : ℝ × ℝ × ℝ → ℝ} {c : ℝ → ℝ}
    (hc : Continuous c) {t x : ℝ} (hx : x < c t)
    (hF : ∀ {T u X : ℝ}, (T = 0 → X < u) → ContinuousAt F (T, u, X)) :
    ContinuousOn (fun r ↦ Real.exp r * F (t - r, c r, x)) (Icc 0 t) := by
  intro r _
  have hsep (h : t - r = 0) : x < c r := by rwa [← sub_eq_zero.mp h]
  have hpath : Continuous (fun r : ℝ ↦ (t - r, c r, x)) := by fun_prop
  have hh := (hF hsep).comp_of_eq (f := fun r ↦ (t - r, c r, x)) hpath.continuousAt rfl
  exact (Real.continuous_exp.continuousAt.mul hh).continuousWithinAt

/-- The Stieltjes Gaussian term in the time derivative of a moving tail.
At zero lag the extension has value zero on the separated side. -/
noncomputable def heatTailStieltjesVelocity {c : ℝ → ℝ} (hmono : Monotone c)
    (hc : Continuous c) (m z t x : ℝ) : ℝ :=
  ∫ r in Ioc 0 t, Real.exp r * (heatTailExtensionDx z (m * c r) (t - r) x -
    z * heatTailExtension z (m * c r) (t - r) x) ∂(continuousStieltjes c hmono hc).measure

set_option maxHeartbeats 1000000 in
/-- Integration by parts for the moving heat tail before differentiability
of the cutoff is known. -/
theorem heatTailPotential_time_eq_stieltjesVelocity {c : ℝ → ℝ} (hmono : Monotone c)
    (hc : Continuous c) (m z : ℝ) {t x : ℝ} (ht : 0 < t) (hx : x < m * c t) :
    (∫ r in (0 : ℝ)..t, Real.exp r * heatTailExtensionDxx z (m * c r) (t - r) x) =
      heatTailPotential z (fun r ↦ m * c r) t x + heatGaussianTail z (m * c 0) t x -
        m * heatTailStieltjesVelocity hmono hc m z t x := by
  let a := fun r ↦ m * c r
  let F : ℝ × ℝ → ℝ := fun q ↦ Real.exp q.1 * heatTailExtension z (m * q.2) (t - q.1) x
  let P := fun r ↦ F (r, c r)
  let D := fun r ↦ Real.exp r * heatTailExtensionDxx z (a r) (t - r) x
  let Q := fun r ↦ P r - D r
  let R := fun r ↦ m * (z * P r - Real.exp r * heatTailExtensionDx z (a r) (t - r) x)
  have hF (r : ℝ) (hr : r ∈ Ico 0 t) : ContDiffAt ℝ 1 F (r, c r) := by
    have hcomp : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ (q.1, m * q.2)) (r, c r) := by fun_prop
    have h := (contDiffAt_movingTail z t x r (a r) hr.2).comp (r, c r) hcomp
    exact h
  have hca : Continuous a := hc.const_mul m
  have hP : ContinuousOn P (Icc 0 t) := continuousOn_movingTail hca hx (continuousAt_heatTailExtension z)
  have hD : ContinuousOn D (Icc 0 t) := continuousOn_movingTail hca hx (continuousAt_heatTailExtensionDxx z)
  have hQ : ContinuousOn Q (Icc 0 t) := hP.sub hD
  have hR : ContinuousOn R (Icc 0 t) := ((hP.const_mul z).sub
    (continuousOn_movingTail hca hx (continuousAt_heatTailExtensionDx z))).const_mul m
  have hQval (r : ℝ) (hr : r ∈ Ico 0 t) : fderiv ℝ F (r, c r) (1, 0) = Q r := by
    have hlag : HasDerivAt (fun u : ℝ ↦ t - u) (-1) r := by
      simpa only [zero_sub, id_eq] using (hasDerivAt_const r t).fun_sub (hasDerivAt_id r)
    have hTime := (hasDerivAt_heatTailExtension_time z (c := a r) (x := x)
      (fun h ↦ ((sub_pos.mpr hr.2).ne' h).elim)).comp r hlag
    have hVal := (Real.hasDerivAt_exp r).mul hTime
    have hComp := ((hF r hr).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r (c r)))
    have hComp' : HasDerivAt (fun u ↦ F (u, c r)) (fderiv ℝ F (r, c r) (1, 0)) r := hComp
    refine hComp'.unique (hVal.congr_deriv ?_)
    change Real.exp r * heatTailExtension z (a r) (t - r) x +
      Real.exp r * (heatTailExtensionDxx z (a r) (t - r) x * -1) = Q r
    dsimp [Q, P, D, F]
    ring
  have hRval (r : ℝ) (hr : r ∈ Ico 0 t) : fderiv ℝ F (r, c r) (0, 1) = R r := by
    have hlag := sub_pos.mpr hr.2
    have hm : HasDerivAt (fun u : ℝ ↦ m * u) m (c r) := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (c r)).const_mul m
    have hVal := ((hasDerivAt_heatGaussianTail_cut z (t - r) x (a r) hlag).comp (c r) hm).const_mul
      (Real.exp r)
    have hVal' : HasDerivAt (fun u ↦ F (r, u)) _ (c r) :=
      hVal.congr_of_eventuallyEq (Eventually.of_forall fun u ↦
        congrArg (Real.exp r * ·) (heatTailExtension_of_pos z (m * u) x hlag))
    have hComp := ((hF r hr).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (c r)
      ((hasDerivAt_const (c r) r).prodMk (hasDerivAt_id (c r)))
    have hComp' : HasDerivAt (fun u ↦ F (r, u)) (fderiv ℝ F (r, c r) (0, 1)) (c r) := hComp
    refine hComp'.unique (hVal'.congr_deriv ?_)
    have hDx := (hasDerivAt_heatTailExtension_space z (a r) (t - r) x).deriv
    simp only [funext fun x ↦ heatTailExtension_of_pos z (a r) x hlag] at hDx
    rw [hDx]
    dsimp [R, P, F]
    rw [heatTailExtension_of_pos _ _ _ hlag]
    ring
  have h := integral_stieltjes_graph_chain_rule_of_continuousOn hmono hc ht F Q R
    hF hP hQ hR hQval hRval
  have he₂ : F (t, c t) = 0 := by simp [F, heatTailExtension_of_nonpos _ _ _ le_rfl]
  have he₀ : F (0, c 0) = heatGaussianTail z (a 0) t x := by
    simp [F, a, heatTailExtension_of_pos _ _ _ ht]
  have hV : (∫ r in Ioc 0 t, R r ∂(continuousStieltjes c hmono hc).measure) =
      -(m * heatTailStieltjesVelocity hmono hc m z t x) := by
    rw [heatTailStieltjesVelocity, ← integral_const_mul, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    dsimp [R, P, F, a]
    ring
  rw [he₂, he₀, zero_sub, hV, show (∫ r in (0 : ℝ)..t, Q r) =
    (∫ r in (0 : ℝ)..t, P r) - ∫ r in (0 : ℝ)..t, D r from
      intervalIntegral.integral_sub (hP.intervalIntegrable_of_Icc ht.le)
        (hD.intervalIntegrable_of_Icc ht.le)] at h
  change (∫ r in (0 : ℝ)..t, D r) = (∫ r in (0 : ℝ)..t, P r) + _ - _
  linarith only [h]

private theorem heatTailStieltjesIntegrand_eq {c : ℝ → ℝ} (m z x : ℝ) {r t : ℝ} (hr : r < t) :
    Real.exp r * (heatTailExtensionDx z (m * c r) (t - r) x -
      z * heatTailExtension z (m * c r) (t - r) x) =
        Real.exp (r + z * (m * c r)) * heatGaussian (t - r) (x - m * c r) := by
  have hlag := sub_pos.mpr hr
  change Real.exp r * ((if 0 < t - r then _ else 0) -
    z * heatTailExtension z (m * c r) (t - r) x) =
      Real.exp (r + z * (m * c r)) * heatGaussian (t - r) (x - m * c r)
  rw [ite_eq_left hlag, heatTailExtension_of_pos _ _ _ hlag, Real.exp_add]
  change Real.exp r * ((z * heatGaussianTail z (m * c r) (t - r) x +
    Real.exp (z * (m * c r)) * heatGaussian (t - r) (x - m * c r)) -
    z * heatGaussianTail z (m * c r) (t - r) x) = _
  ring

theorem heatTailStieltjesVelocity_eq_integral {c : ℝ → ℝ} (hmono : Monotone c)
    (hc : Continuous c) (m z t x : ℝ) :
    heatTailStieltjesVelocity hmono hc m z t x =
      ∫ r in Ioc 0 t, Real.exp (r + z * (m * c r)) * heatGaussian (t - r) (x - m * c r)
        ∂(continuousStieltjes c hmono hc).measure := by
  simp only [heatTailStieltjesVelocity, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hr ↦ heatTailStieltjesIntegrand_eq m z x hr.2

theorem integrableOn_heatTailStieltjesKernel {c : ℝ → ℝ} (hmono : Monotone c)
    (hc : Continuous c) (m z : ℝ) {t x : ℝ} (hx : x < m * c t) :
    IntegrableOn (fun r ↦ Real.exp (r + z * (m * c r)) * heatGaussian (t - r) (x - m * c r))
      (Ioc 0 t) (continuousStieltjes c hmono hc).measure := by
  let a := fun r ↦ m * c r
  let F := fun r ↦ Real.exp r * (heatTailExtensionDx z (a r) (t - r) x -
    z * heatTailExtension z (a r) (t - r) x)
  have hca : Continuous a := hc.const_mul m
  have hD := continuousOn_movingTail hca hx (continuousAt_heatTailExtensionDx z)
  have hH := continuousOn_movingTail hca hx (continuousAt_heatTailExtension z)
  have hF : ContinuousOn F (Icc 0 t) := (hD.sub (hH.const_mul z)).congr (fun r _ ↦ by dsimp [F]; ring)
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  exact (hF.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun _ hr ↦ heatTailStieltjesIntegrand_eq m z x hr.2) measurableSet_Ioo

theorem monotone_extendedLogBoundary {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b) :
    Monotone (extendedLogBoundary p b) := by
  intro s t hst
  have h := antitoneOn_boundaryGap hb (le_max_right s 0) (le_max_right t 0)
    (max_le_max_right 0 hst)
  exact sub_le_sub_left h (mu p)

private theorem extendedLogBoundary_zero {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : extendedLogBoundary p b 0 = 0 := by
  rw [extendedLogBoundary_eq p b (t := 0) le_rfl]
  simp [logBoundary, hb.expiry, p.strike_pos.ne']

/-- The positive Lebesgue–Stieltjes measure of the normalized exercise cutoff. -/
noncomputable def premiumCutoffMeasure {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b) :
    Measure ℝ := (continuousStieltjes (extendedLogBoundary p b) (monotone_extendedLogBoundary hb)
      (continuous_extendedLogBoundary hb)).measure

instance premiumCutoffMeasure_nullSingletonClass {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : NullSingletonClass (premiumCutoffMeasure hb) := by
  unfold premiumCutoffMeasure
  infer_instance

instance premiumCutoffMeasure_isLocallyFinite {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : IsLocallyFiniteMeasure (premiumCutoffMeasure hb) := by
  unfold premiumCutoffMeasure
  infer_instance

theorem premiumCutoffMeasure_Ioc {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (s t : ℝ) : premiumCutoffMeasure hb (Ioc s t) =
    ENNReal.ofReal (extendedLogBoundary p b t - extendedLogBoundary p b s) :=
  StieltjesFunction.measure_Ioc _ _ _

theorem integrableOn_premiumCutoffKernel_of_stopping {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (hx : extendedLogBoundary p b t < x) :
    IntegrableOn (fun r ↦ Real.exp (r + rho p * extendedLogBoundary p b r) *
      heatGaussian (t - r) (x - extendedLogBoundary p b r)) (Ioc 0 t) (premiumCutoffMeasure hb) := by
  have h := integrableOn_heatTailStieltjesKernel (monotone_extendedLogBoundary hb)
    (continuous_extendedLogBoundary hb) (-1) (-rho p) (x := -x) (by simpa using neg_lt_neg hx)
  apply h.congr_fun _ measurableSet_Ioc
  intro r _
  simp only [neg_one_mul, neg_mul_neg, show -x - -extendedLogBoundary p b r =
    -(x - extendedLogBoundary p b r) by ring, heatGaussian_neg]

/-- Gaussian potential of the moving exercise cutoff, with its Stieltjes
measure in place of the classical velocity density. -/
noncomputable def premiumBoundaryStieltjesVelocity {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (t x : ℝ) : ℝ :=
  ∫ r in Ioc 0 t, Real.exp (r + rho p * extendedLogBoundary p b r) *
    heatGaussian (t - r) (x - extendedLogBoundary p b r) ∂premiumCutoffMeasure hb

set_option maxHeartbeats 600000 in
theorem hasDerivAt_heatPremiumPut_time_eq_stieltjesVelocity_of_lt_logBoundary
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    {t x : ℝ} (ht : 0 < t) (hx : x < logBoundary p b t) :
    HasDerivAt (fun s ↦ heatPremiumPut p b s x)
      (heatPremiumPut p b t x + (1 + rho p) * heatGaussian t x -
        (1 - rho p ^ 2) * premiumBoundaryStieltjesVelocity hb t x) t := by
  let c := extendedLogBoundary p b
  have hcx : x < c t := by rwa [show c t = logBoundary p b t from extendedLogBoundary_eq p b ht.le]
  have hc := continuous_extendedLogBoundary hb
  have hm := monotone_extendedLogBoundary hb
  have hPot := hasDerivAt_heatTailPotential_time (rho p) hc ht hcx
  have hVel := heatTailPotential_time_eq_stieltjesVelocity hm hc 1 (rho p) ht (by simpa using hcx)
  simp only [one_mul, extendedLogBoundary_zero hb] at hVel
  rw [hVel, heatTailStieltjesVelocity_eq_integral] at hPot
  simp only [one_mul] at hPot
  change HasDerivAt (fun s ↦ heatTailPotential (rho p) c s x)
    (heatTailPotential (rho p) c t x + heatGaussianTail (rho p) 0 t x -
      premiumBoundaryStieltjesVelocity hb t x) t at hPot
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
  rw [hEq.eq_of_nhds]
  norm_num; ring

set_option maxHeartbeats 700000 in
theorem hasDerivAt_heatPremiumPut_time_eq_stieltjesVelocity_of_logBoundary_lt
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    {t x : ℝ} (ht : 0 < t) (hx : logBoundary p b t < x) :
    HasDerivAt (fun s ↦ heatPremiumPut p b s x)
      (heatPremiumPut p b t x + (1 + rho p) * heatGaussian t x -
        (1 - rho p ^ 2) * premiumBoundaryStieltjesVelocity hb t x) t := by
  let c := extendedLogBoundary p b
  have hcx : c t < x := by rwa [show c t = logBoundary p b t from extendedLogBoundary_eq p b ht.le]
  have hx₀ : 0 ≤ x := (sub_nonneg.mpr (extendedBoundaryGap_mem_Icc hb t).2).trans hcx.le
  have hc := continuous_extendedLogBoundary hb
  have hm := monotone_extendedLogBoundary hb
  have hPot := hasDerivAt_heatTailPotential_time (-rho p) hc.neg ht (neg_lt_neg hcx)
  have hVel := heatTailPotential_time_eq_stieltjesVelocity hm hc (-1) (-rho p) (x := -x) ht
    (by simpa using neg_lt_neg hcx)
  simp only [neg_one_mul, extendedLogBoundary_zero hb, neg_zero, sub_neg_eq_add] at hVel
  simp only [Pi.neg_apply] at hPot
  rw [hVel, heatTailStieltjesVelocity_eq_integral] at hPot
  have hV : (∫ r in Ioc 0 t, Real.exp (r + -rho p * (-1 * c r)) *
        heatGaussian (t - r) (-x - -1 * c r) ∂premiumCutoffMeasure hb) =
      premiumBoundaryStieltjesVelocity hb t x := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    change Real.exp (r + -rho p * (-1 * c r)) * heatGaussian (t - r) (-x - -1 * c r) =
      Real.exp (r + rho p * c r) * heatGaussian (t - r) (x - c r)
    rw [show -x - -1 * c r = -(x - c r) by ring, heatGaussian_neg]
    simp
  change HasDerivAt (fun s ↦ heatTailPotential (-rho p) (-c) s (-x))
    (heatTailPotential (-rho p) (-c) t (-x) + heatGaussianTail (-rho p) 0 t (-x) +
      ∫ r in Ioc 0 t, Real.exp (r + -rho p * (-1 * c r)) *
        heatGaussian (t - r) (-x - -1 * c r) ∂premiumCutoffMeasure hb) t at hPot
  rw [hV] at hPot
  have hInit := (hasDerivAt_heatGaussianTail_time ht 1 0 (-x)).sub
    (hasDerivAt_heatGaussianTail_time ht (-rho p) 0 (-x))
  have hPayoff : HasDerivAt (fun s ↦ heatPayoff p s x) (heatPayoff p t x) t := by
    simp_rw [heatPayoff_eq_of_nonneg hx₀]
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id t).add_const (rho p * x)).exp.fun_sub ((hasDerivAt_id t).sub_const x).exp)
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

/-- The open stopping region identifies the Stieltjes potential with a
single initial Gaussian. -/
theorem premiumBoundaryStieltjesVelocity_eq_gaussian_of_stopping {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (ht : 0 < t) (hx : logBoundary p b t < x) :
    premiumBoundaryStieltjesVelocity hb t x = heatGaussian t x / (1 - rho p) := by
  have hcx : extendedLogBoundary p b t < x := by
    rwa [extendedLogBoundary_eq p b ht.le]
  have hx₀ : 0 ≤ x := (sub_nonneg.mpr (extendedBoundaryGap_mem_Icc hb t).2).trans hcx.le
  have hPayoff : HasDerivAt (fun s ↦ heatPayoff p s x) (heatPayoff p t x) t := by
    simp_rw [heatPayoff_eq_of_nonneg hx₀]
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id t).add_const (rho p * x)).exp.fun_sub ((hasDerivAt_id t).sub_const x).exp)
  have hEq : (fun s ↦ heatPremiumPut p b s x) =ᶠ[𝓝 t] (fun s ↦ heatPayoff p s x) := by
    have hside := (continuous_extendedLogBoundary hb).continuousAt.eventually_lt continuousAt_const hcx
    filter_upwards [Ioi_mem_nhds ht, hside] with s hs hsx
    have hs' : 0 < s := hs
    exact heatPremiumPut_eq_payoff_of_logBoundary_le hb hs'
      ((extendedLogBoundary_eq p b hs'.le).symm ▸ hsx.le)
  have h := (hasDerivAt_heatPremiumPut_time_eq_stieltjesVelocity_of_logBoundary_lt hb ht hx).unique
    (hPayoff.congr_of_eventuallyEq hEq)
  rw [hEq.eq_of_nhds] at h
  have hh : (1 + rho p) * ((1 - rho p) * premiumBoundaryStieltjesVelocity hb t x) =
      (1 + rho p) * heatGaussian t x := by linarith only [h,
        show (1 + rho p) * (1 - rho p) = 1 - rho p ^ 2 by ring]
  exact (eq_div_iff (one_sub_rho_pos p).ne').mpr
    (mul_comm _ _ |>.trans (mul_left_cancel₀ (one_add_rho_pos p).ne' hh))

end AmericanPut
