/-
The comparison argument is adapted from Robert Martin's AmericanPutConvexity,
commit 5dabcb0a3c4988d05079d1fe40fc4634218ac69e, `Hyper/Lower.lean` and
`Hyper/Put.lean`. The upstream license is in `LICENSES/AmericanPutConvexity.txt`.
-/
import MathFin.Models.BlackScholes.American.Stopping.Regularity.SmoothComparison
import MathFin.Models.BlackScholes.American.Stopping.Regularity.PositiveExerciseBoundary

/-! # The perpetual limit of the stopping boundary

The stationary payoff-matching cap places the normalized exercise boundary
above its perpetual level. A discounted correction to the stationary tail
places each stock price strictly above that level in continuation eventually.
-/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open MathFin.BlackScholes.AmericanPut.Boundary
open MathFin.BlackScholes.AmericanPut.Stopping
open scoped NNReal Topology

private theorem lower_generator_test {k x : ℝ} (hk : 0 ≤ k) {T : ℝ≥0} (hT : 0 < T)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hinit : F (0, 0) = canonicalPrice k 0 x T)
    (htouch : ∀ᶠ z in 𝓝 (0, 0), F z ≤ canonicalDiscountedPlane k 0 x T z) :
    planeGenerator F (0, 0) ≤ 0 := by
  obtain ⟨G, hG, hcompact, heq⟩ := exists_compact_test hF (0, 0)
  rw [← planeGenerator_congr heq]
  by_contra! hpositive
  have hdrift : ∀ᶠ z in 𝓝 (0, 0), 0 < planeGenerator G z :=
    (planeGenerator_continuous hG).continuousAt.eventually_const_lt hpositive
  have hbelow : ∀ᶠ z in 𝓝 (0, 0), G z ≤ canonicalDiscountedPlane k 0 x T z := by
    filter_upwards [htouch, heq] with z hz hGz
    rwa [hGz]
  obtain ⟨R, hR, _, δ, hδ, hδT, hsub⟩ :=
    exists_driverRectangle_subset k 0 (hbelow.and hdrift) (R₀ := 1) zero_lt_one hT
  let θ := rawRectangleExitRule k 0 x R δ
  have hstop : ∀ᵐ ω ∂gaussianLimit,
      G (θ.time ω, brownian (θ.time ω) ω) ≤
        canonicalDiscountedPrice k 0 x T (θ.time ω) ω := by
    filter_upwards [rawRectangleExit_path_mem_ae k 0 x hR hδ] with ω hω
    have h := (hsub (hω.2 (θ.time ω) le_rfl)).1
    rw [canonicalDiscountedPlane_path k 0 x ((θ.le_horizon ω).trans hδT) ω] at h
    exact h
  obtain ⟨A, hA⟩ := hcompact.exists_bound_of_continuous hG.continuous
  have hU := canonicalDiscountedPrice_supermartingale (h := 0) hk x T
  have hcont := canonicalDiscountedPrice_continuous (h := 0) hk x T
  have hbound := canonicalDiscountedPrice_bound (h := 0) hk x T
  have hmean := (integral_mono_ae
    (planeValue_stopped_integrable hG.continuous θ (fun s _ y => hA (s, y)))
    (candidate_stopped_integrable hU hcont hbound θ) hstop).trans
      (expected_stoppedValue_le_initial hU hcont hbound θ)
  rw [plane_dynkin_compact hG hcompact θ, heq.self_of_nhds, hinit,
    integral_congr_ae (canonicalDiscountedPrice_initial k 0 x T)] at hmean
  simp only [integral_const, probReal_univ, one_smul] at hmean
  have hcontradiction := expected_rectangle_drift_pos k 0 x hR hδ hG hcompact
    (fun z hz => (hsub hz).2)
  change 0 < ∫ ω, planeDrift G (θ.time ω) ω ∂gaussianLimit at hcontradiction
  linarith

private theorem neg_price_subsolution {k : ℝ} (hk : 0 ≤ k) :
    SmoothPricingSubsolutionOn k 0 (fun z => -canonicalPrice k 0 z.1 z.2)
      {z | 0 < z.2} := by
  intro z hz F hF hinit htouch
  let T := z.2.toNNReal
  have htime : 0 < z.2 := hz
  have hT : (T : ℝ) = z.2 := Real.coe_toNNReal _ htime.le
  let Φ : ℝ × ℝ → ℝ := pricingTestKernel (fun y => -F y) k 0 z.1 T
  have hΦ : ContDiff ℝ 2 Φ := pricingTestKernel_contDiff hF.neg k 0 z.1 T
  have hΦ0 : Φ (0, 0) = canonicalPrice k 0 z.1 T := by
    simpa [Φ, pricingTestKernel, hT] using congrArg Neg.neg hinit
  have hmap : Tendsto (fun w : ℝ × ℝ =>
      (z.1 + (k - 0 - 1) * w.1 + Real.sqrt 2 * w.2, (T : ℝ) - w.1))
        (𝓝 (0, 0)) (𝓝 z) := by
    convert (show Continuous (fun w : ℝ × ℝ =>
      (z.1 + (k - 0 - 1) * w.1 + Real.sqrt 2 * w.2, (T : ℝ) - w.1)) by fun_prop).tendsto
        (0, 0) using 1
    simp [hT]
  have hΦtouch : ∀ᶠ w in 𝓝 (0, 0), Φ w ≤ canonicalDiscountedPlane k 0 z.1 T w := by
    filter_upwards [hmap.eventually htouch] with w hw
    exact mul_le_mul_of_nonneg_left (neg_le.mp hw) (Real.exp_pos _).le
  have htest := lower_generator_test hk (Real.toNNReal_pos.mpr htime) hΦ hΦ0 hΦtouch
  change planeGenerator (pricingTestKernel (fun y => -F y) k 0 z.1 T) (0, 0) ≤ 0 at htest
  rw [pricingTestKernel_generator hF.neg, hT] at htest
  simp only [pricingOperator, deriv.fun_neg'] at htest ⊢
  linarith

private theorem tail_sub_discount_pricing (k d : ℝ) (z : ℝ × ℝ) :
    pricingOperator k 0 (fun w => stationaryPutTail k d w.1 - Real.exp (-k * w.2)) z = 0 := by
  have hderiv := (((hasDerivAt_id' z.2).const_mul (-k)).exp).deriv
  have htail := stationaryPutTail_pricingOperator k d k 0 z
  have hroot : k + (k - 0 - 1) * k - k ^ 2 = 0 := by ring
  rw [hroot, zero_mul] at htail
  unfold pricingOperator at htail ⊢
  simp only [deriv_const_sub', deriv_const, hderiv] at htail ⊢
  simp only [sub_eq_add_neg, deriv_add_const']
  linarith

private theorem tail_sub_discount_le_price {k d x t : ℝ} (hk : 0 < k) (hx : d ≤ x)
    (ht : 0 < t) :
    stationaryPutTail k d x - Real.exp (-k * t) ≤ canonicalPrice k 0 x t := by
  let R := max x (d + t)
  let F : ℝ × ℝ → ℝ := fun w => stationaryPutTail k d w.1 - Real.exp (-k * w.2)
  have hF : ContDiff ℝ 2 F := by unfold F stationaryPutTail; fun_prop
  have hbound (y s : ℝ) (hs : s ≤ y - d) : F (y, s) ≤ canonicalPrice k 0 y s := by
    have htail : stationaryPutTail k d y ≤ Real.exp (-k * (y - d)) :=
      mul_le_of_le_one_left (Real.exp_pos _).le (sub_le_self _ (Real.exp_pos _).le)
    have hdisc : Real.exp (-k * (y - d)) ≤ Real.exp (-k * s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hk.le))
    exact (sub_nonpos.mpr (htail.trans hdisc)).trans
      ((le_max_right _ _).trans (canonicalPrice_bounds (h := 0) hk.le y s).1)
  have hcomp := smoothPricingSubsolution_le (k := k) (h := 0) (L := d) (R := R)
    (a := 0) (T := t) (F := fun w => -F w) (u := fun w => -canonicalPrice k 0 w.1 w.2)
    hk.le ht (canonicalPrice_continuous (h := 0) hk.le).neg.continuousOn
    hF.neg.continuous.continuousOn hF.neg.contDiffOn
    (fun z hz => neg_price_subsolution hk.le z hz.2.1)
    (fun z _ => by rw [pricingOperator_neg, tail_sub_discount_pricing, neg_zero])
    (fun y hy => neg_le_neg (hbound y 0 (sub_nonneg.mpr hy.1)))
    (fun s _ => neg_le_neg (by
      have hp := (le_max_left (1 - Real.exp d) 0).trans
        (canonicalPrice_bounds (h := 0) hk.le d s).1
      exact (sub_le_self _ (Real.exp_pos _).le).trans
        (by simpa only [F, stationaryPutTail_at_join] using hp)))
    (fun s hs => neg_le_neg (hbound R s (hs.2.trans
      (le_sub_iff_add_le'.mpr (le_max_right x (d + t))))))
  exact neg_le_neg_iff.mp (hcomp (x, t) ⟨⟨hx, le_max_left _ _⟩, ht.le, le_rfl⟩)

private theorem payoff_lt_stationary_tail {k d x : ℝ} (hk : 0 < k)
    (hd : Real.exp d = k / (1 + k)) (hx : d < x) (hx0 : x ≤ 0) :
    putPayoff x < stationaryPutTail k d x := by
  have hdlt : Real.exp d < 1 := by
    rw [hd]
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  have hj : (1 - Real.exp d) * k = Real.exp d := by
    rw [hd]
    field_simp
    ring
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-k * (x - d)))
    (sub_nonneg.mpr hdlt.le)
  have hu := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.mpr hx.ne'))
    (Real.exp_pos d)
  rw [← Real.exp_add, add_sub_cancel] at hu
  rw [putPayoff, max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hx0)), stationaryPutTail]
  nlinarith only [hl, hu, congrArg (fun a => a * (x - d)) hj]

/-- The zero-dividend stopping boundary tends to the perpetual level in units of strike. -/
theorem canonicalStockBoundary_tendsto {k : ℝ} (hk : 0 < k) :
    Tendsto (canonicalStockBoundary k 0) atTop (𝓝 (k / (1 + k))) := by
  let L := k / (1 + k)
  let d := Real.log L
  have hLpos : 0 < L := div_pos hk (by positivity)
  have hLlt : L < 1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
  have hd : Real.exp d = L := Real.exp_log hLpos
  have hd0 : d < 0 := Real.log_neg hLpos hLlt
  have hroot : 0 ≤ k + (k - 0 - 1) * k - k ^ 2 := by nlinarith only []
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    apply ha.trans_le
    change L ≤ canonicalStockBoundary k 0 t
    rw [← hd]
    exact (canonicalPrice_contact_iff hk.le d ht).mp
      (canonicalPrice_contact_below_stationary_join hk le_rfl hk.le hk hd0 hd hroot le_rfl ht.le)
  · intro a ha
    let s := min a 1
    let x := Real.log s
    have hs : L < s := lt_min ha hLlt
    have hsexp : Real.exp x = s := Real.exp_log (hLpos.trans hs)
    have hx : d < x := Real.log_lt_log hLpos hs
    have hx0 : x ≤ 0 := Real.exp_le_one_iff.mp (hsexp.trans_le (min_le_right _ _))
    have hgap := payoff_lt_stationary_tail hk hd hx hx0
    have hlim : Tendsto (fun t : ℝ => Real.exp (-k * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
    have hsmall : ∀ᶠ t : ℝ in atTop,
        Real.exp (-k * t) < stationaryPutTail k d x - putPayoff x :=
      hlim.eventually (Iio_mem_nhds (sub_pos.mpr hgap))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall] with t ht hst
    have hprice : putPayoff x < canonicalPrice k 0 x t := by
      linarith only [hst, tail_sub_discount_le_price hk hx.le ht]
    have hcont := (canonicalPrice_strict_continuation_iff hk.le x ht).mp hprice
    exact (hcont.trans_eq hsexp).trans_le (min_le_left _ _)

end AmericanPut.Stochastic
