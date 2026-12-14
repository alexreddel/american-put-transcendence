import AmericanPut.Analysis.PriceGreenContinuation
import AmericanPut.Analysis.PriceResolventChange

/-! # The jump of the continued American put price resolvent -/

namespace AmericanPut

open Complex MeasureTheory Set

private noncomputable def priceMomentCorrection (p : Parameters) (z : ℂ) (v : ℝ) : ℂ :=
  exp (-((rho p : ℂ) + z) * (v : ℂ)) - 1

private theorem continuous_priceMomentCorrection (p : Parameters) :
    Continuous (Function.uncurry (priceMomentCorrection p)) := by
  unfold priceMomentCorrection Function.uncurry
  fun_prop

private theorem norm_priceMomentCorrection_le (p : Parameters) {z : ℂ} {v R : ℝ}
    (hR : 0 ≤ R) (hz : ‖(rho p : ℂ) + z‖ ≤ R) (hv : v ∈ Icc (0 : ℝ) (mu p)) :
    ‖priceMomentCorrection p z v‖ ≤ (R * Real.exp (R * mu p)) * v := by
  let a := -((rho p : ℂ) + z) * (v : ℂ)
  have ha : ‖a‖ ≤ R * v := by
    simp only [a, norm_mul, norm_neg, norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]
    exact mul_le_mul_of_nonneg_right hz hv.1
  have hExp : Real.exp (max 0 a.re) ≤ Real.exp (R * mu p) :=
    Real.exp_le_exp.mpr (max_le (mul_nonneg hR (mu_pos p).le)
      ((re_le_norm a).trans (ha.trans (mul_le_mul_of_nonneg_left hv.2 hR))))
  have h := norm_cexp_sub_partialSum_le a 0
  simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one] at h
  calc
    _ = ‖exp a - 1‖ := rfl
    _ ≤ ‖a‖ * Real.exp (max 0 a.re) := h
    _ ≤ (R * v) * Real.exp (R * mu p) := mul_le_mul ha hExp (Real.exp_nonneg _) (mul_nonneg hR hv.1)
    _ = _ := by ring

private theorem integrableOn_priceMomentCorrection {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t))
    {z : ℂ} (hz : -1 < (z ^ 2).re) :
    IntegrableOn (priceStripLaplaceIntegrand (extendedBoundaryGap p b) (priceMomentCorrection p) z)
      (Ioi 0) :=
  integrableOn_priceStripLaplaceIntegrand (continuous_extendedBoundaryGap hb)
    (continuous_priceMomentCorrection p) hM (by positivity)
    (fun t _ ↦ extendedBoundaryGap_mem_Icc hb t) hdecay hz
    (fun _ hv ↦ norm_priceMomentCorrection_le p (norm_nonneg _) le_rfl hv)

private noncomputable def priceBoundaryMomentInRoot (p : Parameters) (b : ℝ → ℝ) (z : ℂ) : ℂ :=
  priceInitialTransform p (fun w v ↦ exp (-w * (v : ℂ))) z -
    (priceStripScale p : ℂ) * priceStripLaplace (extendedBoundaryGap p b) (priceMomentCorrection p) z

private theorem analyticOnNhd_priceBoundaryMomentInRoot {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t)) :
    AnalyticOnNhd ℂ (priceBoundaryMomentInRoot p b)
      ({z | -(1 / 2 : ℝ) < z.re} ∩ {z | -1 < (z ^ 2).re}) := by
  have hS := analyticOnNhd_priceStripLaplace (continuous_extendedBoundaryGap hb)
    (continuous_priceMomentCorrection p) (fun v z _ ↦ by unfold priceMomentCorrection; fun_prop)
    hM (fun t _ ↦ extendedBoundaryGap_mem_Icc hb t) hdecay (by
      intro Q hQ
      obtain ⟨A, hA⟩ := hQ.exists_bound_of_continuousOn (f := fun z : ℂ ↦ (rho p : ℂ) + z)
        (by fun_prop)
      let R := max 0 A
      have hR : 0 ≤ R := le_max_left _ _
      exact ⟨R * Real.exp (R * mu p), by positivity, fun z hz v hv ↦
        norm_priceMomentCorrection_le p hR ((hA z hz).trans (le_max_right _ _)) hv⟩)
  exact ((analyticOnNhd_priceInitialMoment p).mono inter_subset_left).sub
    (analyticOnNhd_const.mul (hS.mono inter_subset_right))

private theorem priceBoundaryMoment_eq_real {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t))
    {s : ℝ} (hs : 1 < s) :
    priceBoundaryMomentInRoot p b (Real.sqrt s : ℂ) =
      (priceStripScale p : ℂ) * gapTransform (extendedBoundaryGap p b) 1 (s : ℂ) := by
  let z : ℂ := (Real.sqrt s : ℂ)
  let u := extendedBoundaryGap p b
  have hsq : z ^ 2 = (s : ℂ) := by
    change (Real.sqrt s : ℂ) ^ 2 = (s : ℂ)
    exact_mod_cast Real.sq_sqrt (zero_lt_one.trans hs).le
  have hureal (t : ℝ) (ht : 0 < t) : |u t| ≤ M := by
    rw [abs_of_nonneg (extendedBoundaryGap_mem_Icc hb t).1]
    exact (hdecay _ ht).trans (mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr (by linarith)))
  have hF := integrableOn_gapTransform (s := (s : ℂ)) (by simpa only [ofReal_re])
    (continuous_extendedBoundaryGap hb).measurable M hureal 1
  have hC := integrableOn_priceMomentCorrection hb hM hdecay (z := z) (by
    rw [hsq, ofReal_re]
    linarith)
  have hS :
      priceStripLaplace u (fun z v ↦ exp (-((rho p : ℂ) + z) * (v : ℂ))) z =
        priceStripLaplace u (priceMomentCorrection p) z + gapTransform u 1 s := by
    rw [priceStripLaplace, gapTransform, priceStripLaplace, ← integral_add hC hF]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    unfold priceStripLaplaceIntegrand priceMomentCorrection
    simp only [hsq, pow_one]
    have he : (∫ v in (0 : ℝ)..u t, exp (-((rho p : ℂ) + z) * (v : ℂ)) - 1) =
        (∫ v in (0 : ℝ)..u t, exp (-((rho p : ℂ) + z) * (v : ℂ))) - (u t : ℂ) := by
      rw [intervalIntegral.integral_sub (show IntervalIntegrable
        (fun v : ℝ ↦ exp (-((rho p : ℂ) + z) * (v : ℂ))) volume 0 (u t) from
        (by fun_prop : Continuous _).intervalIntegrable _ _) (intervalIntegrable_const)]
      simp [intervalIntegral.integral_const, Complex.real_smul]
    rw [he]
    ring
  have hmoment := priceInitialMoment_eq_priceStripLaplace_real hb hs
  change priceInitialTransform p (fun w v ↦ exp (-w * (v : ℂ))) z =
    (priceStripScale p : ℂ) * priceStripLaplace u
      (fun z v ↦ exp (-((rho p : ℂ) + z) * (v : ℂ))) z at hmoment
  change priceBoundaryMomentInRoot p b z = (priceStripScale p : ℂ) * gapTransform u 1 (s : ℂ)
  rw [priceBoundaryMomentInRoot, hmoment, hS]
  ring

private theorem priceMoment_agrees_on_slit {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t))
    (hEq : SatisfiesGapEquation p (extendedBoundaryGap p b)) :
    EqOn (fun s ↦ priceBoundaryMomentInRoot p b (Complex.sqrt s))
      (fun s ↦ (priceStripScale p : ℂ) * initialGapContinuation p (extendedBoundaryGap p b) s)
      (slitHalfPlane 1) := by
  have hdec (t : ℝ) (ht : 0 < t) : |extendedBoundaryGap p b t| ≤ M * Real.exp (-t) := by
    rw [abs_of_nonneg (extendedBoundaryGap_mem_Icc hb t).1]
    exact hdecay t ht
  have huc := (continuous_extendedBoundaryGap hb).continuousOn (s := Ici 0)
  refine eqOn_slitHalfPlane_of_eq_real zero_le_one ?_
    (analyticOnNhd_const.mul (analyticOnNhd_initialGapContinuation p huc hM hdec)) ?_
  · intro s hs
    have hroot : Complex.sqrt s ∈ ({z | -(1 / 2 : ℝ) < z.re} ∩ {z | -1 < (z ^ 2).re}) := by
      change -(1 / 2 : ℝ) < (Complex.sqrt s).re ∧ -1 < ((Complex.sqrt s) ^ 2).re
      exact ⟨by have h := complexSqrt_re_pos hs.2; linarith, by
        rw [complexSqrt_sq]
        exact hs.1⟩
    exact ((analyticOnNhd_priceBoundaryMomentInRoot hb hM hdecay) _ hroot
      ).comp (analyticAt_complexSqrt hs.2)
  · intro s hs
    rw [complexSqrt_ofReal_nonneg (zero_lt_one.trans hs).le, priceBoundaryMoment_eq_real hb hM hdecay hs,
      initialGapContinuation_eqOn p (continuous_extendedBoundaryGap hb).measurable huc hM hdec hEq
        (show (s : ℂ) ∈ {s : ℂ | 0 < s.re} from by simpa using zero_lt_one.trans hs)]

private theorem priceMoment_agrees_on_bank {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t))
    (hEq : SatisfiesGapEquation p (extendedBoundaryGap p b)) (upper : Bool) :
    EqOn (fun s ↦ priceBoundaryMomentInRoot p b (bankSqrt upper (gapBankArgument upper s)))
      (fun s ↦ (priceStripScale p : ℂ) *
        initialGapInRoot p (extendedBoundaryGap p b) (bankSqrt upper (gapBankArgument upper s)))
      (gapBankStrip upper 1) := by
  let r := fun s ↦ bankSqrt upper (gapBankArgument upper s)
  have hr : Continuous r := (continuous_bankSqrt upper).comp (continuous_gapBankArgument upper)
  have hre (s : ℂ) : 0 ≤ (r s).re := bankSqrt_re_nonneg upper _
  have hsq {s : ℂ} (hs : s ∈ gapBankStrip upper 1) : -1 < ((r s) ^ 2).re := by
    exact (bankSqrt_gapBankArgument_sq upper hs.1).symm ▸ hs.2
  have hArg {s : ℂ} (hi : 0 < s.im) : r s = Complex.sqrt (gapBankArgument upper s) := by
    cases upper with
    | true => exact bankSqrt_true_eq hi.le
    | false => exact bankSqrt_false_eq (by change (-s).im < 0; simp [hi])
  refine gapBanks_eqOn_of_eqOn_continuations upper (priceMoment_agrees_on_slit hb hM hdecay hEq)
    ((analyticOnNhd_priceBoundaryMomentInRoot hb hM hdecay).continuousOn.comp hr.continuousOn
      (fun s hs ↦ ⟨show -(1 / 2 : ℝ) < (r s).re by linarith [hre s], hsq hs⟩)) ?_ ?_ ?_
  · apply continuousOn_const.mul
    have hc : ContinuousOn (initialGapInRoot p (extendedBoundaryGap p b))
        {z : ℂ | 0 ≤ z.re ∧ -1 < (z ^ 2).re} := by
      intro z hz
      have hn : z ≠ -1 := by
        intro he
        have hz' := hz.1
        norm_num [he] at hz'
      exact (analyticAt_initialGapInRoot p (continuous_extendedBoundaryGap hb).continuousOn hM
        (fun t ht ↦ by
          rw [abs_of_nonneg (extendedBoundaryGap_mem_Icc hb t).1]
          exact hdecay t ht) hn hz.2
        ).continuousAt.continuousWithinAt
    exact hc.comp hr.continuousOn (fun s hs ↦ ⟨hre s, hsq hs⟩)
  · intro s hs hi
    exact congrArg (priceBoundaryMomentInRoot p b) (hArg hi)
  · intro s hs hi
    exact congrArg (fun z ↦ (priceStripScale p : ℂ) * initialGapInRoot p (extendedBoundaryGap p b) z) (hArg hi)

private theorem integrableOn_priceInitialTransformIntegrand (p : Parameters) {K : ℝ → ℂ}
    (hK : Continuous K) {B : ℝ} (hKb : ∀ v ≥ 0, ‖K v‖ ≤ B) :
    IntegrableOn (fun v ↦ K v * priceInitialProfile p v) (Ioi 0) := by
  have hi := (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul
    (B * priceInitialEnvelope p)
  apply hi.mono'
  · exact (hK.continuousOn.mul ((continuousOn_priceInitialProfile p).mono Ioi_subset_Ici_self)
      ).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with v hv
    rw [norm_mul]
    exact (mul_le_mul (hKb v hv.le) (norm_priceInitialProfile_le p hv.le)
      (norm_nonneg _) ((norm_nonneg _).trans (hKb v hv.le))).trans_eq
        (by simp only [neg_mul, one_mul]; ring)

set_option maxHeartbeats 600000 in
private theorem priceInitialTransform_sub_root (p : Parameters) {d : ℝ} (hd : 0 ≤ d)
    {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h₀z : 0 ≤ z.re) (h₀w : 0 ≤ w.re)
    (hsq : w ^ 2 = z ^ 2) :
    priceInitialTransform p (fun a v ↦ priceDirichletGreen d v a) z -
        priceInitialTransform p (fun a v ↦ priceDirichletGreen d v a) w =
      priceSpatialKernel d (z ^ 2) * (priceInitialTransform p (fun a v ↦ exp (-a * (v : ℂ))) z -
        priceInitialTransform p (fun a v ↦ exp (-a * (v : ℂ))) w) := by
  have hG (a : ℂ) (ha : 0 ≤ a.re) :
      IntegrableOn (fun v ↦ priceDirichletGreen d v a * priceInitialProfile p v) (Ioi 0) := by
    have hcont : Continuous (fun v : ℝ ↦ priceDirichletGreen d v a) := by
      change Continuous ((fun w : ℂ × ℝ ↦ priceDirichletGreen d w.2 w.1) ∘ (fun v : ℝ ↦ (a, v)))
      exact (continuous_priceDirichletGreen d).comp (by fun_prop)
    exact integrableOn_priceInitialTransformIntegrand p hcont (B := d)
      (fun v hv ↦ (norm_priceDirichletGreen_le hd hv ha).trans (min_le_left _ _))
  have hE (a : ℂ) (ha : 0 ≤ a.re) :=
    integrableOn_priceInitialTransformIntegrand p
      (K := fun v ↦ exp (-a * (v : ℂ))) (by fun_prop) (B := 1) (by
        intro v hv
        rw [norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hv))
  simp only [priceInitialTransform]
  rw [← integral_sub (hG z h₀z) (hG w h₀w), ← integral_sub (hE z h₀z) (hE w h₀w),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only
  rw [← sub_mul, ← sub_mul, priceDirichletGreen_sub_of_sq_eq d v hz hw hsq, mul_assoc]

private theorem priceStripLaplace_sub_root {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t))
    {d : ℝ} (hd : 0 ≤ d) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h₀z : 0 ≤ z.re) (h₀w : 0 ≤ w.re) (hsq : w ^ 2 = z ^ 2) (hV : -1 < (z ^ 2).re) :
    priceStripLaplace (extendedBoundaryGap p b) (priceGreenSourceKernel p d) z -
        priceStripLaplace (extendedBoundaryGap p b) (priceGreenSourceKernel p d) w =
      priceSpatialKernel d (z ^ 2) *
        (priceStripLaplace (extendedBoundaryGap p b) (priceMomentCorrection p) z -
          priceStripLaplace (extendedBoundaryGap p b) (priceMomentCorrection p) w) := by
  let u := extendedBoundaryGap p b
  let G := priceGreenSourceKernel p d
  let C := priceMomentCorrection p
  let k := priceSpatialKernel d (z ^ 2)
  have hGw (a : ℂ) (ha₀ : 0 ≤ a.re) (haV : -1 < (a ^ 2).re) :
      IntegrableOn (priceStripLaplaceIntegrand u G a) (Ioi 0) :=
    integrableOn_priceStripLaplaceIntegrand (continuous_extendedBoundaryGap hb)
      (continuous_priceGreenSourceKernel p d) hM (Real.exp_nonneg _)
      (fun t _ ↦ extendedBoundaryGap_mem_Icc hb t) hdecay haV (fun v hv ↦ by
        simpa only [zero_mul, Real.exp_zero, mul_one] using
          norm_priceGreenSourceKernel_le p hd (R := 0) le_rfl (by simpa only [neg_zero] using ha₀) hv)
  have hVw : -1 < (w ^ 2).re := hsq.symm ▸ hV
  have hCz := integrableOn_priceMomentCorrection hb hM hdecay hV
  have hCw := integrableOn_priceMomentCorrection hb hM hdecay hVw
  change priceStripLaplace u G z - priceStripLaplace u G w =
    k * (priceStripLaplace u C z - priceStripLaplace u C w)
  unfold priceStripLaplace
  rw [← integral_sub (hGw z h₀z hV) (hGw w h₀w hVw), ← integral_sub hCz hCw, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hGi (a : ℂ) : IntervalIntegrable (G a) volume 0 (u t) :=
    ((continuous_priceGreenSourceKernel p d).comp
      (by fun_prop : Continuous (fun v : ℝ ↦ (a, v)))).intervalIntegrable _ _
  have hCi (a : ℂ) : IntervalIntegrable (C a) volume 0 (u t) :=
    ((continuous_priceMomentCorrection p).comp
      (by fun_prop : Continuous (fun v : ℝ ↦ (a, v)))).intervalIntegrable _ _
  have he :
      ((∫ v in (0 : ℝ)..u t, G z v) - ∫ v in (0 : ℝ)..u t, G w v) =
        k * ((∫ v in (0 : ℝ)..u t, C z v) - ∫ v in (0 : ℝ)..u t, C w v) := by
    rw [← intervalIntegral.integral_sub (hGi z) (hGi w), ← intervalIntegral.integral_sub (hCi z) (hCi w),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    change G z v - G w v = k * (C z v - C w v)
    dsimp only [G, C, k, priceGreenSourceKernel, priceMomentCorrection]
    rw [← mul_sub, priceDirichletGreen_sub_of_sq_eq d v hz hw hsq]
    have he (a : ℂ) : exp (-((rho p : ℂ) + a) * (v : ℂ)) =
        exp (-(rho p : ℂ) * (v : ℂ)) * exp (-a * (v : ℂ)) := by rw [← exp_add]; congr 1; ring
    rw [he z, he w]
    ring
  change priceStripLaplaceIntegrand u G z t - priceStripLaplaceIntegrand u G w t =
    k * (priceStripLaplaceIntegrand u C z t - priceStripLaplaceIntegrand u C w t)
  rw [priceStripLaplaceIntegrand, priceStripLaplaceIntegrand,
    priceStripLaplaceIntegrand, priceStripLaplaceIntegrand, hsq, ← mul_sub, ← mul_sub, he]
  ring

/-- The first cut of the price transform is the boundary jump multiplied by
the explicit sine kernel and the positive strip amplitude. -/
theorem priceGreenBanks_jump {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    {d : ℝ} (hd : 0 ≤ d) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t))
    (hEq : SatisfiesGapEquation p (extendedBoundaryGap p b)) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    gapBanksJump (priceGreenBank p b d) x =
      (priceStripScale p : ℂ) * priceJumpMultiplier d (x : ℂ) *
        initialJumpPullback p (extendedBoundaryGap p b) (Real.sqrt x) := by
  rcases hx.1.eq_or_lt with he | hx₀
  · subst x
    have hU := priceGreenBank_nonneg_real p b d true (x := 0) le_rfl
    have hL := priceGreenBank_nonneg_real p b d false (x := 0) le_rfl
    have he : priceGreenBank p b d true 0 = priceGreenBank p b d false 0 := by
      simpa [gapBankArgument] using hU.trans hL.symm
    simp [gapBanksJump, he, initialJumpPullback]
  let z := bankSqrt false (-(x : ℂ))
  let w := bankSqrt true (-(x : ℂ))
  have hzsq : z ^ 2 = -(x : ℂ) := by
    simpa only [z, gapBankArgument, Bool.false_eq_true, ite_false] using
      bankSqrt_gapBankArgument_sq false (s := (x : ℂ)) (by simp)
  have hwsq : w ^ 2 = -(x : ℂ) := by
    simpa only [w, gapBankArgument, ite_true] using
      bankSqrt_gapBankArgument_sq true (s := -(x : ℂ)) (by simp)
  have hsq : w ^ 2 = z ^ 2 := hwsq.trans hzsq.symm
  have hn : -(x : ℂ) ≠ 0 := neg_ne_zero.mpr (ofReal_ne_zero.mpr hx₀.ne')
  have hz : z ≠ 0 := by
    intro he
    apply hn
    simpa [he] using hzsq.symm
  have hw : w ≠ 0 := by
    intro he
    apply hn
    simpa [he] using hwsq.symm
  have hz₀ : 0 ≤ z.re := bankSqrt_re_nonneg _ _
  have hw₀ : 0 ≤ w.re := bankSqrt_re_nonneg _ _
  have hV : -1 < (z ^ 2).re := by rw [hzsq, neg_re, ofReal_re]; linarith [hx.2]
  have hDiff : priceGreenInRoot p b d z - priceGreenInRoot p b d w =
      priceSpatialKernel d (z ^ 2) * (priceBoundaryMomentInRoot p b z - priceBoundaryMomentInRoot p b w) := by
    unfold priceGreenInRoot priceBoundaryMomentInRoot
    rw [show ∀ a b c f g : ℂ, (a - c * b) - (f - c * g) = (a - f) - c * (b - g) by intros; ring,
      priceInitialTransform_sub_root p hd hz hw hz₀ hw₀ hsq,
      priceStripLaplace_sub_root hb hM hdecay hd hz hw hz₀ hw₀ hsq hV]
    ring
  have hL := priceMoment_agrees_on_bank hb hM hdecay hEq false (x := (x : ℂ))
    (by simpa [gapBankStrip, gapBankArgument] using hx.2)
  have hU := priceMoment_agrees_on_bank hb hM hdecay hEq true (x := -(x : ℂ))
    (by simpa [gapBankStrip, gapBankArgument] using hx.2)
  change priceBoundaryMomentInRoot p b z =
    (priceStripScale p : ℂ) * initialGapInRoot p (extendedBoundaryGap p b) z at hL
  change priceBoundaryMomentInRoot p b w =
    (priceStripScale p : ℂ) * initialGapInRoot p (extendedBoundaryGap p b) w at hU
  rw [gapBanksJump, ite_eq_left hx.1]
  change (priceGreenInRoot p b d z - priceGreenInRoot p b d w) / _ = _
  rw [hDiff, hzsq, hL, hU]
  have hz' : z = -I * (Real.sqrt x : ℂ) := by
    dsimp [z]
    rw [bankSqrt_neg_real false hx.1]
    norm_num
    ring
  have hw' : w = I * (Real.sqrt x : ℂ) := by
    dsimp [w]
    rw [bankSqrt_neg_real true hx.1]
    norm_num
    ring
  rw [hz', hw', priceJumpMultiplier, initialJumpPullback]
  ring

end AmericanPut
