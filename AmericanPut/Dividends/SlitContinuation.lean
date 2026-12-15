import AmericanPut.Analysis.InitialExpansion
import AmericanPut.Analysis.FiniteCutIteration
import AmericanPut.Analysis.TruncatedQuadrantContinuation
import AmericanPut.Dividends.GapContinuation
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # The first slit continuation of the dividend gap transform -/

namespace AmericanPut.Dividends

open Complex Filter Formal MeasureTheory PowerSeries Set
open scoped ComplexConjugate ContDiff PowerSeries Topology

/-- The analytic branch in the square-root variable, with R the transform
of the initial perpetual-minus-expiry profile. -/
noncomputable def gapSquareRootBranch (u : ℝ → ℝ) (R : ℂ → ℂ) (A D ρ ℓ : ℂ) (z : ℂ) : ℂ :=
  R z + dividendGapRemainder u 1 A D ρ ℓ z

theorem analyticOnNhd_gapSquareRootBranch {u : ℝ → ℝ} {R : ℂ → ℂ} (A D ρ ℓ : ℂ)
    (hR : AnalyticOnNhd ℂ R {z | -1 < z.re})
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    AnalyticOnNhd ℂ (gapSquareRootBranch u R A D ρ ℓ)
      {z | -1 < z.re ∧ -1 < (z ^ 2).re} := by
  intro z hz
  exact (hR z hz.1).add
    (analyticOnNhd_dividendGapRemainder 1 A D ρ ℓ hu hM hdecay z (by simpa using hz.2))

/-- The principal-square-root lift to the transform variable. -/
noncomputable def dividendGapContinuation (u : ℝ → ℝ) (R : ℂ → ℂ) (A D ρ ℓ : ℂ) (s : ℂ) : ℂ :=
  gapSquareRootBranch u R A D ρ ℓ (Complex.sqrt s)

theorem analyticOnNhd_dividendGapContinuation {u : ℝ → ℝ} {R : ℂ → ℂ} (A D ρ ℓ : ℂ)
    (hR : AnalyticOnNhd ℂ R {z | -1 < z.re})
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    AnalyticOnNhd ℂ (dividendGapContinuation u R A D ρ ℓ) (slitHalfPlane 1) := by
  intro s hs
  have hre := complexSqrt_re_pos hs.2
  have hbranch : Complex.sqrt s ∈ {z : ℂ | -1 < z.re ∧ -1 < (z ^ 2).re} :=
    ⟨(by norm_num : (-1 : ℝ) < 0).trans hre, by simpa [complexSqrt_sq] using hs.1⟩
  exact ((analyticOnNhd_gapSquareRootBranch A D ρ ℓ hR hu hM hdecay) _ hbranch).comp
    (analyticAt_complexSqrt hs.2)

/-- Agreement with the normalized heat transform on the positive real ray
determines the same agreement on the entire right half-plane. -/
theorem dividendGapContinuation_eqOn {u : ℝ → ℝ} {R : ℂ → ℂ} (A D ρ ℓ : ℂ)
    (hR : AnalyticOnNhd ℂ R {z | -1 < z.re})
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hEq : ∀ z : ℝ, 1 < z →
      gapSquareRootBranch u R A D ρ ℓ z = gapTransform u 1 ((z : ℂ) ^ 2)) :
    EqOn (dividendGapContinuation u R A D ρ ℓ) (gapTransform u 1) {s | 0 < s.re} := by
  let U := {s : ℂ | 0 < s.re}
  have hsub : U ⊆ slitHalfPlane 1 := by
    intro s hs
    exact ⟨(by norm_num : -(1 : ℝ) < 0).trans hs, Or.inl hs⟩
  have hC : AnalyticOnNhd ℂ (dividendGapContinuation u R A D ρ ℓ) U :=
    (analyticOnNhd_dividendGapContinuation A D ρ ℓ hR hu hM hdecay).mono hsub
  have hT : AnalyticOnNhd ℂ (gapTransform u 1) U := by
    simpa [U] using analyticOnNhd_gapTransform humeas hM hdecay 1
  have hU : IsPreconnected U :=
    ((convex_Ioi (0 : ℝ)).linear_preimage reCLM.toLinearMap).isPreconnected
  apply eqOn_of_analyticOnNhd_of_eq_real_tail hC hT hU (a := 2) (by simp [U])
  intro t ht
  have ht₀ : 0 ≤ t := by linarith
  have hs : 1 < Real.sqrt t := (Real.lt_sqrt (by norm_num)).2 (by nlinarith)
  have hsquare : ((Real.sqrt t : ℝ) : ℂ) ^ 2 = (t : ℂ) := by
    exact_mod_cast Real.sq_sqrt ht₀
  rw [dividendGapContinuation, complexSqrt_ofReal_nonneg ht₀, hEq _ hs, hsquare]

private theorem exists_growth_dividendGapContinuation {u : ℝ → ℝ} {R : ℂ → ℂ}
    (A D ρ ℓ : ℂ) {M L K : ℝ} (hM : 0 ≤ M) (hL : L < 1) (hK : 0 ≤ K)
    (hR : ∀ z : ℂ, 0 ≤ z.re → ‖R z‖ ≤ K)
    (hdecay : ∀ t > 0, 0 ≤ u t ∧ u t ≤ M * Real.exp (-t)) :
    ∃ C ≥ (0 : ℝ), ∀ s : ℂ, -L ≤ s.re →
      ‖dividendGapContinuation u R A D ρ ℓ s‖ ≤ C * (1 + ‖s‖) := by
  have hδ : 0 < 1 - L := by linarith
  let weight (a : ℂ) : ℝ := (1 + ‖a‖) * M ^ 2 * Real.exp (|a.re| * M) / (1 - L)
  have hw (a : ℂ) : 0 ≤ weight a := by positivity
  refine ⟨K + ‖A‖ * weight ρ + ‖D‖ * weight (ρ - ℓ), by positivity, ?_⟩
  intro s hs
  let z := Complex.sqrt s
  have hz : 0 ≤ z.re := by
    change 0 ≤ (Complex.sqrt s).re
    by_cases him : 0 ≤ s.im
    · rw [← bankSqrt_true_eq him]
      exact bankSqrt_re_nonneg true s
    · rw [← bankSqrt_false_eq (lt_of_not_ge him)]
      exact bankSqrt_re_nonneg false s
  have hsq : z ^ 2 = s := complexSqrt_sq s
  have hdepth : 0 < (z ^ 2).re + (1 : ℕ) := by rw [hsq]; norm_num; linarith
  have hnorm : ‖z‖ ≤ 1 + ‖s‖ := by
    have h := congrArg norm hsq
    rw [norm_pow] at h
    nlinarith [sq_nonneg (‖z‖ - 1)]
  have hrem (a : ℂ) : ‖continuedGapRemainder u 1 a z‖ ≤ weight a * (1 + ‖s‖) := by
    have hnorm' : ‖a + z‖ ≤ (1 + ‖a‖) * (1 + ‖s‖) := by
      calc
        _ ≤ ‖a‖ + ‖z‖ := norm_add_le _ _
        _ ≤ _ := by nlinarith [norm_nonneg a, norm_nonneg s, mul_nonneg (norm_nonneg a) (norm_nonneg s)]
    have hbound := norm_continuedGapRemainder_le 1 (ρ := a) hz hdepth hM hdecay
    simp only [pow_one, Nat.cast_one] at hbound
    refine hbound.trans ?_
    have hden : 1 - L ≤ (z ^ 2).re + 1 := by rw [hsq]; linarith
    calc
      _ ≤ ‖a + z‖ * M ^ 2 * Real.exp (|a.re| * M) / (1 - L) := by
        gcongr
      _ ≤ ((1 + ‖a‖) * (1 + ‖s‖)) * M ^ 2 * Real.exp (|a.re| * M) / (1 - L) := by
        gcongr
      _ = _ := by unfold weight; ring
  unfold dividendGapContinuation gapSquareRootBranch dividendGapRemainder
  change ‖R z + (A * continuedGapRemainder u 1 ρ z - D * continuedGapRemainder u 1 (ρ - ℓ) z)‖ ≤ _
  calc
    _ ≤ ‖R z‖ + (‖A * continuedGapRemainder u 1 ρ z‖ + ‖D * continuedGapRemainder u 1 (ρ - ℓ) z‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ K * (1 + ‖s‖) +
        (‖A‖ * (weight ρ * (1 + ‖s‖)) + ‖D‖ * (weight (ρ - ℓ) * (1 + ‖s‖))) := by
      simp only [norm_mul]
      have hR' : ‖R z‖ ≤ K * (1 + ‖s‖) := (hR z hz).trans (by nlinarith [norm_nonneg s])
      exact add_le_add hR' (add_le_add (mul_le_mul_of_nonneg_left (hrem ρ) (norm_nonneg A))
        (mul_le_mul_of_nonneg_left (hrem (ρ - ℓ)) (norm_nonneg D)))
    _ = _ := by ring

/-- The two banks of the first cut evaluated at opposite square roots. -/
noncomputable def dividendJumpPullback (u : ℝ → ℝ) (R : ℂ → ℂ) (A D ρ ℓ : ℂ) (w : ℂ) : ℂ :=
  (gapSquareRootBranch u R A D ρ ℓ (-Complex.I * w) -
    gapSquareRootBranch u R A D ρ ℓ (Complex.I * w)) / (2 * Real.pi * Complex.I)

/-- Invert the first cut of the dividend boundary transform, including each time derivative. -/
theorem dividendGap_finiteCut {u : ℝ → ℝ} {R : ℂ → ℂ} (A D ρ ℓ : ℂ)
    (hR : AnalyticOnNhd ℂ R {z | -1 < z.re})
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M K L : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hRbound : ∀ z : ℂ, 0 ≤ z.re → ‖R z‖ ≤ K)
    (hdecay : ∀ t > 0, 0 ≤ u t ∧ u t ≤ M * Real.exp (-t))
    (hEq : ∀ z : ℝ, 1 < z →
      gapSquareRootBranch u R A D ρ ℓ z = gapTransform u 1 ((z : ℂ) ^ 2))
    (hL : L ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ x > 0, ContDiffAt ℝ ∞ (scaledGap u) x)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ x ≥ 1,
      ‖iteratedDeriv n (scaledGap u) x‖ ≤ N * Real.exp x)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ 2, ‖iteratedDeriv m (scaledGap u) t -
      finiteCutIntegral (fun x ↦ dividendJumpPullback u R A D ρ ℓ (Real.sqrt x)) m L t‖ ≤
      C * Real.exp (-(L - ε) * t) := by
  have hδ (t : ℝ) (ht : 0 < t) : |u t| ≤ M * Real.exp (-t) := by
    simpa only [abs_of_nonneg (hdecay t ht).1] using (hdecay t ht).2
  let F := dividendGapContinuation u R A D ρ ℓ
  let bank (upper : Bool) (s : ℂ) :=
    gapSquareRootBranch u R A D ρ ℓ (bankSqrt upper (gapBankArgument upper s))
  have hbranch := analyticOnNhd_gapSquareRootBranch A D ρ ℓ hR hu hM hδ
  have hcont (upper : Bool) : ContinuousOn (bank upper) (gapBankStrip upper 1) :=
    hbranch.continuousOn.comp ((continuous_bankSqrt upper).comp
      (continuous_gapBankArgument upper)).continuousOn (fun s hs ↦ by
      change 0 ≤ s.im ∧ -1 < (gapBankArgument upper s).re at hs
      exact ⟨by linarith [bankSqrt_re_nonneg upper (gapBankArgument upper s)],
        by rw [bankSqrt_gapBankArgument_sq upper hs.1]; exact hs.2⟩)
  have hupper : ContinuousOn (bank true) (Icc (-L) 2 ×ℂ Ici 0) :=
    (hcont true).mono (fun s hs ↦ by
      obtain ⟨hre, him⟩ := mem_reProdIm.mp hs
      exact ⟨him, by simpa [gapBankArgument] using (lt_of_lt_of_le (neg_lt_neg hL.2) hre.1)⟩)
  have hlower : ContinuousOn (bank false) (Icc (-2) L ×ℂ Ici 0) :=
    (hcont false).mono (fun s hs ↦ by
      obtain ⟨hre, him⟩ := mem_reProdIm.mp hs
      exact ⟨him, by simp only [gapBankArgument, Bool.false_eq_true, ite_false, neg_re]; linarith [hre.2, hL.2]⟩)
  have hbank (upper : Bool) {s : ℂ} (hs : 0 < s.im) :
      bank upper s = F (gapBankArgument upper s) := by
    simp only [bank, F, dividendGapContinuation, bankSqrt_gapBankArgument_eq upper hs]
  obtain ⟨B, hB, hgrowth⟩ := exists_growth_dividendGapContinuation A D ρ ℓ hM hL.2 hK hRbound hdecay
  obtain ⟨C, hC, hcut⟩ := gapFiniteCut_inversion_of_continuation humeas hL.1.le hL.2 hδ hreg hderiv
    (analyticOnNhd_dividendGapContinuation A D ρ ℓ hR hu hM hδ)
    ((dividendGapContinuation_eqOn A D ρ ℓ hR humeas hu hM hδ hEq).mono
      (fun s hs ↦ show 0 < s.re from zero_lt_one.trans hs)) hB 1 (fun s hs _ ↦ by simpa using hgrowth s hs)
    hupper hlower (fun s hs ↦ hbank true (mem_reProdIm.mp hs).2)
    (fun s hs ↦ hbank false (mem_reProdIm.mp hs).2) hε m
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  suffices heq : finiteCutIntegral (fun x ↦ (bank false (x : ℂ) - bank true (-(x : ℂ))) /
      (2 * (Real.pi : ℂ) * I)) m L t =
      finiteCutIntegral (fun x ↦ dividendJumpPullback u R A D ρ ℓ (Real.sqrt x)) m L t by
    rw [← heq]
    exact hcut t ht
  unfold finiteCutIntegral
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hL.1.le] at hx
  simp [bank, gapBankArgument, bankSqrt_neg_real _ hx.1, dividendJumpPullback, mul_comm I]

private theorem abs_sqrt_difference_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm (Real.sqrt x) (Real.sqrt y), abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hxy)
  apply Real.abs_le_sqrt
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
    mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr (Real.sqrt_le_sqrt hxy))]

/-- The initial jump is Hölder continuous up to each cut strictly before one. -/
theorem dividendJump_holder {u : ℝ → ℝ} {R : ℂ → ℂ} (A D ρ ℓ : ℂ)
    (hR : AnalyticOnNhd ℂ R {z | -1 < z.re}) (hu : ContinuousOn u (Ici 0)) {M L : ℝ}
    (hM : 0 ≤ M) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) (hL : L ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun x ↦ dividendJumpPullback u R A D ρ ℓ (Real.sqrt x)) (Icc 0 L) ∧
    ∃ C ≥ (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) L, ∀ y ∈ Icc (0 : ℝ) L,
      ‖dividendJumpPullback u R A D ρ ℓ (Real.sqrt x) -
        dividendJumpPullback u R A D ρ ℓ (Real.sqrt y)‖ ≤ C * |x - y| ^ (1 / 2 : ℝ) := by
  let J (x : ℝ) := dividendJumpPullback u R A D ρ ℓ (x : ℂ)
  have hG := analyticOnNhd_gapSquareRootBranch A D ρ ℓ hR hu hM hdecay
  have hbank (a : ℂ) (ha : a.re = 0) (ha₂ : a ^ 2 = -1) :
      MapsTo (fun x : ℝ ↦ a * (x : ℂ)) (Icc 0 (Real.sqrt L))
        {z : ℂ | -1 < z.re ∧ -1 < (z ^ 2).re} := by
    intro x hx
    have hx₂ := pow_le_pow_left₀ hx.1 hx.2 2
    rw [Real.sq_sqrt hL.1.le] at hx₂
    simp only [Set.mem_ofPred_eq, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, ha, zero_mul,
      mul_pow, ha₂, neg_one_mul, neg_re]
    rw [← ofReal_pow, ofReal_re]
    exact ⟨by norm_num, by linarith [hL.2]⟩
  have hJa : AnalyticOnNhd ℂ (dividendJumpPullback u R A D ρ ℓ)
      {z : ℂ | -1 < ((-I * z) ^ 2).re ∧ -1 < ((I * z) ^ 2).re ∧
        -1 < (-I * z).re ∧ -1 < (I * z).re} := by
    intro z hz
    unfold dividendJumpPullback
    exact (((hG _ ⟨hz.2.2.1, hz.1⟩).comp (by fun_prop)).sub
      ((hG _ ⟨hz.2.2.2, hz.2.1⟩).comp (by fun_prop))).div_const
  obtain ⟨B, hB⟩ := exists_lipschitzOnWith_analyticOnNhd_comp_interval
    (F := dividendJumpPullback u R A D ρ ℓ) (g := fun x : ℝ ↦ (x : ℂ)) hJa
    (fun x _ ↦ ofRealCLM.analyticAt x) (fun x hx ↦ by
      have hm := hbank (-I) (by simp) (by simp [I_sq]) hx
      have hp := hbank I (by simp) I_sq hx
      exact ⟨hm.2, hp.2, hm.1, hp.1⟩)
  have hroot (x : ℝ) (hx : x ∈ Icc 0 L) : Real.sqrt x ∈ Icc 0 (Real.sqrt L) :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hx.2⟩
  have hcontinuous : ContinuousOn (fun x ↦ J (Real.sqrt x)) (Icc 0 L) :=
    hB.continuousOn.comp Real.continuous_sqrt.continuousOn hroot
  refine ⟨hcontinuous, B, B.coe_nonneg, ?_⟩
  intro x hx y hy
  have h := hB.dist_le_mul _ (hroot x hx) _ (hroot y hy)
  rw [dist_eq_norm, Real.dist_eq] at h
  rw [← Real.sqrt_eq_rpow]
  exact h.trans (mul_le_mul_of_nonneg_left (abs_sqrt_difference_le hx.1 hy.1) B.coe_nonneg)

theorem analyticAt_dividendJumpPullback {u : ℝ → ℝ} {R : ℂ → ℂ} (A D ρ ℓ : ℂ)
    (hR : AnalyticOnNhd ℂ R {z | -1 < z.re})
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    AnalyticAt ℂ (dividendJumpPullback u R A D ρ ℓ) 0 := by
  have h := analyticOnNhd_gapSquareRootBranch A D ρ ℓ hR hu hM hdecay (0 : ℂ)
    (by norm_num : (0 : ℂ) ∈ {z | -1 < z.re ∧ -1 < (z ^ 2).re})
  have hneg : AnalyticAt ℂ (fun w : ℂ ↦ -Complex.I * w) 0 := by fun_prop
  have hpos : AnalyticAt ℂ (fun w : ℂ ↦ Complex.I * w) 0 := by fun_prop
  exact ((h.comp_of_eq hneg (by simp)).sub (h.comp_of_eq hpos (by simp))).div_const

/-- The leading density coefficient is the negative square-root derivative divided by π. -/
theorem deriv_dividendJumpPullback_zero {u : ℝ → ℝ} {R : ℂ → ℂ} (A D ρ ℓ : ℂ)
    (hR : AnalyticOnNhd ℂ R {z | -1 < z.re})
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    deriv (dividendJumpPullback u R A D ρ ℓ) 0 =
      -deriv (gapSquareRootBranch u R A D ρ ℓ) 0 / (Real.pi : ℂ) := by
  let G := gapSquareRootBranch u R A D ρ ℓ
  let d := deriv G 0
  have hG : HasDerivAt G d 0 :=
    ((analyticOnNhd_gapSquareRootBranch A D ρ ℓ hR hu hM hdecay) 0 (by norm_num)).differentiableAt.hasDerivAt
  have h (c : ℂ) : HasDerivAt (fun w ↦ G (c * w)) (d * c) 0 := by
    have hc : HasDerivAt (fun w : ℂ ↦ c * w) c 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
    have hG' : HasDerivAt G d (c * 0) := by simpa using hG
    exact hG'.comp 0 hc
  have hJ : HasDerivAt (dividendJumpPullback u R A D ρ ℓ)
      ((d * (-I) - d * I) / (2 * (Real.pi : ℂ) * I)) 0 :=
    ((h (-I)).sub (h I)).div_const _
  rw [hJ.deriv]
  change (d * (-I) - d * I) / (2 * (Real.pi : ℂ) * I) = -d / (Real.pi : ℂ)
  field_simp [I_ne_zero, ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

/-- A nonzero derivative of the dividend jump at the origin determines the
nonzero leading coefficient of the formal Laplace sector. -/
theorem dividendJump_normalizedBase {u : ℝ → ℝ} {R : ℂ → ℂ} (A D ρ ℓ : ℂ)
    (hR : AnalyticOnNhd ℂ R {z | -1 < z.re})
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hlead : deriv (dividendJumpPullback u R A D ρ ℓ) 0 ≠ 0) :
    ∃ (a base : ℂ⟦X⟧) (r : ℝ), 0 < r ∧
      HasHalfPowerExpansion (fun x ↦ dividendJumpPullback u R A D ρ ℓ (Real.sqrt x)) a r ∧
      formalLaplace a = X ^ 3 * base ∧ coeff 0 base ≠ 0 := by
  obtain ⟨a, r, hr, ha, ha₂, ha₃⟩ := HasHalfPowerExpansion.of_analyticAt_sqrt_coefficients
    (analyticAt_dividendJumpPullback A D ρ ℓ hR hu hM hdecay)
  have hzero : coeff 2 a = 0 := by simpa [dividendJumpPullback] using ha₂
  let base := PowerSeries.mk fun n ↦ coeff (n + 3) (formalLaplace a)
  refine ⟨a, base, r, hr, ha, ?_, ?_⟩
  · ext n
    rw [coeff_X_pow_mul']
    split_ifs with hn
    · rw [show coeff (n - 3) base = coeff (n - 3 + 3) (formalLaplace a) from coeff_mk _ _,
        Nat.sub_add_cancel hn]
    · have haz : coeff n a = 0 := by
        by_cases he : n = 2
        · simpa only [he] using hzero
        · exact ha.1 n (by omega)
      simp only [coeff_formalLaplace, haz, mul_zero]
  · rw [show coeff 0 base = coeff 3 (formalLaplace a) from coeff_mk _ _, coeff_formalLaplace, ha₃]
    exact mul_ne_zero (gammaWeight_ne_zero (by decide)) hlead

private noncomputable def dividendJumpRegularPart (u : ℝ → ℝ) (R : ℂ → ℂ)
    (A D ρ ℓ w : ℂ) : ℂ :=
  ((R (-I * w) + dividendGapRemainder u 2 A D ρ ℓ (-I * w)) -
    (R (I * w) + dividendGapRemainder u 2 A D ρ ℓ (I * w))) / (2 * Real.pi * I)

private theorem dividendJumpPullback_eq_regularPart {u : ℝ → ℝ} {R : ℂ → ℂ}
    (A D ρ ℓ w : ℂ) (hAD : A - D = 1) (hu : Measurable u) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) (hw : (w ^ 2).re < 1)
    (hρ : ρ + I * w ≠ 0) (hℓ : ρ - ℓ + I * w ≠ 0)
    (hρ' : ρ + -I * w ≠ 0) (hℓ' : ρ - ℓ + -I * w ≠ 0) :
    dividendJumpPullback u R A D ρ ℓ w =
      dividendJumpRegularPart u R A D ρ ℓ w - w / (2 * Real.pi) * gapTransform u 2 (-(w ^ 2)) := by
  have hsq : (I * w) ^ 2 = -(w ^ 2) := by rw [mul_pow, I_sq, neg_one_mul]
  have hz : 0 < ((I * w) ^ 2).re + 1 := by rw [hsq, neg_re]; linarith
  have h := dividendGapRemainder_quadratic_odd A D ρ ℓ (I * w) hAD hu hM hdecay hz hρ hℓ
    (by simpa only [neg_mul] using hρ') (by simpa only [neg_mul] using hℓ')
  rw [hsq, ← neg_mul] at h
  unfold dividendJumpPullback dividendJumpRegularPart gapSquareRootBranch
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hp, I_ne_zero]
  simp only [neg_mul] at h ⊢
  linear_combination -h

private theorem continuedGapSquareBanks_eq_before_one {u : ℝ → ℝ} {D : ℝ → ℂ}
    (humeas : Measurable u) {M L l B C K : ℝ}
    (hM : 0 ≤ M) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hD : Continuous D) (hDi : Integrable D) (hD0 : ∀ x ≤ 0, D x = 0)
    (hL : 0 ≤ L) (hDL : ∀ x ≥ L, D x = 0) (hl : 0 ≤ l)
    (hK : ∀ x, ‖D x‖ ≤ K) (hHolder : ∀ x y, ‖D x - D y‖ ≤ B * |x - y| ^ (1 / 2 : ℝ))
    {N : ℝ} (hN : 1 ≤ N) (hMN : M ≤ N) (hC : 0 ≤ C)
    (hDN : ∀ t > 0, ‖densityLaplace D t‖ ≤ N)
    (herr : ∀ t > 0, ‖scaledGap u t - densityLaplace D t‖ ≤ C * Real.exp (-l * t)) :
    (∀ x : ℝ, x < 1 → continuedPowerUpperBank (scaledGap u) D 1 (-(x : ℂ)) =
      gapTransform u 2 (-(x : ℂ))) ∧
    (∀ x : ℝ, x < 1 → continuedPowerReflectedLowerBank (scaledGap u) D 1 (x : ℂ) =
      gapTransform u 2 (-(x : ℂ))) := by
  have hS : Measurable (scaledGap u) := by unfold scaledGap; fun_prop
  have hN' (t : ℝ) (ht : 0 < t) := (norm_scaledGap_le hdecay ht).trans hMN
  have hErr := analyticOnNhd_laplacePowerError_density hS hD hL hDL hN hC hN' hDN herr 1
  obtain ⟨hUc, hLc⟩ := continuousOn_continuedPowerBanks hD hDi hD0 hL hDL
    (by norm_num : (0 : ℝ) < 1 / 2) hK hHolder 1 hErr
  have heq : EqOn (continuedPowerTransform (scaledGap u) D 1) (gapTransform u 2) (slitHalfPlane 1) := by
    intro s hs
    have h := hs.1
    rw [continuedPowerTransform_eq hS hD hDi hD0 hL hDL (fun t ht ↦ norm_scaledGap_le hdecay ht) 1
      (by simp; change -1 < s.re at h; linarith)]
    exact (gapTransform_eq_shiftedLaplacePower u 1 s).symm
  have hGc : ContinuousOn (gapTransform u 2) {s : ℂ | -1 < s.re} :=
    (analyticOnNhd_gapTransform humeas hM hdecay 2).continuousOn.mono (fun s h ↦ by
      change -1 < s.re at h
      change 1 - (2 : ℝ) < s.re
      linarith)
  have hmatch (upper : Bool) : EqOn
      (if upper then continuedPowerUpperBank (scaledGap u) D 1
        else continuedPowerReflectedLowerBank (scaledGap u) D 1)
      (fun s ↦ gapTransform u 2 (gapBankArgument upper s)) (gapBankStrip upper 1) := by
    apply gapBanks_eqOn_of_eqOn_continuations upper heq
    · cases upper
      · apply hLc.mono
        intro s hs
        refine ⟨hs.1, ?_⟩
        have hr : -1 < (-s).re := hs.2
        simp only [Nat.cast_one, add_re, one_re]
        linarith
      · apply hUc.mono
        intro s hs
        refine ⟨hs.1, ?_⟩
        have hr : -1 < s.re := hs.2
        simp only [Nat.cast_one, add_re, one_re]
        linarith
    · exact hGc.comp (continuous_gapBankArgument upper).continuousOn (fun _ hs ↦ hs.2)
    · intro s _ hs
      cases upper
      · exact continuedPowerReflectedLowerBank_eq _ hs
      · exact continuedPowerUpperBank_eq _ hs
    · intro _ _ _
      rfl
  constructor
  · intro x hx
    exact hmatch true (x := -(x : ℂ)) (by simp [gapBankStrip, gapBankArgument, hx])
  · intro x hx
    exact hmatch false (x := (x : ℂ)) (by simp [gapBankStrip, gapBankArgument, hx])


/-- The domain around the first branch point where both square-root arguments
stay in the initial heat transform's half-plane. -/
def dividendJumpRegion (l : ℝ) : Set ℂ :=
  {s | 0 ≤ s.re ∧ s.re < 1 + l ∧ |(Complex.sqrt s).im| < 1}

private theorem analyticAt_dividendJumpRegularPart {u : ℝ → ℝ} {R : ℂ → ℂ}
    (A D ρ ℓ : ℂ) (hR : AnalyticOnNhd ℂ R {z | -1 < z.re})
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) {w : ℂ}
    (hw : |w.im| < 1) (hsq : (w ^ 2).re < 2) :
    AnalyticAt ℂ (dividendJumpRegularPart u R A D ρ ℓ) w := by
  have hneg : AnalyticAt ℂ (fun z ↦ -I * z) w := analyticAt_const.mul analyticAt_id
  have hpos : AnalyticAt ℂ (fun z ↦ I * z) w := analyticAt_const.mul analyticAt_id
  have hρ₁ : -1 < (-I * w).re := by simpa [mul_re] using (abs_lt.mp hw).1
  have hρ₂ : -1 < (I * w).re := by
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub]
    linarith [(abs_lt.mp hw).2]
  have hA := analyticOnNhd_dividendGapRemainder 2 A D ρ ℓ hu hM hdecay
  have hA' (a : ℂ) (ha : a ^ 2 = -1) : AnalyticAt ℂ (dividendGapRemainder u 2 A D ρ ℓ) (a * w) :=
    hA _ (by simp only [Set.mem_ofPred_eq, mul_pow, ha, neg_one_mul, neg_re]; norm_num; linarith)
  unfold dividendJumpRegularPart
  have hnR := (hR _ hρ₁).comp (f := fun z ↦ -I * z) hneg
  have hpR := (hR _ hρ₂).comp (f := fun z ↦ I * z) hpos
  have hnA := (hA' (-I) (by simpa only [neg_sq] using I_sq)).comp (f := fun z ↦ -I * z) hneg
  have hpA := (hA' I I_sq).comp (f := fun z ↦ I * z) hpos
  exact ((hnR.add hnA).sub (hpR.add hpA)).div_const

set_option maxHeartbeats 900000 in
/-- The continuations above and below the initial boundary jump satisfy
the quadratic jump on every sufficiently short interval after one. -/
theorem exists_dividend_firstJump_banks {u : ℝ → ℝ} {R : ℂ → ℂ} (A D : ℂ) (ρ ℓ : ℝ)
    (hAD : A - D = 1) (hR : AnalyticOnNhd ℂ R {z | -1 < z.re})
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M K l L : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hRbound : ∀ z : ℂ, 0 ≤ z.re → ‖R z‖ ≤ K)
    (hdecay : ∀ t > 0, 0 ≤ u t ∧ u t ≤ M * Real.exp (-t))
    (hEq : ∀ z : ℝ, 1 < z →
      gapSquareRootBranch u R A D ρ ℓ z = gapTransform u 1 ((z : ℂ) ^ 2))
    (hl : 0 < l) (hlL : l < L) (hL : L < 1)
    (hreg : ∀ x > 0, ContDiffAt ℝ ∞ (scaledGap u) x)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ x ≥ 1,
      ‖iteratedDeriv n (scaledGap u) x‖ ≤ N * Real.exp x) :
    ∃ upper lower : ℂ → ℂ,
      AnalyticOnNhd ℂ upper (dividendJumpRegion l ∩ {s | 0 < s.im}) ∧
      AnalyticOnNhd ℂ lower (dividendJumpRegion l ∩ {s | s.im < 0}) ∧
      ContinuousOn upper (dividendJumpRegion l ∩ {s | 0 ≤ s.im}) ∧
      ContinuousOn lower (dividendJumpRegion l ∩ {s | s.im ≤ 0}) ∧
      upper 0 = 0 ∧ lower 0 = 0 ∧
      (∀ x ∈ Ico (0 : ℝ) 1, upper x = dividendJumpPullback u R A D ρ ℓ (Real.sqrt x)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, lower x = upper x) ∧
      ∀ x ∈ Ioo (0 : ℝ) l, lower (↑(x + 1) : ℂ) - upper (↑(x + 1) : ℂ) =
        I * (Real.sqrt (x + 1) : ℂ) * rayConvolution (fun y : ℝ ↦ upper y) (fun y : ℝ ↦ upper y) x := by
  let Y (x : ℝ) := dividendJumpPullback u R A D ρ ℓ (Real.sqrt x)
  have hY0 : Y 0 = 0 := by simp [Y, dividendJumpPullback]
  let W := taperedDensity Y l L (hl.trans hlL).le
  have hδ (t : ℝ) (ht : 0 < t) : |u t| ≤ M * Real.exp (-t) := by
    simpa only [abs_of_nonneg (hdecay t ht).1] using (hdecay t ht).2
  have hLf : L ∈ Ioo (0 : ℝ) 1 := ⟨hl.trans hlL, hL⟩
  obtain ⟨hYc, B, hB, hYholder⟩ := dividendJump_holder A D ρ ℓ hR hu hM hδ hLf
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hYc
  obtain ⟨B₀, _, hWHolder⟩ := taperedDensity_holder hlL hLf.1.le
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hB hK₀ hYholder
  have hWc : Continuous W := continuous_taperedDensity hLf.1.le hYc
  have hWi : Integrable W := integrable_taperedDensity hlL hLf.1.le hYc hY0
  have hW0 (x : ℝ) (hx : x ≤ 0) : W x = 0 := taperedDensity_eq_zero_of_nonpos hY0 hLf.1.le hx
  have hWL (x : ℝ) (hx : L ≤ x) : W x = 0 := taperedDensity_eq_zero_of_ge hlL hLf.1.le hx
  have hWK (x : ℝ) : ‖W x‖ ≤ K₀ := by
    change ‖(densityTaper l L x : ℂ) * Y (projIcc 0 L hLf.1.le x)‖ ≤ K₀
    rw [norm_mul, norm_real, Real.norm_of_nonneg (densityTaper_mem_Icc l L x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (densityTaper_mem_Icc l L x).2).trans
      (hK₀ _ (projIcc 0 L hLf.1.le x).property)
  let ε := (L - l) / 2
  obtain ⟨C, hC, hcut⟩ := dividendGap_finiteCut A D ρ ℓ hR humeas hu hM hK hRbound hdecay
    hEq hLf hreg hderiv (ε := ε) (by dsimp [ε]; linarith) 0
  have hcut' (t : ℝ) (ht : 2 ≤ t) :
      ‖scaledGap u t - ∫ x in (0 : ℝ)..L, Complex.exp (-(t : ℂ) * x) * Y x‖ ≤
        C * Real.exp (-(L - ε) * t) := by
    simpa [finiteCutIntegral, mul_comm (-(t : ℂ)), ← neg_mul] using hcut t ht
  obtain ⟨N, hN, hMN, hWN, C₀, hC₀, herr⟩ := exists_taperedGap_error hM hδ hl.le hlL hLf.1.le hYc hY0
    (by dsimp [ε]; linarith : l ≤ L - ε) hC hcut'
  have hS : Measurable (scaledGap u) := by unfold scaledGap; fun_prop
  have hN' (t : ℝ) (ht : 0 < t) := (norm_scaledGap_le hδ ht).trans hMN
  have hErr := analyticOnNhd_laplacePowerError_density hS hWc hLf.1.le hWL hN hC₀ hN' hWN herr 1
  have hPow := analyticOnNhd_continuedPowerTransform hWc hW0 hLf.1.le hWL 1 hErr
  obtain ⟨hUc, hLc⟩ := continuousOn_continuedPowerBanks hWc hWi hW0 hLf.1.le hWL
    (by norm_num : (0 : ℝ) < 1 / 2) hWK hWHolder 1 hErr
  obtain ⟨hUeq, hLeq⟩ := continuedGapSquareBanks_eq_before_one humeas hM hδ hWc hWi hW0
    hLf.1.le hWL hl.le hWK hWHolder hN hMN hC₀ hWN herr
  let F (s : ℂ) := dividendJumpRegularPart u R A D ρ ℓ (Complex.sqrt s)
  let m (s : ℂ) := Complex.sqrt s / (2 * (Real.pi : ℂ))
  let upper (s : ℂ) := F s - m s * continuedPowerReflectedLowerBank (scaledGap u) W 1 s
  let lower (s : ℂ) := F s - m s * continuedPowerUpperBank (scaledGap u) W 1 (-s)
  have hJ (s : ℂ) (hs : s ∈ dividendJumpRegion l) :
      AnalyticAt ℂ (dividendJumpRegularPart u R A D ρ ℓ) (Complex.sqrt s) :=
    analyticAt_dividendJumpRegularPart A D ρ ℓ hR hu hM hδ hs.2.2 (by
      rw [complexSqrt_sq]
      linarith [hs.2.1, hlL.trans hL])
  have hFa (s : ℂ) (hs : s ∈ dividendJumpRegion l) (hslit : s ∈ slitPlane) : AnalyticAt ℂ F s :=
    (hJ s hs).comp (analyticAt_complexSqrt hslit)
  have hma (s : ℂ) (hslit : s ∈ slitPlane) : AnalyticAt ℂ m s :=
    (analyticAt_complexSqrt hslit).div_const
  have hFc : ContinuousOn F (dividendJumpRegion l) := fun s hs ↦
    ((hJ s hs).continuousAt.comp (Complex.continuousAt_sqrt (Or.inl hs.1))).continuousWithinAt
  have hmc : ContinuousOn m (dividendJumpRegion l) := fun s hs ↦
    ((Complex.continuousAt_sqrt (Or.inl hs.1)).div_const _).continuousWithinAt
  have hbranch (s : ℂ) (hs : s ∈ dividendJumpRegion l) (hi : s.im ≠ 0) :
      AnalyticAt ℂ (fun z ↦ continuedPowerTransform (scaledGap u) W 1 (-z)) s := by
    have hz : -l < (-s + (1 : ℂ)).re := by simp; linarith [hs.2.1]
    exact (hPow (-s) ⟨by simpa using hz, by right; simpa using hi⟩).comp
      (analyticAt_id.neg : AnalyticAt ℂ (fun z : ℂ ↦ -z) s)
  have hplus : AnalyticOnNhd ℂ upper (dividendJumpRegion l ∩ {s | 0 < s.im}) := by
    intro s hs
    have hi : 0 < s.im := hs.2
    have h := hbranch s hs.1 hi.ne'
    have he : (fun z ↦ continuedPowerTransform (scaledGap u) W 1 (-z)) =ᶠ[𝓝 s]
        continuedPowerReflectedLowerBank (scaledGap u) W 1 := by
      have hOpen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
      filter_upwards [hOpen.mem_nhds hi] with z hz
      exact (continuedPowerReflectedLowerBank_eq _ hz).symm
    exact (hFa s hs.1 (Or.inr hi.ne')).sub ((hma s (Or.inr hi.ne')).mul (h.congr he))
  have hminus : AnalyticOnNhd ℂ lower (dividendJumpRegion l ∩ {s | s.im < 0}) := by
    intro s hs
    have hi : s.im < 0 := hs.2
    have h := hbranch s hs.1 hi.ne
    have he : (fun z ↦ continuedPowerTransform (scaledGap u) W 1 (-z)) =ᶠ[𝓝 s]
        (fun z ↦ continuedPowerUpperBank (scaledGap u) W 1 (-z)) := by
      have hOpen : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
      filter_upwards [hOpen.mem_nhds hi] with z hz
      exact (continuedPowerUpperBank_eq _ (show 0 < (-z).im by rw [neg_im]; exact neg_pos.mpr hz)).symm
    exact (hFa s hs.1 (Or.inr hi.ne)).sub ((hma s (Or.inr hi.ne)).mul (h.congr he))
  have hplusC : ContinuousOn upper (dividendJumpRegion l ∩ {s | 0 ≤ s.im}) :=
    (hFc.mono inter_subset_left).sub
      ((hmc.mono inter_subset_left).mul (hLc.mono (fun s hs ↦ by
        refine ⟨hs.2, ?_⟩
        simp only [Nat.cast_one, add_re, neg_re, one_re]
        linarith [hs.1.2.1])))
  have hminusC : ContinuousOn lower (dividendJumpRegion l ∩ {s | s.im ≤ 0}) :=
    (hFc.mono inter_subset_left).sub
      ((hmc.mono inter_subset_left).mul
        (hUc.comp continuous_neg.continuousOn (fun s hs ↦ by
          refine ⟨by simpa [neg_im] using hs.2, ?_⟩
          simp only [Nat.cast_one, add_re, neg_re, one_re]
          linarith [hs.1.2.1])))
  have hbefore (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : upper x = Y x ∧ lower x = upper x := by
    have hsq : (↑(Real.sqrt x) : ℂ) ^ 2 = (x : ℂ) := by exact_mod_cast Real.sq_sqrt hx.1.le
    have hroot := complexSqrt_ofReal_nonneg hx.1.le
    have hn (a : ℝ) : (a : ℂ) + I * (↑(Real.sqrt x) : ℂ) ≠ 0 := by
      intro h
      have hi := congrArg Complex.im h
      simp only [add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, zero_add, zero_im] at hi
      exact (Real.sqrt_pos.2 hx.1).ne' hi
    have hp (a : ℝ) : (a : ℂ) + -I * (↑(Real.sqrt x) : ℂ) ≠ 0 := by
      intro h
      have hi := congrArg Complex.im h
      simp only [add_im, ofReal_im, neg_mul, neg_im, mul_im, I_re, zero_mul, I_im, one_mul,
        ofReal_re, zero_add, zero_im, neg_eq_zero] at hi
      exact (Real.sqrt_pos.2 hx.1).ne' hi
    have hYeq := dividendJumpPullback_eq_regularPart (R := R) A D ρ ℓ (Real.sqrt x) hAD humeas hM hδ
      (by simpa [hsq] using hx.2) (hn ρ) (by simpa [ofReal_sub] using hn (ρ - ℓ))
      (hp ρ) (by simpa [ofReal_sub] using hp (ρ - ℓ))
    rw [hsq] at hYeq
    constructor
    · simpa only [upper, F, m, hroot, hLeq x hx.2] using hYeq.symm
    · simp only [upper, lower, hLeq x hx.2, hUeq x hx.2]
  have hu0 : upper 0 = 0 := by simp [upper, F, m, dividendJumpRegularPart]
  have hl0 : lower 0 = 0 := by simp [lower, F, m, dividendJumpRegularPart]
  have hsameOne : lower 1 = upper 1 := by
    have hj := continuedPowerBanks_sub_eq_jump (scaledGap u) W 1 1
    simp only [ofReal_one, Nat.cast_one, sub_self, rayConvolutionPower,
      rayConvolution_apply_of_nonpos W W le_rfl, mul_zero] at hj
    simp only [upper, lower, sub_eq_zero.mp hj]
  have hinit (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) : upper x = Y x := by
    rcases hx.1.eq_or_lt with he | hp
    · subst x
      simpa only [ofReal_zero] using hu0.trans hY0.symm
    · exact (hbefore x ⟨hp, hx.2⟩).1
  have hagree (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : lower x = upper x := by
    rcases hx.1.eq_or_lt with he | hp
    · subst x
      simpa only [ofReal_zero] using hl0.trans hu0.symm
    · rcases hx.2.eq_or_lt with he | ht
      · subst x
        simpa only [ofReal_one] using hsameOne
      · exact (hbefore x ⟨hp, ht⟩).2
  refine ⟨upper, lower, hplus, hminus, hplusC, hminusC, hu0, hl0, hinit, hagree, ?_⟩
  intro x hx
  have hroot := complexSqrt_ofReal_nonneg (show 0 ≤ x + 1 by linarith [hx.1])
  have hj := continuedPowerBanks_sub_eq_jump (scaledGap u) W 1 (x + 1)
  simp only [Nat.cast_one, add_sub_cancel_right, rayConvolutionPower] at hj
  have hWray : rayConvolution W W x = rayConvolution (fun y : ℝ ↦ upper y) (fun y : ℝ ↦ upper y) x := by
    simp only [rayConvolution, indicator_of_mem (mem_Ioi.mpr hx.1), posConvolution]
    apply intervalIntegral.integral_congr_Ioo_of_le hx.1.le
    intro y hy
    have hw (t : ℝ) (ht : t ∈ Ioo 0 x) : W t = upper t := by
      rw [(hbefore t ⟨ht.1, ht.2.trans (hx.2.trans (hlL.trans hL))⟩).1]
      exact taperedDensity_eq_on_Icc hlL hLf.1.le ⟨ht.1.le, ht.2.le.trans hx.2.le⟩
    change W y * W (x - y) = upper y * upper (x - y : ℝ)
    rw [hw y hy, hw (x - y) ⟨sub_pos.mpr hy.2, sub_lt_self _ hy.1⟩]
  rw [show lower (↑(x + 1) : ℂ) - upper (↑(x + 1) : ℂ) =
      m (↑(x + 1) : ℂ) * (continuedPowerReflectedLowerBank (scaledGap u) W 1 (↑(x + 1) : ℂ) -
        continuedPowerUpperBank (scaledGap u) W 1 (-(↑(x + 1) : ℂ))) by dsimp [upper, lower]; ring,
    hj, hWray]
  dsimp [m]
  rw [hroot]
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]

private theorem mem_dividendJumpRegion_of_norm_lt {l : ℝ} (hl : l < 1) {z : ℂ}
    (hre : 0 ≤ z.re) (hz : ‖z‖ < 1 + l) : z ∈ dividendJumpRegion l := by
  refine ⟨hre, (re_le_norm z).trans_lt hz, ?_⟩
  have hs : Real.sqrt ((‖z‖ - z.re) / 2) < 1 := by
    apply (Real.sqrt_lt (by linarith [re_le_norm z]) (by norm_num)).2
    norm_num
    linarith
  rw [Complex.sqrt_eq_real_add_ite]
  by_cases hi : 0 ≤ z.im
  · simpa only [hi, ite_true, one_mul, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im,
      mul_zero, mul_one, zero_add, add_zero, abs_of_nonneg (Real.sqrt_nonneg _)] using hs
  · simpa only [hi, ite_false, neg_one_mul, ← ofReal_neg, add_im, ofReal_im, mul_im, ofReal_re,
      I_re, I_im, mul_zero, mul_one, zero_add, add_zero, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] using hs

set_option maxHeartbeats 550000 in
/-- The two real traces of the actual first jump, with their holomorphic continuations
on the finite quadrants used for the differential obstruction. -/
theorem exists_dividend_firstJump_traces {u : ℝ → ℝ} {R : ℂ → ℂ} (A D : ℂ) (ρ ℓ : ℝ)
    (hAD : A - D = 1) (hR : AnalyticOnNhd ℂ R {z | -1 < z.re})
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M K δ : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hRbound : ∀ z : ℂ, 0 ≤ z.re → ‖R z‖ ≤ K)
    (hdecay : ∀ t > 0, 0 ≤ u t ∧ u t ≤ M * Real.exp (-t))
    (hEq : ∀ z : ℝ, 1 < z →
      gapSquareRootBranch u R A D ρ ℓ z = gapTransform u 1 ((z : ℂ) ^ 2))
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hreg : ∀ x > 0, ContDiffAt ℝ ∞ (scaledGap u) x)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ x ≥ 1,
      ‖iteratedDeriv n (scaledGap u) x‖ ≤ N * Real.exp x) :
    ∃ U V : ℝ → ℂ, Continuous U ∧ Continuous V ∧
      HasTruncatedQuadrantContinuation (1 + δ) U ∧
      HasTruncatedQuadrantContinuation (1 + δ) (fun x ↦ conj (V x)) ∧
      (∀ x ≤ 0, U x = 0) ∧ (∀ x ≤ 0, V x = 0) ∧ EqOn U V (Iic 1) ∧
      EqOn (fun x ↦ dividendJumpPullback u R A D ρ ℓ (Real.sqrt x)) U (Ico 0 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) δ, V (x + 1) - U (x + 1) =
        I * (Real.sqrt (x + 1) : ℂ) * rayConvolution U U x := by
  let l := (δ + 1) / 2
  let L := (l + 1) / 2
  have hδl : δ < l := by dsimp [l]; linarith
  have hl₀ : 0 < l := hδ₀.trans hδl
  have hl₁ : l < 1 := by dsimp [l]; linarith
  have hlL : l < L := by dsimp [L]; linarith
  have hL₁ : L < 1 := by dsimp [L]; linarith
  obtain ⟨upper, lower, hua, hla, huc, hlc, hu0, hl0, hinit, hmatch, hjump⟩ :=
    exists_dividend_firstJump_banks A D ρ ℓ hAD hR humeas hu hM hK hRbound hdecay
      hEq hl₀ hlL hL₁ hreg hderiv
  let clip (x : ℝ) := max 0 (min x (1 + δ))
  let U (x : ℝ) := upper (clip x : ℂ)
  let V (x : ℝ) := lower (clip x : ℂ)
  have hcap : 0 ≤ 1 + δ := by linarith
  have hclipC : Continuous clip := by dsimp [clip]; fun_prop
  have hclip (x : ℝ) : clip x ∈ Icc 0 (1 + δ) :=
    ⟨le_max_left _ _, max_le hcap (min_le_right _ _)⟩
  have hclip_eq (x : ℝ) (hx : x ∈ Icc 0 (1 + δ)) : clip x = x := by
    simp [clip, min_eq_left hx.2, max_eq_right hx.1]
  have hclip_zero (x : ℝ) (hx : x ≤ 0) : clip x = 0 :=
    max_eq_left ((min_le_left _ _).trans hx)
  have hxregion {x : ℝ} (hx : x ∈ Icc 0 (1 + δ)) : (x : ℂ) ∈ dividendJumpRegion l := by
    apply mem_dividendJumpRegion_of_norm_lt hl₁ (by simpa using hx.1)
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    linarith [hx.2, hδl]
  have hUC : Continuous U := continuousOn_univ.mp <|
    huc.comp (continuous_ofReal.comp hclipC).continuousOn (fun x _ ↦ ⟨hxregion (hclip x), by simp⟩)
  have hVC : Continuous V := continuousOn_univ.mp <|
    hlc.comp (continuous_ofReal.comp hclipC).continuousOn (fun x _ ↦ ⟨hxregion (hclip x), by simp⟩)
  have hU0 (x : ℝ) (hx : x ≤ 0) : U x = 0 := by simpa [U, hclip_zero x hx] using hu0
  have hV0 (x : ℝ) (hx : x ≤ 0) : V x = 0 := by simpa [V, hclip_zero x hx] using hl0
  have hUQ : HasTruncatedQuadrantContinuation (1 + δ) U := by
    refine ⟨upper, hua.mono ?_, huc.mono ?_, ?_⟩
    · intro z hz
      exact ⟨mem_dividendJumpRegion_of_norm_lt hl₁ hz.1.le (by linarith [hz.2.2]), hz.2.1⟩
    · intro z hz
      exact ⟨mem_dividendJumpRegion_of_norm_lt hl₁ hz.1 (by linarith [hz.2.2]), hz.2.1⟩
    · intro x hx
      simp [U, hclip_eq x ⟨hx.1, hx.2.le⟩]
  have hVQ : HasTruncatedQuadrantContinuation (1 + δ) (fun x ↦ conj (V x)) := by
    let reflected (z : ℂ) := conj (lower (conj z))
    refine ⟨reflected, ?_, ?_, ?_⟩
    · have hd : DifferentiableOn ℂ reflected (truncatedUpperRightQuadrant (1 + δ)) := by
        intro z hz
        have hs : conj z ∈ dividendJumpRegion l ∩ {s | s.im < 0} :=
          ⟨mem_dividendJumpRegion_of_norm_lt hl₁ (by simpa using hz.1.le)
            (by simpa using (show ‖z‖ < 1 + l by linarith [hz.2.2])), by simpa using hz.2.1⟩
        exact (differentiableAt_conj_conj_iff.mpr (hla _ hs).differentiableAt).differentiableWithinAt
      exact hd.analyticOnNhd (isOpen_truncatedUpperRightQuadrant _)
    · apply continuous_conj.comp_continuousOn (hlc.comp continuous_conj.continuousOn ?_)
      intro z hz
      exact ⟨mem_dividendJumpRegion_of_norm_lt hl₁ (by simpa using hz.1)
        (by simpa using (show ‖z‖ < 1 + l by linarith [hz.2.2])), by simpa using hz.2.1⟩
    · intro x hx
      simp [reflected, V, hclip_eq x ⟨hx.1, hx.2.le⟩]
  refine ⟨U, V, hUC, hVC, hUQ, hVQ, hU0, hV0, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hn : x ≤ 0
    · rw [hU0 x hn, hV0 x hn]
    · have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨(lt_of_not_ge hn).le, hx⟩
      simpa [U, V, hclip_eq x ⟨hx'.1, by linarith [hx'.2]⟩] using (hmatch x hx').symm
  · intro x hx
    simpa [U, hclip_eq x ⟨hx.1, by linarith [hx.2]⟩] using (hinit x hx).symm
  · intro x hx
    have hp : x + 1 ∈ Icc 0 (1 + δ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hconv : rayConvolution (fun y : ℝ ↦ upper y) (fun y : ℝ ↦ upper y) x =
        rayConvolution U U x := by
      simp only [rayConvolution, indicator_of_mem (mem_Ioi.mpr hx.1), posConvolution]
      apply intervalIntegral.integral_congr_Ioo_of_le hx.1.le
      intro y hy
      have h1 : y ∈ Icc 0 (1 + δ) := ⟨hy.1.le, by linarith [hy.2, hx.2]⟩
      have h2 : x - y ∈ Icc 0 (1 + δ) := ⟨by linarith [hy.2], by linarith [hy.1, hx.2]⟩
      simp [U, hclip_eq y h1, hclip_eq (x - y) h2]
    simpa only [U, V, hclip_eq _ hp, ← hconv] using hjump x ⟨hx.1, hx.2.trans hδl⟩

end AmericanPut.Dividends
