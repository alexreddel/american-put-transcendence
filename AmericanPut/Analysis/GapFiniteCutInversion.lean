import AmericanPut.Analysis.ContinuationBanks
import AmericanPut.Analysis.FiniteCutInversion

/-!
# Finite-cut inversion for the continued gap transform

The two reflected bank representatives of the gap transform supply the
right-line and trace hypotheses for general smoothed inversion.
-/

namespace AmericanPut

open Complex Filter MeasureTheory Set
open scoped Topology ContDiff

private theorem gapTransform_one_eq_oneSidedLaplace (u : ℝ → ℝ) (z : ℂ) :
    gapTransform u 1 z = oneSidedLaplace (scaledGap u) z := by
  unfold gapTransform oneSidedLaplace scaledGap laplaceWeight
  apply integral_congr_ae
  filter_upwards with t
  rw [pow_one, show -(z - 1) * (t : ℂ) = -z * t + t by ring, Complex.exp_add]
  ring

private theorem integrable_dampedPositive_scaledGap {u : ℝ → ℝ} (hu : Measurable u)
    {c M : ℝ} (hc : 0 < c) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    Integrable (dampedPositive (scaledGap u) c) := by
  rw [dampedPositive, integrable_indicator_iff measurableSet_Ioi]
  apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).mul_const M).mono'
  · exact ((by fun_prop : Measurable (fun t : ℝ ↦ Complex.exp (-(c : ℂ) * t))).mul
      (by unfold scaledGap; fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [norm_mul, norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (norm_scaledGap_le hdecay ht) (Real.exp_nonneg _)

private theorem eq_at_zero_of_eqOn_Ioi {g f : ℝ → ℂ}
    (hg : ContinuousWithinAt g (Ici 0) 0) (hf : ContinuousAt f 0) (h : EqOn g f (Ioi 0)) :
    g 0 = f 0 := by
  have hg' : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) := (hg.mono Ioi_subset_Ici_self).tendsto
  have he : g =ᶠ[𝓝[>] (0 : ℝ)] f := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact h hy
  exact tendsto_nhds_unique (hg'.congr' he) hf.continuousWithinAt.tendsto

set_option maxHeartbeats 900000 in
/-- A holomorphic gap continuation and its reflected banks give an
exponential approximation on any fixed cut inside the depth of continuation. -/
theorem gapFiniteCut_inversion_of_continuation {u : ℝ → ℝ} {F upper reflectedLower : ℂ → ℂ}
    (humeas : Measurable u) {M H L : ℝ} (hL : 0 ≤ L) (hLH : L < H)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hreg : ∀ x > 0, ContDiffAt ℝ ∞ (scaledGap u) x)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ x ≥ 1,
      ‖iteratedDeriv n (scaledGap u) x‖ ≤ N * Real.exp x)
    (hF : AnalyticOnNhd ℂ F (slitHalfPlane H))
    (hFeq : EqOn F (gapTransform u 1) {s : ℂ | 1 < s.re})
    {A : ℝ} (hA : 0 ≤ A) (B : ℕ)
    (hGrowth : ∀ s : ℂ, -L ≤ s.re → 1 ≤ |s.im| → ‖F s‖ ≤ A * (1 + ‖s‖) ^ B)
    (hu : ContinuousOn upper (Icc (-L) 2 ×ℂ Ici 0))
    (hl : ContinuousOn reflectedLower (Icc (-2) L ×ℂ Ici 0))
    (huEq : EqOn upper F (Icc (-L) 2 ×ℂ Ioi 0))
    (hlEq : EqOn reflectedLower (fun s ↦ F (-s)) (Icc (-2) L ×ℂ Ioi 0))
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ 2, ‖iteratedDeriv m (scaledGap u) t -
      finiteCutIntegral (fun x : ℝ ↦ (reflectedLower (x : ℂ) - upper (-(x : ℂ))) /
        (2 * (Real.pi : ℂ) * I)) m L t‖ ≤ C * Real.exp (-(L - ε) * t) := by
  let lower : ℂ → ℂ := fun z ↦ reflectedLower (-z)
  have hc : (0 : ℝ) ≤ 2 := by norm_num
  have hLc : -L ≤ 2 := (neg_nonpos.mpr hL).trans hc
  have hneg (z : ℂ) (hz : z.re ∈ Icc (-L) 2) : (-z).re ∈ Icc (-2) L := by
    simpa only [neg_re, neg_neg] using (show -z.re ∈ Icc (-2 : ℝ) (-(-L)) from
      ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩)
  have hlc : ContinuousOn lower (Icc (-L) 2 ×ℂ Iic 0) :=
    hl.comp continuous_neg.continuousOn (fun z hz ↦
      mem_reProdIm.mpr ⟨hneg z (mem_reProdIm.mp hz).1, by simpa using (mem_reProdIm.mp hz).2⟩)
  have hlEq' : EqOn lower F (Icc (-L) 2 ×ℂ Iio 0) := by
    intro z hz
    have hr : -z ∈ (Icc (-2) L ×ℂ Ioi 0) := mem_reProdIm.mpr
      ⟨hneg z (mem_reProdIm.mp hz).1, by simpa using (mem_reProdIm.mp hz).2⟩
    simpa only [lower, neg_neg] using hlEq hr
  have hdiff {G : ℂ → ℂ} {S : Set ℝ} (hS : IsOpen S) (hS' : ∀ x ∈ S, x ≠ 0)
      (he : EqOn G F (Icc (-L) 2 ×ℂ S)) (z : ℂ) (hz : z ∈ (Ioo (-L) 2 ×ℂ S)) :
      DifferentiableAt ℂ G z := by
    have hz' := mem_reProdIm.mp hz
    have hzF : z ∈ slitHalfPlane H := ⟨(neg_lt_neg hLH).trans hz'.1.1, Or.inr (hS' _ hz'.2)⟩
    apply (hF z hzF).differentiableAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioo.reProdIm hS).mem_nhds hz] with t ht
    exact he (mem_reProdIm.mpr ⟨Ioo_subset_Icc_self (mem_reProdIm.mp ht).1, (mem_reProdIm.mp ht).2⟩)
  have hUdiff := hdiff (S := Ioi (0 : ℝ)) isOpen_Ioi (fun x h ↦ (show 0 < x from h).ne') huEq
  have hLdiff := hdiff (S := Iio (0 : ℝ)) isOpen_Iio (fun x h ↦ (show x < 0 from h).ne) hlEq'
  have hgrowth (z : ℂ) (hz : z.re ∈ Icc (-L) 2) (hi : 1 ≤ |z.im|) :
      ‖F z‖ ≤ (A * (3 + L) ^ B) * (1 + |z.im|) ^ B := by
    have hN : ‖z‖ ≤ |z.re| + |z.im| := by
      calc
        _ = ‖(z.re : ℂ) + (z.im : ℂ) * I‖ := by rw [re_add_im]
        _ ≤ _ := by simpa [norm_mul, Real.norm_eq_abs] using
          norm_add_le (z.re : ℂ) ((z.im : ℂ) * I)
    have hre : |z.re| ≤ L + 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    calc
      ‖F z‖ ≤ A * (1 + ‖z‖) ^ B := hGrowth z hz.1 hi
      _ ≤ A * ((3 + L) * (1 + |z.im|)) ^ B := by
        gcongr
        nlinarith [abs_nonneg z.im, mul_nonneg hL (abs_nonneg z.im)]
      _ = _ := by rw [mul_pow, mul_assoc]
  obtain ⟨U, hU, hU'⟩ := exists_closedBank_growth_of_high_im (T := 1) isClosed_Ici hu
    (fun z hz hi ↦ by
      have hm := mem_reProdIm.mp hz
      have hz' : z ∈ (Icc (-L) 2 ×ℂ Ioi 0) := by
        have him : 0 < z.im := by rw [abs_of_nonneg hm.2] at hi; linarith
        exact mem_reProdIm.mpr ⟨hm.1, him⟩
      rw [huEq hz']
      exact hgrowth z hm.1 hi)
  obtain ⟨V, hV, hV'⟩ := exists_closedBank_growth_of_high_im (T := 1) isClosed_Iic hlc
    (fun z hz hi ↦ by
      have hm := mem_reProdIm.mp hz
      have hz' : z ∈ (Icc (-L) 2 ×ℂ Iio 0) := by
        have him : z.im < 0 := by rw [abs_of_nonpos hm.2] at hi; linarith
        exact mem_reProdIm.mpr ⟨hm.1, him⟩
      rw [hlEq' hz']
      exact hgrowth z hm.1 hi)
  have hxre (x y : ℝ) : ((x : ℂ) + y * I).re = x := by simp [mul_re]
  have hxim (x y : ℝ) : ((x : ℂ) + y * I).im = y := by simp [mul_im]
  have htrace (x : ℝ) (hx : x ∈ Icc (-L) 2) (hx₀ : 0 < x) :
      upper (x : ℂ) = F (x : ℂ) ∧ lower (x : ℂ) = F (x : ℂ) := by
    have hs : (x : ℂ) ∈ slitHalfPlane H :=
      ⟨by simpa using (neg_lt_neg hLH).trans_le hx.1, Or.inl (by simpa using hx₀)⟩
    have hFc := (hF _ hs).continuousAt
    constructor
    · let z (y : ℝ) : ℂ := (x : ℂ) + y * I
      have hz0 : z 0 = (x : ℂ) := by simp [z]
      have hzc : Continuous z := by dsimp [z]; fun_prop
      have hzu : MapsTo z (Ici 0) (Icc (-L) 2 ×ℂ Ici 0) := fun y hy ↦ by
        rwa [mem_reProdIm, hxre, hxim, and_iff_right hx]
      have h := eq_at_zero_of_eqOn_Ioi ((hu.comp hzc.continuousOn hzu) 0 self_mem_Ici)
        ((show ContinuousAt F (z 0) by simpa only [hz0] using hFc).comp hzc.continuousAt)
        (fun y hy ↦ huEq (by rwa [mem_reProdIm, hxre, hxim, and_iff_right hx]))
      simpa only [Function.comp_apply, hz0] using h
    · let z (y : ℝ) : ℂ := (x : ℂ) + (↑(-y) : ℂ) * I
      have hz0 : z 0 = (x : ℂ) := by simp [z]
      have hzc : Continuous z := by dsimp [z]; fun_prop
      have hzl : MapsTo z (Ici 0) (Icc (-L) 2 ×ℂ Iic 0) := fun y hy ↦ by
        rw [mem_reProdIm, hxre, hxim]
        exact ⟨hx, mem_Iic.mpr (neg_nonpos.mpr hy)⟩
      have h := eq_at_zero_of_eqOn_Ioi ((hlc.comp hzc.continuousOn hzl) 0 self_mem_Ici)
        ((show ContinuousAt F (z 0) by simpa only [hz0] using hFc).comp hzc.continuousAt)
        (fun y hy ↦ hlEq' (by rw [mem_reProdIm, hxre, hxim]; exact ⟨hx, mem_Iio.mpr (neg_lt_zero.mpr hy)⟩))
      simpa only [Function.comp_apply, hz0] using h
  have hX : EqOn (fun x : ℝ ↦ lower (x : ℂ)) (fun x : ℝ ↦ upper (x : ℂ)) (Icc 0 2) := by
    have hxmem (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) : (x : ℂ).re ∈ Icc (-L) 2 := by
      simpa only [ofReal_re] using (show x ∈ Icc (-L) 2 from
        ⟨(neg_nonpos.mpr hL).trans hx.1, hx.2⟩)
    have hdiffCont : ContinuousOn (fun x : ℝ ↦ lower (x : ℂ) - upper (x : ℂ)) (Icc 0 2) :=
      (hlc.comp continuous_ofReal.continuousOn (fun x hx ↦ mem_reProdIm.mpr ⟨hxmem x hx, by simp⟩)).sub
        (hu.comp continuous_ofReal.continuousOn (fun x hx ↦ mem_reProdIm.mpr ⟨hxmem x hx, by simp⟩))
    intro x hx
    by_cases hx₀ : 0 < x
    · exact (htrace x ⟨(neg_nonpos.mpr hL).trans hx.1, hx.2⟩ hx₀).2.trans
        (htrace x ⟨(neg_nonpos.mpr hL).trans hx.1, hx.2⟩ hx₀).1.symm
    · have hzero : x = 0 := le_antisymm (le_of_not_gt hx₀) hx.1
      subst x
      have hc₀ : ContinuousWithinAt (fun x : ℝ ↦ lower (x : ℂ) - upper (x : ℂ)) (Icc 0 2) 0 :=
        hdiffCont 0 ⟨le_rfl, hc⟩
      have hlim : Tendsto (fun x : ℝ ↦ lower (x : ℂ) - upper (x : ℂ)) (𝓝[>] 0)
          (𝓝 (lower 0 - upper 0)) := by
        simpa only [ofReal_zero] using hc₀.tendsto.mono_left (by
          apply le_inf nhdsWithin_le_nhds
          rw [le_principal_iff]
          filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)),
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2))] with y hy hy'
          exact ⟨le_of_lt hy, le_of_lt hy'⟩)
      have he : (fun x : ℝ ↦ lower (x : ℂ) - upper (x : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ 0 := by
        filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)),
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2))] with y hy hy'
        have hy₀ : 0 < y := hy
        obtain ⟨h₁, h₂⟩ := htrace y ⟨(neg_nonpos.mpr hL).trans hy₀.le, hy'.le⟩ hy₀
        rw [h₁, h₂, sub_self]
      simpa only [ofReal_zero] using sub_eq_zero.mp
        (tendsto_nhds_unique (hlim.congr' he) tendsto_const_nhds)
  have hline (y : ℝ) : F ((2 : ℂ) + y * I) = oneSidedLaplace (scaledGap u) (2 + y * I) := by
    rw [← gapTransform_one_eq_oneSidedLaplace]
    apply hFeq
    change 1 < ((2 : ℂ) + y * I).re
    rw [show ((2 : ℂ) + y * I).re = 2 by simpa only [ofReal_ofNat] using hxre 2 y]
    norm_num
  have hUline (y : ℝ) (hy : 0 ≤ y) : upper ((2 : ℂ) + y * I) =
      oneSidedLaplace (scaledGap u) (2 + y * I) := by
    rw [← hline]
    rcases eq_or_lt_of_le hy with hy | hy
    · subst y
      simpa using (htrace 2 ⟨hLc, le_rfl⟩ (by norm_num)).1
    · apply huEq
      exact mem_reProdIm.mpr ⟨by simpa [mul_re] using (show (2 : ℝ) ∈ Icc (-L) 2 from ⟨hLc, le_rfl⟩),
        by simpa [mul_im] using hy⟩
  have hLline (y : ℝ) (hy : y ≤ 0) : lower ((2 : ℂ) + y * I) =
      oneSidedLaplace (scaledGap u) (2 + y * I) := by
    rw [← hline]
    rcases lt_or_eq_of_le hy with hy | hy
    · apply hlEq'
      exact mem_reProdIm.mpr ⟨by simpa [mul_re] using (show (2 : ℝ) ∈ Icc (-L) 2 from ⟨hLc, le_rfl⟩),
        by simpa [mul_im] using hy⟩
    · subst y
      simpa using (htrace 2 ⟨hLc, le_rfl⟩ (by norm_num)).2
  refine finiteCut_inversion_of_banks hL hc (add_nonneg hU hV) B hu hlc hUdiff hLdiff
    (fun z hz ↦ (hU' z hz).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV) (by positivity)))
    (fun z hz ↦ (hV' z hz).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hU) (by positivity)))
    ?_ (fun _ hx ↦ hX hx) hUline hLline (by unfold scaledGap; fun_prop)
    (integrable_dampedPositive_scaledGap humeas (by norm_num) hdecay) hreg hderiv hε m
  intro x _
  have hk : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  simp only [lower, neg_neg]
  rw [mul_comm _ (_ / _), div_mul_cancel₀ _ hk]

set_option maxHeartbeats 650000 in
/-- Inverting the explicit Taylor continuation gives the finite-cut
approximation with its own jump density. -/
theorem continuedGapJump_finiteCut (p : Parameters) {u : ℝ → ℝ} {D : ℝ → ℂ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0))
    {M R B C l H L α BD MD : ℝ} {J : ℕ} (hJ : 1 ≤ J)
    (hM : 0 ≤ M) (hdecay : ∀ t > 0, 0 ≤ u t ∧ u t ≤ M * Real.exp (-t))
    (hD : Continuous D) (hDi : Integrable D) (hD0 : ∀ x ≤ 0, D x = 0)
    (hR : 0 ≤ R) (hDR : ∀ x ≥ R, D x = 0)
    (hα : 0 < α) (hMD : ∀ x, ‖D x‖ ≤ MD) (hBD : ∀ x y, ‖D x - D y‖ ≤ BD * |x - y| ^ α)
    (hB : 1 ≤ B) (hMB : M ≤ B) (hC : 0 ≤ C) (hDB : ∀ t > 0, ‖densityLaplace D t‖ ≤ B)
    (herr : ∀ t > 0, ‖scaledGap u t - densityLaplace D t‖ ≤ C * Real.exp (-l * t))
    (hHJ : H ≤ J) (hHl : H ≤ l + 1) (hL : 0 ≤ L) (hLH : L < H)
    (hEq : SatisfiesGapEquation p u)
    (hreg : ∀ x > 0, ContDiffAt ℝ ∞ (scaledGap u) x)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ x ≥ 1,
      ‖iteratedDeriv n (scaledGap u) x‖ ≤ N * Real.exp x)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ t ≥ 2, ‖iteratedDeriv m (scaledGap u) t -
      finiteCutIntegral (continuedGapJump p u D J) m L t‖ ≤ K * Real.exp (-(L - ε) * t) := by
  have hdec (t : ℝ) (ht : 0 < t) : |u t| ≤ M * Real.exp (-t) := by
    rw [abs_of_nonneg (hdecay t ht).1]
    exact (hdecay t ht).2
  have hF := analyticOnNhd_continuedGapStep p humeas hu J hM hdec hD hD0 hR hDR
    hB hMB hC hDB herr hHJ hHl
  have hF₀ := hF.mono (slitHalfPlane_mono (hL.trans hLH.le))
  have hG₀ : AnalyticOnNhd ℂ (gapTransform u 1) (slitHalfPlane 0) := by
    refine (analyticOnNhd_gapTransform humeas hM hdec 1).mono (fun s hs ↦ ?_)
    simpa using hs.1
  have hFeq : EqOn (continuedGapStep p u D J) (gapTransform u 1) {s : ℂ | 1 < s.re} :=
    (eqOn_slitHalfPlane_of_eq_real le_rfl hF₀ hG₀
      (fun s hs ↦ continuedGapStep_eq_real p humeas hM hdec hD hDi hD0 hR hDR hJ hEq hs)).mono
        (fun s hs ↦ by
          have hs' : 1 < s.re := hs
          exact ⟨by change -0 < s.re; linarith, Or.inl (by linarith)⟩)
  obtain ⟨K, hK, hgrowth⟩ := exists_pow_bound_continuedGapStep p J hM hB hMB hC hdecay
    hDi hD0 hDB herr (hLH.trans_le hHJ) (hLH.trans_le hHl)
  have hU : ContinuousOn (continuedGapBank p u D J true) (Icc (-L) 2 ×ℂ Ici 0) := by
    refine (continuousOn_continuedGapBank p humeas hu J hM hdec hD hDi hD0 hR hDR
      hα hMD hBD hB hMB hC hDB herr hHJ hHl true).mono (fun s hs ↦ ?_)
    obtain ⟨hs₁, hs₂⟩ := mem_reProdIm.mp hs
    exact ⟨hs₂, (neg_lt_neg hLH).trans_le hs₁.1⟩
  have hV : ContinuousOn (continuedGapBank p u D J false) (Icc (-2) L ×ℂ Ici 0) := by
    refine (continuousOn_continuedGapBank p humeas hu J hM hdec hD hDi hD0 hR hDR
      hα hMD hBD hB hMB hC hDB herr hHJ hHl false).mono (fun s hs ↦ ?_)
    obtain ⟨hs₁, hs₂⟩ := mem_reProdIm.mp hs
    exact ⟨hs₂, by change -H < (-s).re; rw [neg_re]; linarith [hs₁.2]⟩
  have hUeq : EqOn (continuedGapBank p u D J true) (continuedGapStep p u D J)
      (Icc (-L) 2 ×ℂ Ioi 0) := fun s hs ↦ continuedGapBank_eq J true (mem_reProdIm.mp hs).2
  have hVeq : EqOn (continuedGapBank p u D J false) (fun s ↦ continuedGapStep p u D J (-s))
      (Icc (-2) L ×ℂ Ioi 0) := fun s hs ↦ continuedGapBank_eq J false (mem_reProdIm.mp hs).2
  exact gapFiniteCut_inversion_of_continuation humeas hL hLH hdec hreg hderiv hF hFeq
    hK J hgrowth hU hV hUeq hVeq hε m

/-- The jump from the first Taylor remainder is the initial analytic
square-root jump, with lower bank first. -/
theorem continuedGapJump_one_eq_initialJumpPullback (p : Parameters) (u : ℝ → ℝ)
    (D : ℝ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    continuedGapJump p u D 1 x = initialJumpPullback p u (Real.sqrt x) := by
  simp only [continuedGapJump, continuedGapBank, gapBankArgument, Bool.false_eq_true,
    ↓reduceIte, Finset.Icc_eq_empty (by decide : ¬(2 : ℕ) ≤ 1), Finset.sum_empty, add_zero,
    bankSqrt_neg_real true hx, bankSqrt_neg_real false hx, one_mul, neg_mul,
    initialJumpPullback, initialGapInRoot, mul_comm I]

set_option maxHeartbeats 650000 in
/-- Depth-one finite-cut inversion of the original scaled gap. -/
theorem initialGap_finiteCut (p : Parameters) {u : ℝ → ℝ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M L : ℝ}
    (hM : 0 ≤ M) (hdecay : ∀ t > 0, 0 ≤ u t ∧ u t ≤ M * Real.exp (-t))
    (hEq : SatisfiesGapEquation p u) (hL : L ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ x > 0, ContDiffAt ℝ ∞ (scaledGap u) x)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ x ≥ 1,
      ‖iteratedDeriv n (scaledGap u) x‖ ≤ N * Real.exp x)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ 2, ‖iteratedDeriv m (scaledGap u) t -
      finiteCutIntegral (fun x ↦ initialJumpPullback p u (Real.sqrt x)) m L t‖ ≤
      C * Real.exp (-(L - ε) * t) := by
  have hB : (1 : ℝ) ≤ max 1 M := le_max_left _ _
  have hDzero (t : ℝ) : densityLaplace (0 : ℝ → ℂ) t = 0 := by
    simp [densityLaplace, oneSidedLaplace]
  have hDB (t : ℝ) (_ : 0 < t) : ‖densityLaplace (0 : ℝ → ℂ) t‖ ≤ max 1 M := by
    simpa only [hDzero, norm_zero] using zero_le_one.trans hB
  have hδ (x : ℝ) (hx : 0 < x) : |u x| ≤ M * Real.exp (-x) := by
    rw [abs_of_nonneg (hdecay x hx).1]
    exact (hdecay x hx).2
  have herr (t : ℝ) (ht : 0 < t) :
      ‖scaledGap u t - densityLaplace (0 : ℝ → ℂ) t‖ ≤ M * Real.exp (-(0 : ℝ) * t) := by
    simpa only [hDzero, sub_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] using
      norm_scaledGap_le hδ ht
  obtain ⟨C, hC, hcut⟩ := continuedGapJump_finiteCut p (D := 0) (R := 0) (H := 1)
    (J := 1) (α := 1) (MD := 0) (BD := 0) humeas hu le_rfl hM hdecay continuous_zero
    (by simp) (by simp) le_rfl (by simp) zero_lt_one (by simp) (by simp) hB (le_max_right _ _)
    hM hDB herr (by norm_num) (by norm_num) hL.1.le hL.2 hEq hreg hderiv hε m
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have heq : finiteCutIntegral (continuedGapJump p u 0 1) m L t =
      finiteCutIntegral (fun x ↦ initialJumpPullback p u (Real.sqrt x)) m L t := by
    unfold finiteCutIntegral
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hL.1.le] at hx
    simp only [continuedGapJump_one_eq_initialJumpPullback p u 0 hx.1]
  rw [← heq]
  exact hcut t ht

end AmericanPut
