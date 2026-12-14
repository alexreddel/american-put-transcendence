import AmericanPut.Analysis.FiniteCutError
import AmericanPut.Analysis.SmoothedContour
import AmericanPut.Analysis.VerticalEstimate
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Finite-cut inversion

Rapid smoothing decay makes the weighted bank integrals absolutely
convergent and removes the horizontal sides of the contour. The choice
of smoothing width then yields exponential error for every fixed jet.
-/

namespace AmericanPut

open Complex Filter MeasureTheory Set
open scoped Topology Interval ContDiff

private noncomputable def smoothedIntegrand (F : ℂ → ℂ) (q m : ℕ) (h t : ℝ)
    (s : ℂ) : ℂ :=
  exp (s * t) * (s ^ m * F s * smoothingMultiplier (momentKernel q) ((h : ℂ) * s))

private theorem norm_smoothedIntegrand_le {F : ℂ → ℂ} {h t A R : ℝ}
    {q m B : ℕ} (hh : 0 < h) (hh₁ : h ≤ 1) (hA : 0 ≤ A) (hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ s : ℂ, |s.re| ≤ R → ‖F s‖ ≤ A * (1 + |s.im|) ^ B →
      ‖smoothedIntegrand F q m h t s‖ ≤ C * (1 + s.im ^ 2)⁻¹ := by
  let n := B + m + 2
  obtain ⟨T, hT, hrapid⟩ := smoothingMultiplier_rapid_decay q n
  let P := Real.exp (R * |t|) * (1 + R) ^ m * A
  let C := P * (T * Real.exp R) / h ^ n
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun s hs hF ↦ ?_⟩
  let v := 1 + |s.im|
  let H := smoothingMultiplier (momentKernel q) ((h : ℂ) * s)
  have hv : 0 < v := by dsimp [v]; positivity
  have hnorm : ‖s‖ ≤ (1 + R) * v := by
    have hs' : ‖s‖ ≤ |s.re| + |s.im| := by
      calc
        _ = ‖(s.re : ℂ) + (s.im : ℂ) * I‖ := by rw [re_add_im]
        _ ≤ _ := by simpa [norm_mul, Real.norm_eq_abs] using
          norm_add_le (s.re : ℂ) ((s.im : ℂ) * I)
    refine hs'.trans ?_
    dsimp [v]
    nlinarith [mul_nonneg hR (abs_nonneg s.im)]
  have he : ‖exp (s * (t : ℂ))‖ ≤ Real.exp (R * |t|) := by
    rw [norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    apply Real.exp_le_exp.mpr
    calc
      s.re * t ≤ |s.re * t| := le_abs_self _
      _ ≤ R * |t| := by rw [abs_mul]; gcongr
  have hpart : |((h : ℂ) * s).re| ≤ R := by
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_pos hh]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh₁).trans hs
  have hscale : h * v ≤ 1 + ‖(h : ℂ) * s‖ := by
    simp only [v, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hh]
    have hp := mul_le_mul_of_nonneg_left (abs_im_le_norm s) hh.le
    linarith
  have hmul : (h * v) ^ n * ‖H‖ ≤ T * Real.exp R :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hh.le hv.le) hscale n)
      (norm_nonneg H)).trans ((hrapid _).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr hpart) hT))
  have hHv : ‖H‖ ≤ (T * Real.exp R) / (h ^ n * v ^ n) := by
    apply (le_div_iff₀ (by positivity)).2
    rwa [← mul_pow, mul_comm]
  have hV : 0 < v ^ 2 := by positivity
  have hn : n = B + m + 2 := rfl
  calc
    ‖smoothedIntegrand F q m h t s‖ ≤ P * (v ^ (B + m) * ‖H‖) := by
      unfold smoothedIntegrand
      rw [norm_mul, norm_mul, norm_mul, norm_pow]
      calc
        _ ≤ Real.exp (R * |t|) * (((1 + R) * v) ^ m * (A * v ^ B) * ‖H‖) := by
          gcongr
        _ = _ := by dsimp [P]; rw [mul_pow, pow_add]; ring
    _ ≤ P * (v ^ (B + m) * ((T * Real.exp R) / (h ^ n * v ^ n))) := by gcongr
    _ = C * (v ^ 2)⁻¹ := by
      dsimp only [C]
      rw [show v ^ n = v ^ (B + m) * v ^ 2 by rw [hn, pow_add] ]
      field_simp
    _ ≤ C * (1 + s.im ^ 2)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply inv_anti₀ (by positivity)
      dsimp only [v]
      nlinarith [sq_abs s.im, abs_nonneg s.im]

private theorem integrableOn_of_inverse_quadratic {G : ℝ → ℂ} {s : Set ℝ}
    (hs : MeasurableSet s) (hGc : ContinuousOn G s) {C : ℝ}
    (hG : ∀ y ∈ s, ‖G y‖ ≤ C * (1 + y ^ 2)⁻¹) : IntegrableOn G s := by
  apply (integrable_inv_one_add_sq.const_mul C).integrableOn.mono'
  · exact (hGc.aestronglyMeasurable hs)
  · filter_upwards [ae_restrict_mem hs] with y hy
    exact hG y hy

private theorem tendsto_zero_of_inverse_quadratic {G : ℂ → ℂ} {a b C : ℝ}
    (hG : ∀ z ∈ (Icc a b ×ℂ Ici (0 : ℝ)), ‖G z‖ ≤ C * (1 + z.im ^ 2)⁻¹) :
    Tendsto G (comap im atTop ⊓ 𝓟 (Icc a b ×ℂ univ)) (𝓝 0) := by
  have hi : Tendsto im (comap im atTop ⊓ 𝓟 (Icc a b ×ℂ univ)) atTop :=
    tendsto_comap.mono_left inf_le_left
  have hreal : Tendsto (fun y : ℝ ↦ C * (1 + y ^ 2)⁻¹) atTop (𝓝 0) := by
    have hp : Tendsto (fun y : ℝ ↦ 1 + y ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
    simpa only [mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp hp).const_mul C
  apply squeeze_zero_norm' _ (hreal.comp hi)
  have hre : ∀ᶠ z : ℂ in comap im atTop ⊓ 𝓟 (Icc a b ×ℂ univ), z.re ∈ Icc a b :=
    (eventually_principal.mpr (fun _ hz ↦ (mem_reProdIm.mp hz).1)).filter_mono inf_le_right
  filter_upwards [hre, hi.eventually_ge_atTop (0 : ℝ)] with z hz hz₀
  exact hG z (mem_reProdIm.mpr ⟨hz, hz₀⟩)

set_option maxHeartbeats 1600000 in
private theorem smoothed_decomposition_of_banks {f D : ℝ → ℂ} {upper lower : ℂ → ℂ}
    {L c A : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) (hA : 0 ≤ A) (B q m : ℕ)
    (hu : ContinuousOn upper (Icc (-L) c ×ℂ Ici 0))
    (hl : ContinuousOn lower (Icc (-L) c ×ℂ Iic 0))
    (hud : ∀ s ∈ (Ioo (-L) c ×ℂ Ioi 0), DifferentiableAt ℂ upper s)
    (hld : ∀ s ∈ (Ioo (-L) c ×ℂ Iio 0), DifferentiableAt ℂ lower s)
    (huGrowth : ∀ s ∈ (Icc (-L) c ×ℂ Ici 0), ‖upper s‖ ≤ A * (1 + |s.im|) ^ B)
    (hlGrowth : ∀ s ∈ (Icc (-L) c ×ℂ Iic 0), ‖lower s‖ ≤ A * (1 + |s.im|) ^ B)
    (hjump : ∀ x ∈ Icc (0 : ℝ) L,
      lower (-(x : ℂ)) - upper (-(x : ℂ)) = (2 * Real.pi * I) * D x)
    (hagree : ∀ x ∈ Icc (0 : ℝ) c, lower (x : ℂ) = upper (x : ℂ))
    (hUeq : ∀ y : ℝ, 0 ≤ y → upper ((c : ℂ) + y * I) = oneSidedLaplace f (c + y * I))
    (hLeq : ∀ y : ℝ, y ≤ 0 → lower ((c : ℂ) + y * I) = oneSidedLaplace f (c + y * I))
    (hf : Integrable (dampedPositive f c))
    (hreg : ∀ n x, 0 < x → DifferentiableAt ℝ (iteratedDeriv n f) x) :
    ∃ K ≥ (0 : ℝ), ∀ t ≥ 2, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ V : ℂ, (∫ v : ℝ, (momentKernel q v : ℂ) * iteratedDeriv m f (t + h * v)) =
        smoothedFiniteCutIntegral D q m L h t + V ∧
        ‖V‖ ≤ K * (Real.exp (-L * t) / h ^ (B + m + 1)) := by
  let F : ℂ → ℂ := fun s ↦ if 0 ≤ s.im then upper s else lower s
  let k : ℂ := 2 * (Real.pi : ℂ) * I
  have hk : k ≠ 0 := by
    dsimp [k]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hab : -L ≤ c := (neg_nonpos.mpr hL).trans hc
  have hba : -c ≤ L := (neg_nonpos.mpr hc).trans hL
  have hxre (x y : ℝ) : ((x : ℂ) + y * I).re = x := by simp [mul_re]
  have hxim (x y : ℝ) : ((x : ℂ) + y * I).im = y := by simp [mul_im]
  have hmemU {x y : ℝ} (hx : x ∈ Icc (-L) c) (hy : 0 ≤ y) :
      ((x : ℂ) + y * I) ∈ (Icc (-L) c ×ℂ Ici 0) := by
    rwa [mem_reProdIm, hxre, hxim, mem_Ici, and_iff_right hx]
  have hmemL {x y : ℝ} (hx : x ∈ Icc (-L) c) (hy : y ≤ 0) :
      ((x : ℂ) + y * I) ∈ (Icc (-L) c ×ℂ Iic 0) := by
    rwa [mem_reProdIm, hxre, hxim, mem_Iic, and_iff_right hx]
  have hFg (x : ℝ) (hx : x ∈ Icc (-L) c) (y : ℝ) :
      ‖F ((x : ℂ) + y * I)‖ ≤ A * (1 + |y|) ^ B := by
    by_cases hy : 0 ≤ y
    · simpa only [F, hxim, ite_eq_left hy] using huGrowth _ (hmemU hx hy)
    · simpa only [F, hxim, ite_eq_right hy] using hlGrowth _ (hmemL hx (le_of_not_ge hy))
  obtain ⟨C, hC, hvertical⟩ := norm_smoothed_vertical_le F q m B (-L) hA
    (hFg (-L) ⟨le_rfl, hab⟩)
  let K := C * ‖I / k‖
  refine ⟨K, by positivity, fun t ht h hh hh₁ ↦ ?_⟩
  let W (z : ℂ) := z ^ m * exp (z * t) * smoothingMultiplier (momentKernel q) ((h : ℂ) * z)
  let U := smoothedIntegrand upper q m h t
  let V := fun z ↦ smoothedIntegrand lower q m h t (-z)
  let G (x y : ℝ) := smoothedIntegrand F q m h t ((x : ℂ) + y * I)
  have hW (F₀ : ℂ → ℂ) (z : ℂ) : smoothedIntegrand F₀ q m h t z = W z * F₀ z := by
    unfold W smoothedIntegrand
    ring
  have hWP (F₀ : ℂ → ℂ) : smoothedIntegrand F₀ q m h t = W * F₀ := funext (hW F₀)
  have hWa : AnalyticOnNhd ℂ W univ := by
    have hlin : AnalyticOnNhd ℂ (fun z : ℂ ↦ (h : ℂ) * z) univ :=
      analyticOnNhd_const.mul analyticOnNhd_id
    have hmul := (analyticOnNhd_smoothingMultiplier q).comp hlin (mapsTo_univ _ _)
    exact ((analyticOnNhd_id.pow m).mul (analyticOnNhd_id.mul analyticOnNhd_const).cexp).mul hmul
  have hWc := continuousOn_univ.mp hWa.continuousOn
  have hUm : ContinuousOn U (Icc (-L) c ×ℂ Ici 0) := by
    change ContinuousOn (smoothedIntegrand upper q m h t) _
    rw [hWP]
    exact hWc.continuousOn.mul hu
  have hLm : ContinuousOn (smoothedIntegrand lower q m h t) (Icc (-L) c ×ℂ Iic 0) := by
    rw [hWP]
    exact hWc.continuousOn.mul hl
  have hnMap : MapsTo (fun z : ℂ ↦ -z) (Icc (-c) L ×ℂ Ici 0) (Icc (-L) c ×ℂ Iic 0) := by
    intro z hz
    rw [mem_reProdIm, mem_Icc, mem_Ici] at hz
    rw [mem_reProdIm, neg_re, neg_im, mem_Icc, mem_Iic]
    exact ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, by linarith [hz.2]⟩
  have hVm : ContinuousOn V (Icc (-c) L ×ℂ Ici 0) :=
    hLm.comp continuous_neg.continuousOn hnMap
  have hUdiff (s : ℂ) (hs : s ∈ (Ioo (-L) c ×ℂ Ioi 0)) : DifferentiableAt ℂ U s := by
    change DifferentiableAt ℂ (smoothedIntegrand upper q m h t) s
    rw [hWP]
    exact (hWa s (mem_univ _)).differentiableAt.mul (hud s hs)
  have hVdiff (s : ℂ) (hs : s ∈ (Ioo (-c) L ×ℂ Ioi 0)) : DifferentiableAt ℂ V s := by
    rw [mem_reProdIm, mem_Ioo, mem_Ioi] at hs
    have hs' : -s ∈ (Ioo (-L) c ×ℂ Iio 0) := by
      rw [mem_reProdIm, neg_re, neg_im, mem_Ioo, mem_Iio]
      exact ⟨⟨by linarith [hs.1.2], by linarith [hs.1.1]⟩, by linarith [hs.2]⟩
    have hdiff : DifferentiableAt ℂ (smoothedIntegrand lower q m h t) (-s) := by
      rw [hWP]
      exact (hWa (-s) (mem_univ _)).differentiableAt.mul (hld (-s) hs')
    exact hdiff.comp s (differentiableAt_id.neg)
  let R := L + c
  have hR : 0 ≤ R := add_nonneg hL hc
  have hbound (s : ℂ) (hs : s.re ∈ Icc (-L) c) : |s.re| ≤ R := by
    rw [abs_le]
    exact ⟨by dsimp [R]; linarith [hs.1], by dsimp [R]; linarith [hs.2]⟩
  obtain ⟨CU, _, hmajorU⟩ := norm_smoothedIntegrand_le (F := upper) (t := t)
    (q := q) (m := m) (B := B) hh hh₁ hA hR
  obtain ⟨CL, _, hmajorL⟩ := norm_smoothedIntegrand_le (F := lower) (t := t)
    (q := q) (m := m) (B := B) hh hh₁ hA hR
  have hbU (s : ℂ) (hs : s ∈ (Icc (-L) c ×ℂ Ici 0)) : ‖U s‖ ≤ CU * (1 + s.im ^ 2)⁻¹ :=
    hmajorU s (hbound s (mem_reProdIm.mp hs).1) (huGrowth s hs)
  have hbL (s : ℂ) (hs : s ∈ (Icc (-L) c ×ℂ Iic 0)) :
      ‖smoothedIntegrand lower q m h t s‖ ≤ CL * (1 + s.im ^ 2)⁻¹ :=
    hmajorL s (hbound s (mem_reProdIm.mp hs).1) (hlGrowth s hs)
  have hbV (s : ℂ) (hs : s ∈ (Icc (-c) L ×ℂ Ici 0)) : ‖V s‖ ≤ CL * (1 + s.im ^ 2)⁻¹ := by
    simpa only [V, neg_im, neg_sq] using hbL (-s) (hnMap hs)
  have hG (x : ℝ) (hx : x ∈ Icc (-L) c) : Integrable (G x) := by
    have hGup : EqOn (G x) (fun y : ℝ ↦ U ((x : ℂ) + y * I)) (Ici 0) := by
      intro y hy
      simp only [G, U, smoothedIntegrand, F, hxim, ite_eq_left (show 0 ≤ y from hy)]
    have hGlo : EqOn (G x) (fun y : ℝ ↦ smoothedIntegrand lower q m h t ((x : ℂ) + y * I))
        (Iio 0) := by
      intro y hy
      simp only [G, smoothedIntegrand, F, hxim, ite_eq_right (not_le.mpr (show y < 0 from hy))]
    have hGu : IntegrableOn (G x) (Ici 0) := by
      apply (integrableOn_congr_fun hGup measurableSet_Ici).2
      apply integrableOn_of_inverse_quadratic measurableSet_Ici
        (hUm.comp (by fun_prop) (fun y hy ↦ hmemU hx hy))
      intro y hy
      simpa only [hxim, Function.comp_apply] using hbU _ (hmemU hx hy)
    have hGl : IntegrableOn (G x) (Iio 0) := by
      apply (integrableOn_congr_fun hGlo measurableSet_Iio).2
      apply integrableOn_of_inverse_quadratic measurableSet_Iio
        (hLm.comp (by fun_prop) (fun y hy ↦ hmemL hx (le_of_lt hy)))
      intro y hy
      simpa only [hxim, Function.comp_apply] using hbL _ (hmemL hx (le_of_lt hy))
    simpa [← integrableOn_univ, union_comm (Ici (0 : ℝ)) (Iio 0)] using hGu.union hGl
  have hyU (x : ℝ) (y : ℝ) (hy : 0 < y) : U (x + y * I) = G x y := by
    simp only [U, G, smoothedIntegrand, F, hxim, ite_eq_left hy.le]
  have hyV (x : ℝ) (y : ℝ) (hy : 0 < y) : V (-x + y * I) = G x (-y) := by
    have hneg : -(-(x : ℂ) + y * I) = (x : ℂ) + (↑(-y) : ℂ) * I := by push_cast; ring
    simp only [V, G, hneg, smoothedIntegrand, F, hxim, ite_eq_right (not_le.mpr (neg_lt_zero.mpr hy))]
  have hUi (x : ℝ) (hx : x ∈ Icc (-L) c) :
      IntegrableOn (fun y : ℝ ↦ U (x + y * I)) (Ioi (0 : ℝ)) :=
    (hG x hx).integrableOn.congr_fun (fun y hy ↦ (hyU x y hy).symm) measurableSet_Ioi
  have hVi (x : ℝ) (hx : x ∈ Icc (-L) c) :
      IntegrableOn (fun y : ℝ ↦ V (-x + y * I)) (Ioi (0 : ℝ)) :=
    ((hG x hx).comp_neg).integrableOn.congr_fun (fun y hy ↦ (hyV x y hy).symm) measurableSet_Ioi
  have ha : (-L : ℝ) ∈ Icc (-L) c := ⟨le_rfl, hab⟩
  have hb : c ∈ Icc (-L) c := ⟨hab, le_rfl⟩
  have hshift : bankVertical U V c - bankVertical U V (-L) =
      ∫ x in -L..c, V (-(x : ℂ)) - U x := by
    refine bankVertical_sub_eq_integral_jump (upper := U) (reflectedLower := V) hab
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa only [uIcc_of_le hab] using hUm
    · simpa only [neg_neg, uIcc_of_le hba] using hVm
    · exact hUdiff
    · simpa only [neg_neg] using hVdiff
    · exact hUi _ ha
    · exact hUi _ hb
    · exact hVi _ ha
    · exact hVi _ hb
    · simpa only [uIcc_of_le hab] using tendsto_zero_of_inverse_quadratic hbU
    · simpa only [neg_neg, uIcc_of_le hba] using tendsto_zero_of_inverse_quadratic hbV
  have htr (F₀ : ℂ → ℂ) (hF₀ : ContinuousOn F₀ (Icc (-L) c ×ℂ Ici 0)) :
      ContinuousOn (fun x : ℝ ↦ F₀ (x : ℂ)) (Icc (-L) c) :=
    hF₀.comp continuous_ofReal.continuousOn (fun x hx ↦ by simpa [mem_reProdIm] using hx)
  have htrL : ContinuousOn (fun x : ℝ ↦ lower (x : ℂ)) (Icc (-L) c) :=
    hl.comp continuous_ofReal.continuousOn (fun x hx ↦ by simpa [mem_reProdIm] using hx)
  have hcut := integral_weightedJump_eq_smoothedFiniteCut hL hc q m (htrL.sub (htr upper hu))
    hjump hagree (h := h) (t := t)
  have hshift' : bankVertical U V c - bankVertical U V (-L) =
      k * smoothedFiniteCutIntegral D q m L h t := by
    calc
      _ = ∫ x in -L..c, W (x : ℂ) * (lower x - upper x) := by
        rw [hshift]
        apply intervalIntegral.integral_congr
        intro x _
        simp only [U, V, neg_neg, hW, mul_sub]
      _ = _ := hcut
  have hFourier := smoothed_laplace_bankVertical q m c h t hh (by linarith) hf hreg
    (G c) (hG c hb) (hyU c) (hyV c) (fun y ↦ by
      by_cases hy : 0 ≤ y
      · simp only [G, smoothedIntegrand, F, hxim, ite_eq_left hy, hUeq y hy, mul_assoc]
      · simp only [G, smoothedIntegrand, F, hxim, ite_eq_right hy,
          hLeq y (le_of_not_ge hy), mul_assoc])
  refine ⟨bankVertical U V (-L) / k, ?_, ?_⟩
  · change _ = bankVertical U V c / k at hFourier
    rw [hFourier]
    have he : bankVertical U V c = bankVertical U V (-L) +
        k * smoothedFiniteCutIntegral D q m L h t := by linear_combination hshift'
    rw [he, add_div, mul_div_cancel_left₀ _ hk, add_comm]
  · rw [bankVertical_eq_integral (hG (-L) ha) (hyU (-L)) (hyV (-L))]
    rw [show I * (∫ y, G (-L) y) / k = (I / k) * (∫ y, G (-L) y) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hvertical h t hh hh₁) (norm_nonneg _)).trans_eq (by
      dsimp [K]
      ring)

/-- A fixed finite cut gives an exponentially accurate inversion for every
jet. Continuous traces on both banks identify the density, and polynomial
growth on the closed strip suffices for moving the smoothed contour. -/
theorem finiteCut_inversion_of_banks {f D : ℝ → ℂ} {upper lower : ℂ → ℂ}
    {L c A : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) (hA : 0 ≤ A) (B : ℕ)
    (hu : ContinuousOn upper (Icc (-L) c ×ℂ Ici 0))
    (hl : ContinuousOn lower (Icc (-L) c ×ℂ Iic 0))
    (hud : ∀ s ∈ (Ioo (-L) c ×ℂ Ioi 0), DifferentiableAt ℂ upper s)
    (hld : ∀ s ∈ (Ioo (-L) c ×ℂ Iio 0), DifferentiableAt ℂ lower s)
    (huGrowth : ∀ s ∈ (Icc (-L) c ×ℂ Ici 0), ‖upper s‖ ≤ A * (1 + |s.im|) ^ B)
    (hlGrowth : ∀ s ∈ (Icc (-L) c ×ℂ Iic 0), ‖lower s‖ ≤ A * (1 + |s.im|) ^ B)
    (hjump : ∀ x ∈ Icc (0 : ℝ) L,
      lower (-(x : ℂ)) - upper (-(x : ℂ)) = (2 * Real.pi * I) * D x)
    (hagree : ∀ x ∈ Icc (0 : ℝ) c, lower (x : ℂ) = upper (x : ℂ))
    (hUeq : ∀ y : ℝ, 0 ≤ y → upper ((c : ℂ) + y * I) = oneSidedLaplace f (c + y * I))
    (hLeq : ∀ y : ℝ, y ≤ 0 → lower ((c : ℂ) + y * I) = oneSidedLaplace f (c + y * I))
    (hf : Measurable f) (hfi : Integrable (dampedPositive f c))
    (hreg : ∀ x > 0, ContDiffAt ℝ ∞ f x)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ x ≥ 1, ‖iteratedDeriv n f x‖ ≤ N * Real.exp x)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ 2,
      ‖iteratedDeriv m f t - finiteCutIntegral D m L t‖ ≤ C * Real.exp (-(L - ε) * t) := by
  have hdSmooth (n : ℕ) (x : ℝ) (hx : 0 < x) : ContDiffAt ℝ ∞ (iteratedDeriv n f) x := by
    induction n with
    | zero => simpa using hreg x hx
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.derivWithin (by simp)
  have hmeas (n : ℕ) : Measurable (iteratedDeriv n f) := by
    cases n with
    | zero => simpa using hf
    | succ n => rw [iteratedDeriv_succ]; exact measurable_deriv _
  have hD : ContinuousOn D (Icc 0 L) := by
    let k : ℂ := 2 * (Real.pi : ℂ) * I
    have hk : k ≠ 0 := by
      dsimp [k]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hm (x : ℝ) (hx : x ∈ Icc (0 : ℝ) L) : (-(x : ℂ)).re ∈ Icc (-L) c := by
      simp only [neg_re, ofReal_re, mem_Icc]
      exact ⟨neg_le_neg hx.2, (neg_nonpos.mpr hx.1).trans hc⟩
    have hu' : ContinuousOn (fun x : ℝ ↦ upper (-(x : ℂ))) (Icc 0 L) :=
      hu.comp continuous_ofReal.neg.continuousOn (fun x hx ↦
        mem_reProdIm.mpr ⟨hm x hx, by simp⟩)
    have hl' : ContinuousOn (fun x : ℝ ↦ lower (-(x : ℂ))) (Icc 0 L) :=
      hl.comp continuous_ofReal.neg.continuousOn (fun x hx ↦
        mem_reProdIm.mpr ⟨hm x hx, by simp⟩)
    apply ((hl'.sub hu').div_const k).congr
    intro x hx
    symm
    change (lower (-(x : ℂ)) - upper (-(x : ℂ))) / k = D x
    exact (div_eq_iff hk).2 (by rw [hjump x hx]; exact mul_comm _ _)
  apply finiteCut_error_of_smoothed_decomposition hL hε m (B + m + 1) (hmeas m) hD
    (fun q x hx ↦ (hdSmooth m x hx).of_le (by simp))
  · intro q
    simpa only [iteratedDeriv_eq_iterate, Function.iterate_add_apply] using hderiv (q + 1 + m)
  · exact fun q ↦ smoothed_decomposition_of_banks hL hc hA B q m hu hl hud hld huGrowth
      hlGrowth hjump hagree hUeq hLeq hfi (fun n x hx ↦ (hdSmooth n x hx).differentiableAt (by simp))

/-- A polynomial growth estimate for large imaginary part extends to a
closed bank by continuity on the remaining compact rectangle. -/
theorem exists_closedBank_growth_of_high_im {F : ℂ → ℂ} {s : Set ℝ} {a b A T : ℝ} {B : ℕ}
    (hs : IsClosed s) (hF : ContinuousOn F (Icc a b ×ℂ s))
    (hhigh : ∀ z ∈ (Icc a b ×ℂ s), T ≤ |z.im| → ‖F z‖ ≤ A * (1 + |z.im|) ^ B) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ (Icc a b ×ℂ s), ‖F z‖ ≤ C * (1 + |z.im|) ^ B := by
  let S : Set ℂ := Icc a b ×ℂ (s ∩ Icc (-T) T)
  have hS : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_Icc.reProdIm (hs.inter isClosed_Icc)
    · exact isCompact_Icc.isBounded.reProdIm (isCompact_Icc.isBounded.subset inter_subset_right)
  have hsub : S ⊆ Icc a b ×ℂ s := fun z hz ↦
    mem_reProdIm.mpr ⟨(mem_reProdIm.mp hz).1, (mem_reProdIm.mp hz).2.1⟩
  obtain ⟨M, hM⟩ := hS.bddAbove_image ((hF.mono hsub).norm)
  let C := max 0 (max A M)
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  by_cases hlarge : T ≤ |z.im|
  · apply (hhigh z hz hlarge).trans
    exact mul_le_mul_of_nonneg_right ((le_max_left A M).trans (le_max_right _ _)) (by positivity)
  · have hzlow : z ∈ S :=
      mem_reProdIm.mpr ⟨(mem_reProdIm.mp hz).1, (mem_reProdIm.mp hz).2,
        abs_le.mp (le_of_lt (lt_of_not_ge hlarge))⟩
    have hpow : 1 ≤ (1 + |z.im|) ^ B := one_le_pow₀ (by linarith [abs_nonneg z.im])
    exact (hM (mem_image_of_mem _ hzlow)).trans
      (((le_max_right A M).trans (le_max_right _ _)).trans (le_mul_of_one_le_right hC hpow))

end AmericanPut
