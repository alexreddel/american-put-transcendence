import AmericanPut.Analysis.FourierSmoothing
import Mathlib.Tactic.GCongr

/-!
# Removing the smoothing multiplier from the cut term
-/

namespace AmericanPut

open Complex MeasureTheory Set
open scoped Interval

/-- The density integral truncated at cut depth `L`. -/
noncomputable def finiteCutIntegral (D : ℝ → ℂ) (m : ℕ) (L t : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..L, (-(x : ℂ)) ^ m * exp (-(x : ℂ) * t) * D x

/-- The cut density integral with the contour smoothing multiplier. -/
noncomputable def smoothedFiniteCutIntegral (D : ℝ → ℂ) (q m : ℕ) (L h t : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..L,
    ((-(x : ℂ)) ^ m * exp (-(x : ℂ) * t) * D x) *
      smoothingMultiplier (momentKernel q) (-(h : ℂ) * x)

theorem norm_smoothedFiniteCutIntegral_sub_le {D : ℝ → ℂ} {L h t : ℝ}
    (hL : 0 ≤ L) (hh : 0 ≤ h) (hh' : h ≤ 1) (ht : 0 ≤ t)
    (hD : ContinuousOn D (Icc 0 L)) (q m : ℕ) :
    ‖smoothedFiniteCutIntegral D q m L h t - finiteCutIntegral D m L t‖ ≤
      (∫ x in (0 : ℝ)..L, ‖D x‖) * L ^ m * (∫ v : ℝ, ‖momentKernel q v‖) *
        (L ^ (q + 1) * Real.exp L) * h ^ (q + 1) := by
  let w := fun x : ℝ ↦ (-(x : ℂ)) ^ m * exp (-(x : ℂ) * t) * D x
  let H := fun x : ℝ ↦ smoothingMultiplier (momentKernel q) (-(h : ℂ) * x)
  let C := L ^ m * (∫ v : ℝ, ‖momentKernel q v‖) * (L ^ (q + 1) * Real.exp L) * h ^ (q + 1)
  have hw : ContinuousOn w (Icc 0 L) := by
    dsimp [w]
    exact (by fun_prop : Continuous
      (fun x : ℝ ↦ (-(x : ℂ)) ^ m * exp (-(x : ℂ) * t))).continuousOn.mul hD
  have hH : Continuous H :=
    (continuousOn_univ.mp (analyticOnNhd_smoothingMultiplier q).continuousOn).comp (by fun_prop)
  have hu : uIcc (0 : ℝ) L = Icc 0 L := uIcc_of_le hL
  have hwi : IntervalIntegrable w volume 0 L := (hu ▸ hw).intervalIntegrable
  have hHI : IntervalIntegrable (fun x ↦ w x * H x) volume 0 L := (hu ▸ hw.mul hH.continuousOn).intervalIntegrable
  unfold smoothedFiniteCutIntegral finiteCutIntegral
  change ‖(∫ x in (0 : ℝ)..L, w x * H x) - (∫ x in (0 : ℝ)..L, w x)‖ ≤ _
  rw [← intervalIntegral.integral_sub hHI hwi]
  have hpoint (x : ℝ) (hx : x ∈ Ioc 0 L) :
      ‖w x * H x - w x‖ ≤ ‖D x‖ * C := by
    have h0 : 0 ≤ x := hx.1.le
    have h1 : x ≤ L := hx.2
    have hnorm : ‖-(h : ℂ) * (x : ℂ)‖ = h * x := by
      simp [abs_of_nonneg hh, abs_of_nonneg h0, Real.norm_eq_abs]
    have hker := norm_smoothingMultiplier_sub_one_le q (-(h : ℂ) * x)
    rw [hnorm] at hker
    have hwgt : ‖w x‖ ≤ L ^ m * ‖D x‖ := by
      dsimp only [w]
      simp only [norm_mul, norm_pow, norm_neg, norm_exp, neg_mul, neg_re, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, norm_real, Real.norm_eq_abs,
        abs_of_nonneg h0]
      have hp : Real.exp (-(x * t)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg h0 ht))
      simpa using
        mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ h0 h1 m) hp
          (Real.exp_nonneg _) (pow_nonneg hL _)) (norm_nonneg (D x))
    rw [← mul_sub_one, norm_mul]
    calc
      _ ≤ L ^ m * ‖D x‖ * ((∫ v : ℝ, ‖momentKernel q v‖) *
          ((h * x) ^ (q + 1) * Real.exp (h * x))) := by gcongr
      _ ≤ L ^ m * ‖D x‖ * ((∫ v : ℝ, ‖momentKernel q v‖) *
          ((h * L) ^ (q + 1) * Real.exp L)) := by
        have htilt := mul_le_of_le_one_left h0 hh'
        gcongr
        exact htilt.trans h1
      _ = _ := by dsimp [C]; rw [mul_pow]; ring
  have hmajor : IntervalIntegrable (fun x : ℝ ↦ ‖D x‖ * C) volume 0 L :=
    (hu ▸ hD.norm.mul continuousOn_const).intervalIntegrable
  have hbound := intervalIntegral.norm_integral_le_of_norm_le hL (Filter.Eventually.of_forall hpoint) hmajor
  refine hbound.trans_eq ?_
  rw [intervalIntegral.integral_mul_const]
  dsimp [C]
  ring

/-- The horizontal contour contribution reduces to the cut density
integral. The interval to the right of zero contributes zero because the
two bank values there agree. -/
theorem integral_weightedJump_eq_smoothedFiniteCut {D : ℝ → ℂ} {L c h t : ℝ}
    {upper lower : ℂ → ℂ} (hL : 0 ≤ L) (hc : 0 ≤ c) (q m : ℕ)
    (hcont : ContinuousOn (fun x : ℝ ↦ lower (x : ℂ) - upper (x : ℂ)) (Icc (-L) c))
    (hjump : ∀ x ∈ Icc 0 L, lower (-(x : ℂ)) - upper (-(x : ℂ)) = (2 * Real.pi * I) * D x)
    (hagree : ∀ x ∈ Icc 0 c, lower (x : ℂ) = upper (x : ℂ)) :
    (∫ x in -L..c, ((x : ℂ) ^ m * exp ((x : ℂ) * t) *
      smoothingMultiplier (momentKernel q) ((h : ℂ) * x)) * (lower x - upper x)) =
      (2 * Real.pi * I) * smoothedFiniteCutIntegral D q m L h t := by
  let g := fun x : ℝ ↦ ((x : ℂ) ^ m * exp ((x : ℂ) * t) *
    smoothingMultiplier (momentKernel q) ((h : ℂ) * x)) * (lower x - upper x)
  have hH : Continuous (fun x : ℝ ↦ smoothingMultiplier (momentKernel q) ((h : ℂ) * x)) :=
    (continuousOn_univ.mp (analyticOnNhd_smoothingMultiplier q).continuousOn).comp (by fun_prop)
  have hg : ContinuousOn g (Icc (-L) c) := by
    have hp : Continuous (fun x : ℝ ↦ (x : ℂ) ^ m * exp ((x : ℂ) * t)) := by fun_prop
    exact (hp.mul hH).continuousOn.mul hcont
  have hleft : IntervalIntegrable g volume (-L) 0 :=
    (hg.mono (uIcc_of_le (neg_nonpos.mpr hL) ▸ Icc_subset_Icc_right hc)).intervalIntegrable
  have hright : IntervalIntegrable g volume 0 c :=
    (hg.mono (uIcc_of_le hc ▸ Icc_subset_Icc_left (neg_nonpos.mpr hL))).intervalIntegrable
  have hz : (∫ x in (0 : ℝ)..c, g x) = 0 := by
    have he : EqOn g (0 : ℝ → ℂ) (uIcc 0 c) := by
      intro x hx
      rw [uIcc_of_le hc] at hx
      simp [g, hagree x hx]
    rw [intervalIntegral.integral_congr he]
    simp
  change (∫ x in -L..c, g x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hz, add_zero,
    ← show (∫ x in (0 : ℝ)..L, g (-x)) = ∫ x in -L..0, g x by
      simp [intervalIntegral.integral_comp_neg] ]
  rw [smoothedFiniteCutIntegral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hL] at hx
  simp only [g, ofReal_neg, hjump x hx]
  rw [mul_neg, neg_mul]
  ring

end AmericanPut
