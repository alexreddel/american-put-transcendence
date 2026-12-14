import AmericanPut.Analysis.CauchyLaplace
import AmericanPut.Analysis.SegmentConvolution

/-!
# Passing a finite-cut approximation through powers and Laplace transform

Exponentially small errors stay exponentially small under a fixed power
when both functions are bounded. The error transform is then holomorphic
up to the real part permitted by that decay.
-/

namespace AmericanPut

open Complex MeasureTheory Set

private theorem norm_pow_sub_pow_le_of_bound (u v : ℂ) (j : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖u ^ j - v ^ j‖ ≤ (j : ℝ) * B ^ j * ‖u - v‖ := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  induction j with
  | zero => simp
  | succ j ih =>
    have he : u ^ (j + 1) - v ^ (j + 1) =
      u * (u ^ j - v ^ j) + (u - v) * v ^ j := by ring
    rw [he]
    calc
      _ ≤ ‖u * (u ^ j - v ^ j)‖ + ‖(u - v) * v ^ j‖ := norm_add_le _ _
      _ ≤ B * ((j : ℝ) * B ^ j * ‖u - v‖) + ‖u - v‖ * B ^ j := by
        rw [norm_mul, norm_mul, norm_pow]
        have hp := pow_le_pow_left₀ (norm_nonneg v) hv j
        gcongr
      _ ≤ B * ((j : ℝ) * B ^ j * ‖u - v‖) + ‖u - v‖ * (B ^ j * B) := by
        gcongr
        exact le_mul_of_one_le_right (pow_nonneg hB₀ _) hB
      _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

/-- Given a bounded finite-cut approximation with an exponential error,
the difference of the power transforms has the enlarged holomorphy domain. -/
theorem analyticOnNhd_laplacePowerError {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g)
    (j : ℕ) {B C a : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hfb : ∀ t > 0, ‖f t‖ ≤ B) (hgb : ∀ t > 0, ‖g t‖ ≤ B)
    (herr : ∀ t > 0, ‖f t - g t‖ ≤ C * Real.exp (-a * t)) :
    AnalyticOnNhd ℂ (oneSidedLaplace (fun t ↦ f t ^ j - g t ^ j)) {s | -a < s.re} := by
  apply analyticOnNhd_oneSidedLaplace ((hf.pow_const _).sub (hg.pow_const _))
    (M := (j : ℝ) * B ^ j * C)
  · have hB₀ : 0 ≤ B := zero_le_one.trans hB
    positivity
  · intro t ht
    calc
      _ ≤ (j : ℝ) * B ^ j * ‖f t - g t‖ :=
        norm_pow_sub_pow_le_of_bound _ _ _ hB (hfb t ht) (hgb t ht)
      _ ≤ (j : ℝ) * B ^ j * (C * Real.exp (-a * t)) :=
        mul_le_mul_of_nonneg_left (herr t ht) (by
          have hB₀ : 0 ≤ B := zero_le_one.trans hB
          positivity)
      _ = _ := by ring

/-- The holomorphic power error is uniformly bounded at a positive distance
from the edge of its convergence half-plane. -/
theorem norm_laplacePowerError_le {f g : ℝ → ℂ} (j : ℕ) {B C a δ : ℝ}
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hfb : ∀ t > 0, ‖f t‖ ≤ B) (hgb : ∀ t > 0, ‖g t‖ ≤ B)
    (herr : ∀ t > 0, ‖f t - g t‖ ≤ C * Real.exp (-a * t)) {s : ℂ} (hs : δ ≤ s.re + a) :
    ‖oneSidedLaplace (fun t ↦ f t ^ j - g t ^ j) s‖ ≤ ((j : ℝ) * B ^ j * C) / δ := by
  let K := (j : ℝ) * B ^ j * C
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hI : IntegrableOn (fun t : ℝ ↦ K * Real.exp (-δ * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).const_mul K
  have hEval : (∫ t in Ioi (0 : ℝ), K * Real.exp (-δ * t)) = K / δ := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hδ)]
    simp [div_eq_mul_inv]
  change ‖oneSidedLaplace (fun t ↦ f t ^ j - g t ^ j) s‖ ≤ K / δ
  rw [← hEval, oneSidedLaplace]
  apply norm_integral_le_of_norm_le hI
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  have hpow := norm_pow_sub_pow_le_of_bound _ _ j hB (hfb t ht) (hgb t ht)
  calc
    _ ≤ Real.exp (-s.re * t) * ((j : ℝ) * B ^ j * ‖f t - g t‖) :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
    _ ≤ Real.exp (-s.re * t) * ((j : ℝ) * B ^ j * (C * Real.exp (-a * t))) := by
      gcongr
      exact herr t ht
    _ = K * Real.exp (-(s.re + a) * t) := by
      rw [show -(s.re + a) * t = -s.re * t + -a * t by ring, Real.exp_add]
      dsimp [K]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hK
      exact mul_le_mul_of_nonneg_right (neg_le_neg hs) ht.le

/-- The Cauchy transform of a continuous density on a compact interval is
holomorphic away from the corresponding reflected interval. -/
theorem analyticOnNhd_truncatedCauchy {D : ℝ → ℂ} {L : ℝ}
    (hD : ContinuousOn D (uIcc (0 : ℝ) L)) :
    AnalyticOnNhd ℂ (fun s ↦ ∫ x in (0 : ℝ)..L, D x / (s + (x : ℂ)))
      {s | s ∉ (fun x : ℝ ↦ -(x : ℂ)) '' uIcc (0 : ℝ) L} := by
  let U := {s | s ∉ (fun x : ℝ ↦ -(x : ℂ)) '' uIcc (0 : ℝ) L}
  have hU : IsOpen U :=
    (isCompact_uIcc.image continuous_ofReal.neg).isClosed.isOpen_compl
  have hne {x : ℝ} (hx : x ∈ uIcc (0 : ℝ) L) {s : ℂ} (hs : s ∈ U) :
      s + (x : ℂ) ≠ 0 := fun hz ↦
    hs ⟨x, hx, (eq_neg_of_add_eq_zero_left hz).symm⟩
  apply analyticOnNhd_intervalIntegral hU
  · have hc : ContinuousOn (fun p : ℂ × ℝ ↦ D p.2) (U ×ˢ uIcc (0 : ℝ) L) :=
      hD.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
    have hd : Continuous (fun p : ℂ × ℝ ↦ p.1 + (p.2 : ℂ)) :=
      continuous_fst.add (continuous_ofReal.comp continuous_snd)
    exact hc.div hd.continuousOn (fun _ hp ↦ hne hp.2 hp.1)
  · intro x hx s hs
    have hnum : AnalyticAt ℂ (fun _ : ℂ ↦ D x) s := analyticAt_const
    have hden : AnalyticAt ℂ (fun z : ℂ ↦ z + (x : ℂ)) s :=
      analyticAt_id.add analyticAt_const
    exact hnum.div hden (hne hx hs)

end AmericanPut
