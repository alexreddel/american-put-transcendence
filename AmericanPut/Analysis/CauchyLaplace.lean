import AmericanPut.Analysis.LaplaceAnalytic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convolution

/-!
# A double Laplace integral as a Cauchy transform

This is the Fubini calculation used to replace the cut approximation by
the Cauchy transform of its density in Section 5.
-/

namespace AmericanPut

open Complex Set MeasureTheory

set_option maxHeartbeats 1000000 in
theorem oneSidedLaplace_cutDensity {D : ℝ → ℂ} (hD : Measurable D)
    (hDI : IntegrableOn D (Ioi (0 : ℝ))) {s : ℂ} (hs : 0 < s.re) :
    oneSidedLaplace (fun t ↦ ∫ x in Ioi (0 : ℝ), exp (-(x : ℂ) * t) * D x) s =
      ∫ x in Ioi (0 : ℝ), D x / (s + (x : ℂ)) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let F := fun (t x : ℝ) ↦ exp (-(s + (x : ℂ)) * t) * D x
  have hdec : IntegrableOn (fun t : ℝ ↦ Real.exp (-s.re * t)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have hprod : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-s.re * p.1) * ‖D p.2‖)
      (ν.prod ν) := hdec.mul_prod hDI.norm
  have hFI : Integrable (Function.uncurry F) (ν.prod ν) := by
    apply hprod.mono'
    · have h1 : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) :=
        continuous_ofReal.comp continuous_fst
      have h2 : Continuous (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) :=
        continuous_ofReal.comp continuous_snd
      have hE : Continuous (fun p : ℝ × ℝ ↦ exp (-(s + (p.2 : ℂ)) * p.1)) :=
        continuous_exp.comp (((continuous_const (y := s)).add h2).neg.mul h1)
      exact (hE.measurable.mul (hD.comp measurable_snd)).aestronglyMeasurable
    · have hpairs : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
        dsimp only [ν]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
      filter_upwards [hpairs] with p hp
      change ‖exp (-(s + (p.2 : ℂ)) * p.1) * D p.2‖ ≤
        Real.exp (-s.re * p.1) * ‖D p.2‖
      have ht : 0 ≤ p.1 := hp.1.le
      have hx : 0 ≤ p.2 := hp.2.le
      rw [norm_mul, norm_exp, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero,
        sub_zero, add_re, ofReal_re]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hx ht])) (norm_nonneg _)
  calc
    _ = ∫ t, (∫ x, F t x ∂ν) ∂ν := by
      unfold oneSidedLaplace
      apply integral_congr_ae
      filter_upwards with t
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [F]
      rw [← mul_assoc, ← exp_add, show -s * (t : ℂ) + -(x : ℂ) * t =
        -(s + (x : ℂ)) * t by ring]
    _ = ∫ x, (∫ t, F t x ∂ν) ∂ν := integral_integral_swap hFI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hneg : (-(s + (x : ℂ))).re < 0 := by
        have hpos : 0 < (x : ℝ) := hx
        simp only [neg_re, add_re, ofReal_re]
        linarith
      rw [show (∫ t, F t x ∂ν) =
        ∫ t in Ioi (0 : ℝ), exp (-(s + (x : ℂ)) * t) * D x from rfl,
        integral_mul_const, integral_exp_mul_complex_Ioi hneg]
      simp only [ofReal_zero, mul_zero, exp_zero]
      rw [neg_div_neg_eq]
      ring

/-- Laplace transformation sends forward convolution to multiplication. -/
theorem oneSidedLaplace_posConvolution {f g : ℝ → ℂ} {s : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ exp (-s * t) * f t) (Ioi (0 : ℝ)))
    (hg : IntegrableOn (fun t : ℝ ↦ exp (-s * t) * g t) (Ioi (0 : ℝ))) :
    oneSidedLaplace (posConvolution f g (ContinuousLinearMap.mul ℝ ℂ)) s =
      oneSidedLaplace f s * oneSidedLaplace g s := by
  unfold oneSidedLaplace
  change _ = ContinuousLinearMap.mul ℝ ℂ
    (∫ t in Ioi (0 : ℝ), exp (-s * t) * f t)
    (∫ t in Ioi (0 : ℝ), exp (-s * t) * g t)
  rw [← integral_posConvolution hf hg (ContinuousLinearMap.mul ℝ ℂ)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  unfold posConvolution
  rw [indicator_of_mem ht, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  change exp (-s * (t : ℂ)) * (f x * g (t - x)) =
    (exp (-s * (x : ℂ)) * f x) * (exp (-s * ((t - x : ℝ) : ℂ)) * g (t - x))
  rw [show -s * (t : ℂ) = -s * (x : ℂ) + -s * ((t - x : ℝ) : ℂ) by push_cast; ring,
    exp_add]
  ring

end AmericanPut
