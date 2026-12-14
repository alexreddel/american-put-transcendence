import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Error estimates for Watson's lemma

A power majorant at the origin integrates to the corresponding Gamma
multiple. The infinite tail of each model monomial is exponentially small.
-/

namespace AmericanPut

open Complex MeasureTheory Set Real
open scoped Interval

private theorem integrableOn_laplaceMonomial {a t : ℝ} (ha : -1 < a) (ht : 0 < t) :
    IntegrableOn (fun x : ℝ ↦ x ^ a * Real.exp (-t * x)) (Ioi 0) := by
  simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := 1) ha zero_lt_one ht

theorem integral_laplaceMonomial {a t : ℝ} (ha : -1 < a) (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), x ^ a * Real.exp (-t * x) = t ^ (-(a + 1)) * Real.Gamma (a + 1) := by
  simpa only [Real.rpow_one, div_one, one_mul, mul_one] using
    integral_rpow_mul_exp_neg_mul_rpow (p := 1) zero_lt_one ha ht

/-- A power bound on the cut gives a Gamma majorant for the Laplace error. -/
theorem norm_laplace_cut_error_le {g : ℝ → ℂ} {a L t C : ℝ} (ha : -1 < a)
    (hL : 0 ≤ L) (ht : 0 < t) (hC : 0 ≤ C)
    (hg : ∀ x ∈ Ioc 0 L, ‖g x‖ ≤ C * x ^ a) :
    ‖∫ x in (0 : ℝ)..L, Complex.exp (-(t : ℂ) * x) * g x‖ ≤
      C * (t ^ (-(a + 1)) * Real.Gamma (a + 1)) := by
  let w := fun x : ℝ ↦ C * (x ^ a * Real.exp (-t * x))
  have hw : IntegrableOn w (Ioi 0) := (integrableOn_laplaceMonomial ha ht).const_mul C
  rw [intervalIntegral.integral_of_le hL]
  have hnorm :
      ‖∫ x in Ioc (0 : ℝ) L, Complex.exp (-(t : ℂ) * x) * g x‖ ≤ ∫ x in Ioc 0 L, w x := by
    apply norm_integral_le_of_norm_le (hw.mono_set Ioc_subset_Ioi_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
      ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact (mul_le_mul_of_nonneg_left (hg x hx) (Real.exp_nonneg _)).trans_eq (by
      dsimp [w]
      rw [neg_mul]
      ring)
  refine hnorm.trans ((setIntegral_mono_set hw ?_
    (Filter.Eventually.of_forall Ioc_subset_Ioi_self)).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 ≤ x := hx.le
    dsimp [w]
    positivity
  · unfold w
    rw [integral_const_mul, integral_laplaceMonomial ha ht]

/-- Removing the upper cutoff from a model monomial leaves an
exponentially small tail. -/
theorem integral_laplaceMonomial_tail_le {a L t : ℝ} (ha : -1 < a)
    (hL : 0 ≤ L) (ht : 0 < t) :
    (∫ x in Ioi L, x ^ a * Real.exp (-t * x)) ≤
      Real.exp (-(t / 2) * L) * ((t / 2) ^ (-(a + 1)) * Real.Gamma (a + 1)) := by
  have ht' : 0 < t / 2 := by positivity
  have hsub : Ioi L ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hL
  let w := fun x : ℝ ↦ x ^ a * Real.exp (-(t / 2) * x)
  let E := Real.exp (-(t / 2) * L)
  have hw : IntegrableOn w (Ioi (0 : ℝ)) := integrableOn_laplaceMonomial ha ht'
  have hwE : IntegrableOn (fun x ↦ E * w x) (Ioi (0 : ℝ)) := hw.const_mul E
  have hw0 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x ↦ E * w x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 ≤ x := hx.le
    dsimp [w, E]
    positivity
  calc
    _ ≤ ∫ x in Ioi L, E * w x := by
      apply setIntegral_mono_on ((integrableOn_laplaceMonomial ha ht).mono_set hsub)
        (hwE.mono_set hsub) measurableSet_Ioi
      intro x hx
      have hx' : 0 ≤ x := (hsub hx).le
      rw [show -t * x = -(t / 2) * x + -(t / 2) * x by ring, Real.exp_add]
      dsimp [w, E]
      rw [← mul_assoc, mul_comm (Real.exp (-(t / 2) * L))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hx.le (by linarith)
    _ ≤ ∫ x in Ioi (0 : ℝ), E * w x :=
      setIntegral_mono_set hwE hw0 (Filter.Eventually.of_forall hsub)
    _ = _ := by
      unfold w E
      rw [integral_const_mul, integral_laplaceMonomial ha ht']

/-- The error in extending a single cut monomial integral to infinity. -/
theorem norm_finite_laplaceMonomial_sub_le (c : ℂ) {a L t : ℝ} (ha : -1 < a)
    (hL : 0 ≤ L) (ht : 0 < t) :
    ‖(∫ x in (0 : ℝ)..L, Complex.exp (-(t : ℂ) * x) * (c * (x ^ a : ℝ))) -
      c * (t ^ (-(a + 1)) * Real.Gamma (a + 1) : ℝ)‖ ≤
        ‖c‖ * (Real.exp (-(t / 2) * L) *
          ((t / 2) ^ (-(a + 1)) * Real.Gamma (a + 1))) := by
  let g := fun x : ℝ ↦ x ^ a * Real.exp (-t * x)
  have hg : IntegrableOn g (Ioi 0) := integrableOn_laplaceMonomial ha ht
  have hsub : Ioi L ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hL
  have hsum := intervalIntegral.integral_interval_add_Ioi hg (hg.mono_set hsub)
  have hcut : (∫ x in (0 : ℝ)..L, Complex.exp (-(t : ℂ) * x) * (c * (x ^ a : ℝ))) =
      c * (∫ x in (0 : ℝ)..L, g x : ℝ) := by
    rw [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL,
      ← integral_complex_ofReal, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x _
    dsimp only [g]
    rw [ofReal_mul, Complex.ofReal_exp, ofReal_mul, ofReal_neg]
    ring
  have hgfull : (∫ x in Ioi 0, g x) = t ^ (-(a + 1)) * Real.Gamma (a + 1) :=
    integral_laplaceMonomial ha ht
  have hgdiff : (∫ x in (0 : ℝ)..L, g x) - (∫ x in Ioi 0, g x) = -(∫ x in Ioi L, g x) := by
    rw [← hsum]
    ring
  have hn : 0 ≤ (∫ x in Ioi L, g x) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    have hx' : 0 ≤ x := (hsub hx).le
    dsimp [g]
    positivity
  rw [hcut, ← hgfull, ← mul_sub, ← ofReal_sub, hgdiff, norm_mul, norm_real,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (integral_laplaceMonomial_tail_le ha hL ht) (norm_nonneg _)

end AmericanPut
