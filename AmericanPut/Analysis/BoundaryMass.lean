import AmericanPut.Analysis.InitialTraces
import AmericanPut.Analysis.LeadingSlope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The mass identity at the origin of the slit

Integrability of the rescaled gap permits taking the limit of the original
Laplace transform at zero. The slit continuation computes the same limit.
-/

namespace AmericanPut

open Complex Filter MeasureTheory Set
open scoped Topology

set_option maxHeartbeats 600000 in
/-- The value at zero in the square-root variable equals the integral of
the rescaled gap. The long-maturity estimate in (3) gives the extra
integrability hypothesis. -/
theorem initialGapInRoot_zero_eq_integral (p : Parameters) {u : ℝ → ℝ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hint : IntegrableOn (fun t ↦ Real.exp t * u t) (Ioi (0 : ℝ)))
    (hEq : SatisfiesGapEquation p u) :
    initialGapInRoot p u 0 =
      ∫ t in Ioi (0 : ℝ), Complex.exp (t : ℂ) * (u t : ℂ) := by
  have hlim : Tendsto (fun x : ℝ ↦ gapTransform u 1 ((x : ℂ) ^ 2)) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), Complex.exp (t : ℂ) * (u t : ℂ))) := by
    simp only [gapTransform, pow_one]
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun t : ℝ ↦ ‖Real.exp t * u t‖)
    · exact Eventually.of_forall fun x ↦
        ((by unfold laplaceWeight; fun_prop : Measurable (laplaceWeight ((x : ℂ) ^ 2))).mul
          (continuous_ofReal.measurable.comp humeas)).aestronglyMeasurable
    · apply Eventually.of_forall
      intro x
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 ≤ t := ht.le
      simp only [laplaceWeight, norm_mul, norm_exp, neg_mul, neg_re, mul_re, ofReal_re,
        ofReal_im, mul_zero, sub_zero, sub_re, one_re, ← ofReal_pow, norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sq_nonneg x) ht']))
        (abs_nonneg _)
    · exact hint.norm
    · apply Eventually.of_forall
      intro t
      have hcont : Continuous (fun x : ℝ ↦ laplaceWeight ((x : ℂ) ^ 2) t * (u t : ℂ)) := by
        unfold laplaceWeight
        fun_prop
      have hc := (hcont.continuousAt.continuousWithinAt
        (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
      simpa [laplaceWeight] using hc
  have hcont := (analyticAt_initialGapInRoot p hu hM hdecay (z := 0)
    (by norm_num) (by norm_num)).continuousAt
  have hG : Tendsto (fun x : ℝ ↦ initialGapInRoot p u (x : ℂ)) (𝓝[>] 0)
      (𝓝 (initialGapInRoot p u 0)) := by
    have hh : Tendsto (ofReal : ℝ → ℂ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc := (continuous_ofReal.continuousAt.continuousWithinAt
        (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
      simpa using hc
    exact hcont.tendsto.comp hh
  have he : (fun x : ℝ ↦ initialGapInRoot p u (x : ℂ)) =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦ gapTransform u 1 ((x : ℂ) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ))] with x hx
    have hx' : 0 < x := hx
    have h := initialGapContinuation_eqOn p humeas hu hM hdecay hEq
      (show ((x : ℂ) ^ 2) ∈ {s : ℂ | 0 < s.re} by
        simpa [← ofReal_pow] using pow_pos hx' 2)
    have hsq : Complex.sqrt ((x : ℂ) ^ 2) = (x : ℂ) :=
      sq_cpow_two_inv (x := (x : ℂ)) (by simpa using hx')
    simpa only [initialGapContinuation, initialGapInRoot, hsq] using h
  exact tendsto_nhds_unique (hG.congr' he) hlim


private theorem ofReal_gapMass (a b : ℝ) :
    (gapMass a b : ℂ) = ∫ v in (0 : ℝ)..b, Complex.exp (-(a : ℂ) * v) := by
  unfold gapMass
  calc
    _ = ∫ v in (0 : ℝ)..b, (Real.exp (-a * v) : ℂ) := by
      rw [intervalIntegral.integral_ofReal]
    _ = _ := by simp_rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]

private theorem gapMass_eq {a : ℝ} (b : ℝ) (ha : a ≠ 0) :
    gapMass a b = (1 - Real.exp (-a * b)) / a := by
  apply Complex.ofReal_injective
  rw [ofReal_gapMass, integral_exp_mul_complex (neg_ne_zero.mpr (ofReal_ne_zero.mpr ha))]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero,
    ofReal_div, ofReal_sub, ofReal_one, ofReal_exp, ofReal_mul, ofReal_neg]
  rw [div_neg, ← neg_div, neg_sub]

/-- Real expression for the order-one Taylor remainder before the cut. -/
theorem continuedGapRemainder_one_real (u : ℝ → ℝ) {ρ z : ℝ} (ha : ρ + z ≠ 0) :
    continuedGapRemainder u 1 (ρ : ℂ) z =
      ((∫ t in Ioi (0 : ℝ), Real.exp ((1 - z ^ 2) * t) * (u t - gapMass (ρ + z) (u t))) : ℂ) := by
  have ha' : (ρ : ℂ) + (z : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [continuedGapRemainder_eq u le_rfl ha']
  unfold gapTaylorRemainder
  apply integral_congr_ae
  filter_upwards with t
  simp only [Finset.Icc_eq_empty (show ¬ (2 : ℕ) ≤ 1 by omega), Finset.sum_empty,
    mul_zero, sub_zero, ofReal_mul, ofReal_exp, ofReal_sub, ofReal_one, ofReal_pow]
  rw [laplaceWeight, neg_sub, gapMass_eq _ ha]
  push_cast
  field_simp [ha']
  ring


private theorem elementaryTransform_real (p : Parameters) (z : ℝ) :
    elementaryTransform (rho p) (mu p) (z : ℂ) =
      ((gapMass (rho p + z) (mu p) -
          Real.exp (-(rho p + z) * mu p) / (1 - rho p)) / (z ^ 2 - 1) : ℝ) := by
  unfold elementaryTransform
  rw [← show (gapMass (rho p + z) (mu p) : ℂ) =
      ∫ v in (0 : ℝ)..mu p, Complex.exp (-((rho p : ℂ) + z) * v) by
        rw [ofReal_gapMass, ofReal_add]]
  push_cast
  rfl

/-- The real representation of the initial transform in the square-root
variable. -/
theorem initialGapInRoot_eq_real (p : Parameters) (u : ℝ → ℝ) {z : ℝ}
    (hz : z ≠ 1) (ha : rho p + z ≠ 0) :
    initialGapInRoot p u (z : ℂ) =
      (((gapMass (rho p + z) (mu p) -
          Real.exp (-(rho p + z) * mu p) / (1 - rho p)) / (z ^ 2 - 1)) +
        ∫ t in Ioi (0 : ℝ), Real.exp ((1 - z ^ 2) * t) * (u t - gapMass (rho p + z) (u t)) : ℝ) := by
  unfold initialGapInRoot
  rw [continuedElementaryTransform_eq p (by exact_mod_cast hz), elementaryTransform_real,
    continuedGapRemainder_one_real u ha, ofReal_add]
  simp only [← ofReal_sub, ← ofReal_mul, integral_complex_ofReal]

private theorem gapMass_zero_parameter (b : ℝ) : gapMass 0 b = b := by
  simp [gapMass]

private theorem initialGapInRoot_zero_eq_real (p : Parameters) (u : ℝ → ℝ) :
    initialGapInRoot p u 0 =
      ((Real.exp (-rho p * mu p) / (1 - rho p) - gapMass (rho p) (mu p)) +
        ∫ t in Ioi (0 : ℝ), Real.exp t * (u t - gapMass (rho p) (u t)) : ℝ) := by
  by_cases hρ : rho p = 0
  · rw [initialGapInRoot, continuedElementaryTransform_eq p zero_ne_one,
      show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl, elementaryTransform_real]
    simp [hρ, continuedGapRemainder, continuedRemainderIntegrand, gapMass_zero_parameter,
      sub_eq_add_neg, add_comm]
    ring
  · have h := initialGapInRoot_eq_real p u (z := 0) zero_ne_one (by simpa using hρ)
    convert h using 1
    simp [sub_eq_add_neg, add_comm]
    ring

private theorem continuous_gapMass (a : ℝ) : Continuous (gapMass a) :=
  intervalIntegral.continuous_primitive (fun l r ↦
    (by fun_prop : Continuous (fun v : ℝ ↦ Real.exp (-a * v))).intervalIntegrable l r) 0

private theorem gapMass_mem_Icc {a b μ : ℝ} (hb : 0 ≤ b) (hbμ : b ≤ μ) :
    gapMass a b ∈ Icc 0 (Real.exp (|a| * μ) * b) := by
  constructor
  · exact intervalIntegral.integral_nonneg hb fun _ _ ↦ Real.exp_nonneg _
  · unfold gapMass
    have hi : Continuous (fun v : ℝ ↦ Real.exp (-a * v)) := by fun_prop
    calc
      _ ≤ ∫ v in (0 : ℝ)..b, Real.exp (|a| * μ) := by
        apply intervalIntegral.integral_mono_on hb (hi.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
        intro v hv
        exact Real.exp_le_exp.mpr
          (mul_le_mul (neg_le_abs a) (hv.2.trans hbμ) hv.1 (abs_nonneg _))
      _ = _ := by simp [mul_comm, smul_eq_mul]

theorem integrableOn_weighted_gapMass {u : ℝ → ℝ} (hu : Measurable u)
    {a μ w : ℝ} (hw : w ≤ 1) (hub : ∀ t > 0, u t ∈ Icc 0 μ)
    (hint : IntegrableOn (fun t ↦ Real.exp t * u t) (Ioi (0 : ℝ))) :
    IntegrableOn (fun t ↦ Real.exp (w * t) * gapMass a (u t)) (Ioi (0 : ℝ)) := by
  apply (hint.mul_const (Real.exp (|a| * μ))).mono'
  · have hm : Measurable (fun t ↦ gapMass a (u t)) := (continuous_gapMass a).measurable.comp hu
    exact ((by fun_prop : Measurable (fun t : ℝ ↦ Real.exp (w * t))).mul hm).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hB := gapMass_mem_Icc (a := a) (hub t ht).1 (hub t ht).2
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg hB.1]
    calc
      _ ≤ Real.exp t * (Real.exp (|a| * μ) * u t) :=
        mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_left ht'.le hw)) hB.2
          hB.1 (Real.exp_nonneg _)
      _ = _ := by ring

/-- The mass balance at zero used to control the odd part of the transform. -/
theorem initialGap_mass_balance (p : Parameters) {u : ℝ → ℝ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hub : ∀ t > 0, u t ∈ Icc 0 (mu p))
    (hint : IntegrableOn (fun t ↦ Real.exp t * u t) (Ioi (0 : ℝ)))
    (hEq : SatisfiesGapEquation p u) :
    gapMass (rho p) (mu p) +
        (∫ t in Ioi (0 : ℝ), Real.exp t * gapMass (rho p) (u t)) =
      Real.exp (-rho p * mu p) / (1 - rho p) := by
  have hmi := integrableOn_weighted_gapMass humeas (a := rho p) le_rfl hub hint
  have hmi' : IntegrableOn (fun t ↦ Real.exp t * gapMass (rho p) (u t)) (Ioi (0 : ℝ)) := by
    simpa only [one_mul] using hmi
  have h := initialGapInRoot_zero_eq_integral p humeas hu hM hdecay hint hEq
  rw [initialGapInRoot_zero_eq_real p u] at h
  simp only [← ofReal_exp, ← ofReal_mul, integral_complex_ofReal] at h
  have hreal := Complex.ofReal_injective h
  simp only [mul_sub] at hreal
  rw [integral_sub hint hmi'] at hreal
  linarith

end AmericanPut
