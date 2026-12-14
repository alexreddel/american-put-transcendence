import AmericanPut.Analysis.Laplace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Holomorphy of a one-sided Laplace transform

An exponential majorant for a measurable function gives a half-plane of
holomorphy and permits differentiation under the integral.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Topology

/-- One-sided Laplace transform on positive real times. -/
noncomputable def oneSidedLaplace (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * f t

private theorem measurable_laplaceIntegrand (f : ℝ → ℂ) (hf : Measurable f) (s : ℂ) :
    Measurable (fun t : ℝ ↦ Complex.exp (-s * t) * f t) := by fun_prop

private theorem integrableOn_laplaceIntegrand {f : ℝ → ℂ} (hf : Measurable f)
    {M ω : ℝ} (hb : ∀ t > 0, ‖f t‖ ≤ M * Real.exp (ω * t))
    {s : ℂ} (hs : ω < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) (Ioi (0 : ℝ)) := by
  apply ((integrableOn_exp_mul_Ioi (a := ω - s.re) (sub_neg.mpr hs) 0).const_mul M).mono'
  · exact (measurable_laplaceIntegrand f hf s).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← neg_mul]
    calc
      _ ≤ Real.exp (-s.re * t) * (M * Real.exp (ω * t)) :=
        mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_nonneg _)
      _ = M * Real.exp ((ω - s.re) * t) := by
        rw [sub_mul, sub_eq_add_neg, ← neg_mul, Real.exp_add]
        ring

/-- Differentiating a Laplace transform under the integral on its open
half-plane of absolute convergence supplied by an exponential majorant. -/
theorem hasDerivAt_oneSidedLaplace {f : ℝ → ℂ} (hf : Measurable f)
    {M ω : ℝ} (hM : 0 ≤ M) (hb : ∀ t > 0, ‖f t‖ ≤ M * Real.exp (ω * t))
    {s : ℂ} (hs : ω < s.re) :
    HasDerivAt (oneSidedLaplace f)
      (∫ t in Ioi (0 : ℝ), -(t : ℂ) * (Complex.exp (-s * t) * f t)) s := by
  let δ := (s.re - ω) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let U := {z : ℂ | ω + 2 * δ < z.re}
  have hU : U ∈ 𝓝 s := by
    apply IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re)
    change ω + 2 * δ < s.re
    dsimp [δ]
    linarith
  let g := fun (z : ℂ) (t : ℝ) ↦ Complex.exp (-z * t) * f t
  let g' := fun (z : ℂ) (t : ℝ) ↦ -(t : ℂ) * (Complex.exp (-z * t) * f t)
  have hd (z : ℂ) (t : ℝ) : HasDerivAt (fun y ↦ g y t) (g' z t) z := by
    have he := (((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp).mul_const (f t)
    simpa [g, g', mul_assoc, mul_left_comm, mul_comm] using he
  change HasDerivAt (fun z ↦ ∫ t in Ioi (0 : ℝ), g z t)
    (∫ t in Ioi (0 : ℝ), g' s t) s
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := g) (F' := g') (bound := fun t : ℝ ↦ M / δ * Real.exp (-δ * t))
    hU (Eventually.of_forall fun z ↦ (measurable_laplaceIntegrand f hf z).aestronglyMeasurable)
    (integrableOn_laplaceIntegrand hf hb hs) ?_ ?_ ?_
    (Eventually.of_forall fun t z _ ↦ hd z t)).2
  · exact ((by fun_prop : Measurable (fun t : ℝ ↦ -(t : ℂ))).mul
      (measurable_laplaceIntegrand f hf s)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    change ω + 2 * δ < z.re at hz
    change ‖-(t : ℂ) * (Complex.exp (-z * t) * f t)‖ ≤ _
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← neg_mul]
    have htbound : t ≤ Real.exp (δ * t) / δ := by
      apply (le_div_iff₀ hδ).2
      linarith [Real.add_one_le_exp (δ * t)]
    calc
      _ ≤ t * (Real.exp (-z.re * t) * (M * Real.exp (ω * t))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_nonneg _)) ht.le
      _ = t * (M * Real.exp ((ω - z.re) * t)) := by
        rw [sub_mul, sub_eq_add_neg, ← neg_mul, Real.exp_add]
        ring
      _ ≤ t * (M * Real.exp (-(2 * δ) * t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht.le)) hM) ht.le
      _ ≤ (Real.exp (δ * t) / δ) * (M * Real.exp (-(2 * δ) * t)) :=
        mul_le_mul_of_nonneg_right htbound (by positivity)
      _ = M / δ * Real.exp (-δ * t) := by
        rw [show -δ * t = δ * t + -(2 * δ) * t by ring, Real.exp_add]
        ring
  · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).const_mul _

theorem analyticOnNhd_oneSidedLaplace {f : ℝ → ℂ} (hf : Measurable f)
    {M ω : ℝ} (hM : 0 ≤ M) (hb : ∀ t > 0, ‖f t‖ ≤ M * Real.exp (ω * t)) :
    AnalyticOnNhd ℂ (oneSidedLaplace f) {s | ω < s.re} := by
  have hd : DifferentiableOn ℂ (oneSidedLaplace f) {s | ω < s.re} :=
    fun _ hz ↦ (hasDerivAt_oneSidedLaplace hf hM hb hz).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

/-- The transform of the `j`th power extends to the half-plane
`Re s > 1-j` from the exponential decay bound of Section 3. -/
theorem analyticOnNhd_gapTransform {u : ℝ → ℝ} (hu : Measurable u)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) (j : ℕ) :
    AnalyticOnNhd ℂ (gapTransform u j) {s | 1 - (j : ℝ) < s.re} := by
  let f := fun t : ℝ ↦ Complex.exp (t : ℂ) * (u t : ℂ) ^ j
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hbound (t : ℝ) (ht : 0 < t) :
      ‖f t‖ ≤ M ^ j * Real.exp ((1 - (j : ℝ)) * t) := by
    have hpow := pow_le_pow_left₀ (abs_nonneg (u t)) (hb t ht) j
    calc
      ‖f t‖ = Real.exp t * |u t| ^ j := by simp [f, Complex.norm_exp, Real.norm_eq_abs]
      _ ≤ Real.exp t * (M * Real.exp (-t)) ^ j :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
      _ = M ^ j * Real.exp ((1 - (j : ℝ)) * t) := by
        rw [mul_pow, ← Real.exp_nat_mul, show (1 - (j : ℝ)) * t = t + j * -t by ring,
          Real.exp_add]
        ring
  have he : gapTransform u j = oneSidedLaplace f := by
    funext s
    unfold gapTransform oneSidedLaplace
    apply integral_congr_ae
    filter_upwards with t
    have hargs : -(s - 1) * (t : ℂ) = -s * (t : ℂ) + (t : ℂ) := by ring
    rw [laplaceWeight, hargs, Complex.exp_add, mul_assoc]
  rw [he]
  exact analyticOnNhd_oneSidedLaplace hf (pow_nonneg hM _) hbound

end AmericanPut
