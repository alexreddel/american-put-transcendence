import AmericanPut.Analysis.HeatGaussian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differential identities for tilted Gaussian tails

An exponential spatial profile cut at a fixed point has a Gaussian heat
evolution expressed by a normal CDF. Its derivatives are again given by the
heat kernel. The formulas are the local input for differentiating heat
potentials with a moving cut.
-/

namespace AmericanPut

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

theorem normalCDF_eq_integral (x : ℝ) :
    normalCDF x = ∫ Y in Iic x, gaussianPDFReal 0 1 Y := by
  rw [normalCDF, cdf_eq_real, Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

theorem hasDerivAt_normalCDF (x : ℝ) : HasDerivAt normalCDF (gaussianPDFReal 0 1 x) x := by
  have hf : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hi := integrable_gaussianPDFReal 0 1
  have he : normalCDF = fun x ↦ normalCDF 0 + ∫ Y in (0 : ℝ)..x, gaussianPDFReal 0 1 Y := by
    funext x
    rw [normalCDF_eq_integral 0, normalCDF_eq_integral x,
      ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    ring
  rw [he]
  exact (hf.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _

/-- Upper-tail heat evolution of a truncated exponential spatial density. -/
noncomputable def heatGaussianTail (z c t X : ℝ) : ℝ :=
  Real.exp (z * X + z ^ 2 * t) * normalCDF ((X + 2 * z * t - c) / Real.sqrt (2 * t))

theorem heatGaussianTail_eq_integral {t : ℝ} (ht : 0 < t) (z c X : ℝ) :
    heatGaussianTail z c t X = ∫ Y in Ici c, Real.exp (z * Y) * heatGaussian t (X - Y) := by
  rw [heatGaussianTail, ← integral_exp_mul_heatGaussian_Ici ht z X c]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun Y ↦ by
    change Real.exp (z * Y) * heatGaussian t (Y - X) = Real.exp (z * Y) * heatGaussian t (X - Y)
    rw [← neg_sub X Y, heatGaussian_neg]

private theorem normalPDF_rescale {t : ℝ} (ht : 0 < t) (a : ℝ) :
    gaussianPDFReal 0 1 (a / Real.sqrt (2 * t)) / Real.sqrt (2 * t) = heatGaussian t a := by
  have ht' : 0 < 2 * t := by positivity
  have hs : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr ht'
  have hπ : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  have hprod : Real.sqrt (4 * Real.pi * t) = Real.sqrt (2 * Real.pi) * Real.sqrt (2 * t) := by
    rw [← Real.sqrt_mul hπ.le]
    congr 1
    ring
  have hE : -(a / Real.sqrt (2 * t)) ^ 2 / 2 = -(a ^ 2) / (4 * t) := by
    rw [div_pow, Real.sq_sqrt ht'.le]
    ring
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, heatGaussian, hE, hprod]
  rw [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem normalPDF_heatTilt {t : ℝ} (ht : 0 < t) (z c X : ℝ) :
    Real.exp (z * X + z ^ 2 * t) *
      (gaussianPDFReal 0 1 ((X + 2 * z * t - c) / Real.sqrt (2 * t)) / Real.sqrt (2 * t)) =
      Real.exp (z * c) * heatGaussian t (X - c) := by
  rw [normalPDF_rescale ht, heatGaussian, heatGaussian, mul_left_comm (Real.exp (z * X + z ^ 2 * t)),
    mul_left_comm (Real.exp (z * c)), ← Real.exp_add, ← Real.exp_add]
  congr 2
  field_simp [ht.ne']
  ring

theorem hasDerivAt_heatGaussianTail_space {t : ℝ} (ht : 0 < t) (z c X : ℝ) :
    HasDerivAt (heatGaussianTail z c t)
      (z * heatGaussianTail z c t X + Real.exp (z * c) * heatGaussian t (X - c)) X := by
  let s := Real.sqrt (2 * t)
  have hq : HasDerivAt (fun x : ℝ ↦ (x + 2 * z * t - c) / s) (1 / s) X :=
    (((hasDerivAt_id X).add_const (2 * z * t)).sub_const c).div_const s
  have hΦ := (hasDerivAt_normalCDF ((X + 2 * z * t - c) / s)).comp X hq
  have hE : HasDerivAt (fun x : ℝ ↦ Real.exp (z * x + z ^ 2 * t))
      (Real.exp (z * X + z ^ 2 * t) * z) X := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id X).const_mul z).add_const (z ^ 2 * t)).exp
  have hh := hE.mul hΦ
  convert hh using 1
  · rfl
  · change _ = Real.exp (z * X + z ^ 2 * t) * z * normalCDF ((X + 2 * z * t - c) / s) +
        Real.exp (z * X + z ^ 2 * t) * (gaussianPDFReal 0 1 ((X + 2 * z * t - c) / s) * (1 / s))
    rw [mul_one_div, normalPDF_heatTilt ht]
    simp only [heatGaussianTail, s]
    ring

theorem hasDerivAt_heatGaussianTail_space₂ {t : ℝ} (ht : 0 < t) (z c X : ℝ) :
    HasDerivAt (deriv (heatGaussianTail z c t))
      (z ^ 2 * heatGaussianTail z c t X +
        (z - (X - c) / (2 * t)) * (Real.exp (z * c) * heatGaussian t (X - c))) X := by
  have he : deriv (heatGaussianTail z c t) = fun x ↦
      z * heatGaussianTail z c t x + Real.exp (z * c) * heatGaussian t (x - c) :=
    funext (fun x ↦ (hasDerivAt_heatGaussianTail_space ht z c x).deriv)
  rw [he]
  have hG := (hasDerivAt_heatGaussian_space t (X - c)).comp X ((hasDerivAt_id X).sub_const c)
  have h := ((hasDerivAt_heatGaussianTail_space ht z c X).const_mul z).add
    (hG.const_mul (Real.exp (z * c)))
  convert h using 1
  · rfl
  · change _ = z * (z * heatGaussianTail z c t X + Real.exp (z * c) * heatGaussian t (X - c)) +
      Real.exp (z * c) * ((-((X - c) / (2 * t)) * heatGaussian t (X - c)) * 1)
    ring

theorem hasDerivAt_heatGaussianTail_time {t : ℝ} (ht : 0 < t) (z c X : ℝ) :
    HasDerivAt (fun t ↦ heatGaussianTail z c t X)
      (z ^ 2 * heatGaussianTail z c t X +
        (z - (X - c) / (2 * t)) * (Real.exp (z * c) * heatGaussian t (X - c))) t := by
  let s := Real.sqrt (2 * t)
  have ht' : 0 < 2 * t := by positivity
  have hs : 0 < s := Real.sqrt_pos.mpr ht'
  have hsD : HasDerivAt (fun h : ℝ ↦ Real.sqrt (2 * h)) (1 / s) t := by
    have h := (((hasDerivAt_id t).const_mul 2).sqrt ht'.ne')
    convert h using 1
    · rfl
    · change 1 / s = 2 * 1 / (2 * s)
      field_simp [hs.ne']
  have hnum : HasDerivAt (fun h : ℝ ↦ X + 2 * z * h - c) (2 * z) t := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul (2 * z)).const_add X).sub_const c
  have hq : HasDerivAt (fun h : ℝ ↦ (X + 2 * z * h - c) / Real.sqrt (2 * h))
      ((z - (X - c) / (2 * t)) / s) t := by
    convert hnum.div hsD hs.ne' using 1
    change ((z - (X - c) / (2 * t)) / s) = (2 * z * s - (X + 2 * z * t - c) * (1 / s)) / s ^ 2
    have hs2 : s ^ 2 = 2 * t := Real.sq_sqrt ht'.le
    rw [hs2]
    field_simp [ht.ne', hs.ne']
    rw [hs2]
    ring
  have hΦ := (hasDerivAt_normalCDF ((X + 2 * z * t - c) / s)).comp t hq
  have hE : HasDerivAt (fun h : ℝ ↦ Real.exp (z * X + z ^ 2 * h))
      (Real.exp (z * X + z ^ 2 * t) * z ^ 2) t := by
    simpa only [id_eq, mul_one] using
      ((((hasDerivAt_id t).const_mul (z ^ 2)).const_add (z * X)).exp)
  have hh := hE.mul hΦ
  convert hh using 1
  · rfl
  · change _ = Real.exp (z * X + z ^ 2 * t) * z ^ 2 * normalCDF ((X + 2 * z * t - c) / s) +
        Real.exp (z * X + z ^ 2 * t) * (gaussianPDFReal 0 1 ((X + 2 * z * t - c) / s) *
          ((z - (X - c) / (2 * t)) / s))
    rw [show Real.exp (z * X + z ^ 2 * t) * (gaussianPDFReal 0 1 ((X + 2 * z * t - c) / s) *
        ((z - (X - c) / (2 * t)) / s)) = (z - (X - c) / (2 * t)) *
          (Real.exp (z * X + z ^ 2 * t) * (gaussianPDFReal 0 1 ((X + 2 * z * t - c) / s) / s)) by ring,
      normalPDF_heatTilt ht]
    simp only [heatGaussianTail, s]
    ring

private theorem tendsto_heatTail_sqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (2 * t))
    (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h : Continuous (fun t : ℝ ↦ Real.sqrt (2 * t)) := by fun_prop
    simpa using h.continuousAt.continuousWithinAt.tendsto (x := (0 : ℝ)) (s := Ioi 0)
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    exact Real.sqrt_pos.mpr (by have ht' : 0 < t := ht; positivity)

private theorem tendsto_heatTail_numerator (z c X : ℝ) :
    Tendsto (fun t : ℝ ↦ X + 2 * z * t - c) (𝓝[>] 0) (𝓝 (X - c)) := by
  have h : Continuous (fun t : ℝ ↦ X + 2 * z * t - c) := by fun_prop
  simpa using h.continuousAt.continuousWithinAt.tendsto (x := (0 : ℝ)) (s := Ioi 0)

private theorem tendsto_heatTail_weight (z X : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp (z * X + z ^ 2 * t)) (𝓝[>] 0) (𝓝 (Real.exp (z * X))) := by
  have h : Continuous (fun t : ℝ ↦ Real.exp (z * X + z ^ 2 * t)) := by fun_prop
  simpa using h.continuousAt.continuousWithinAt.tendsto (x := (0 : ℝ)) (s := Ioi 0)

theorem tendsto_heatGaussianTail_of_lt (z : ℝ) {X c : ℝ} (h : X < c) :
    Tendsto (fun t ↦ heatGaussianTail z c t X) (𝓝[>] 0) (𝓝 0) := by
  have hi := tendsto_inv_nhdsGT_zero.comp tendsto_heatTail_sqrt
  have hq := (tendsto_heatTail_numerator z c X).neg_mul_atTop (sub_neg.mpr h) hi
  have hc := (tendsto_cdf_atBot (gaussianReal 0 1)).comp hq
  simpa [heatGaussianTail, normalCDF, div_eq_mul_inv, Function.comp_def] using
    (tendsto_heatTail_weight z X).mul hc

theorem tendsto_heatGaussianTail_of_gt (z : ℝ) {X c : ℝ} (h : c < X) :
    Tendsto (fun t ↦ heatGaussianTail z c t X) (𝓝[>] 0) (𝓝 (Real.exp (z * X))) := by
  have hi := tendsto_inv_nhdsGT_zero.comp tendsto_heatTail_sqrt
  have hq := (tendsto_heatTail_numerator z c X).pos_mul_atTop (sub_pos.mpr h) hi
  have hc := (tendsto_cdf_atTop (gaussianReal 0 1)).comp hq
  simpa [heatGaussianTail, normalCDF, div_eq_mul_inv, Function.comp_def] using
    (tendsto_heatTail_weight z X).mul hc

theorem tendsto_heatGaussianTail_at_cut (z c : ℝ) :
    Tendsto (fun t ↦ heatGaussianTail z c t c) (𝓝[>] 0) (𝓝 (Real.exp (z * c) * normalCDF 0)) := by
  have hq₀ := (tendsto_heatTail_sqrt.mono_right nhdsWithin_le_nhds).const_mul z
  have hq : Tendsto (fun t : ℝ ↦ (c + 2 * z * t - c) / Real.sqrt (2 * t)) (𝓝[>] 0) (𝓝 0) := by
    have hq₁ : Tendsto (fun t : ℝ ↦ z * Real.sqrt (2 * t)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hq₀
    apply hq₁.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht' : 0 < 2 * t := by have ht'' : 0 < t := ht; positivity
    apply (eq_div_iff (Real.sqrt_pos.mpr ht').ne').2
    rw [mul_assoc, ← pow_two, Real.sq_sqrt ht'.le]
    ring
  have hc := (hasDerivAt_normalCDF 0).continuousAt.tendsto.comp hq
  exact (tendsto_heatTail_weight z c).mul hc

end AmericanPut
