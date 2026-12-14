import AmericanPut.Analysis.HeatGaussianTail
import AmericanPut.Analysis.ImproperAnalytic

/-!
# Complex continuation of the normal distribution function

The Gaussian integral along a translated horizontal ray continues the real
normal CDF and is bounded in the negative-real cone used at the endpoint
of the exercise-premium integral.
-/

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory ProbabilityTheory Set

/-- The Gaussian integral along the horizontal ray ending at `z`. -/
noncomputable def complexNormalCDF (z : ℂ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) * ∫ y in Ioi (0 : ℝ),
    Complex.exp (-((y : ℂ) - z) ^ 2 / 2)

theorem analyticOnNhd_complexNormalCDF : AnalyticOnNhd ℂ complexNormalCDF univ := by
  let F (z : ℂ) (y : ℝ) := Complex.exp (-((y : ℂ) - z) ^ 2 / 2)
  have hF : AnalyticOnNhd ℂ (fun z ↦ ∫ y in Ioi (0 : ℝ), F z y) univ := by
    apply analyticOnNhd_integral_Ioi_of_local_bound isOpen_univ
    · apply Continuous.continuousOn
      dsimp [Function.uncurry, F]
      fun_prop
    · intro y _ z _
      dsimp [F]
      fun_prop
    · intro K _ hK
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
      let g := fun y : ℝ ↦ Real.exp (M ^ 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2)
      have hg : Integrable g :=
        (integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).const_mul _
      refine ⟨g, hg.integrableOn, fun z hz y _ ↦ ?_⟩
      have hzM : ‖z‖ ≤ M := hM z hz
      have hre : |z.re| ≤ M := (abs_re_le_norm z).trans hzM
      have him : |z.im| ≤ M := (abs_im_le_norm z).trans hzM
      have hre₂ : z.re ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs z.re]
        exact pow_le_pow_left₀ (abs_nonneg _) hre 2
      have him₂ : z.im ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs z.im]
        exact pow_le_pow_left₀ (abs_nonneg _) him 2
      dsimp [F, g]
      rw [norm_exp, ← Real.exp_add, Real.exp_le_exp]
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast]
      simp only [div_re, neg_re, pow_two, mul_re, ofReal_re, ofReal_im, sub_re, sub_im,
        mul_zero, normSq_ofReal]
      nlinarith [sq_nonneg (y - 2 * z.re)]
  intro z hz
  exact analyticAt_const.mul (hF z hz)

theorem analyticAt_complexNormalCDF (z : ℂ) : AnalyticAt ℂ complexNormalCDF z :=
  analyticOnNhd_complexNormalCDF z (mem_univ _)

@[simp] theorem complexNormalCDF_ofReal (x : ℝ) :
    complexNormalCDF (x : ℂ) = (normalCDF x : ℂ) := by
  let f := gaussianPDFReal 0 1
  let e : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans (Homeomorph.addRight x)
  have hpres : MeasurePreserving e :=
    (measurePreserving_add_right volume x).comp (Measure.measurePreserving_neg volume)
  have hpre : e ⁻¹' Iio x = Ioi 0 := by
    ext y
    change -y + x < x ↔ 0 < y
    constructor <;> intro h <;> linarith
  have htrans := hpres.setIntegral_preimage_emb e.isClosedEmbedding.measurableEmbedding f (Iio x)
  rw [hpre] at htrans
  have hind : (∫ y in Ioi (0 : ℝ), f (e y)) = normalCDF x := by
    rw [htrans, ← integral_Iic_eq_integral_Iio, normalCDF_eq_integral]
  rw [complexNormalCDF, ← hind, ← integral_complex_ofReal, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  have hey : e y = -y + x := rfl
  simp only [f, gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one, hey]
  push_cast
  congr 2; ring

/-- The complex CDF is uniformly bounded when the real part is negative
and dominates the imaginary part in absolute value. -/
theorem norm_complexNormalCDF_le {z : ℂ} (hre : z.re ≤ 0) (him : z.im ^ 2 ≤ z.re ^ 2) :
    ‖complexNormalCDF z‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ y in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
  have hg := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).integrableOn
    (s := Ioi (0 : ℝ))
  rw [complexNormalCDF, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply norm_integral_le_of_norm_le hg
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_exp, Real.exp_le_exp]
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast]
  simp only [div_re, neg_re, pow_two, mul_re, ofReal_re, ofReal_im, sub_re, sub_im,
    mul_zero, normSq_ofReal]
  exact (by nlinarith [mul_nonneg (show 0 ≤ y from hy.le) (neg_nonneg.mpr hre)])

end AmericanPut.Analysis
