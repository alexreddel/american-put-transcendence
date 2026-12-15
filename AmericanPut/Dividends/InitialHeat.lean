import AmericanPut.Analysis.HeatGaussian
import AmericanPut.Analysis.ImproperAnalytic
import AmericanPut.Analysis.LaplaceAnalytic
import AmericanPut.Dividends.HeatSource
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Initial heat profile of the perpetual price gap -/

namespace AmericanPut.Dividends

open MeasureTheory ProbabilityTheory Set

/-- The stock price at a given normalized logarithmic coordinate. -/
noncomputable def stockAtHeatCoordinate (p : Parameters) (y : ℝ) : ℝ :=
  perpetualBoundary p * Real.exp (heatLengthScale p * y)

theorem stockAtHeatCoordinate_pos (p : Parameters) (y : ℝ) : 0 < stockAtHeatCoordinate p y :=
  mul_pos (perpetualBoundary_pos p) (Real.exp_pos _)

/-- The exercise source at the perpetual threshold, in scaled time. -/
noncomputable def initialHeatScale (p : Parameters) : ℝ :=
  (p.rate * p.strike - p.dividend * perpetualBoundary p) / heatTimeScale p

private theorem initialHeatScale_pos (p : Parameters) : 0 < initialHeatScale p :=
  div_pos (perpetualExerciseSource_pos p) (heatTimeScale_pos p)

/-- The perpetual price minus the expiry payoff, in heat coordinates. -/
noncomputable def initialHeatProfile (p : Parameters) (y : ℝ) : ℝ :=
  Real.exp (-heatDrift p * y) *
      (perpetualPut p (stockAtHeatCoordinate p y) - max (p.strike - stockAtHeatCoordinate p y) 0) /
    initialHeatScale p

noncomputable def initialHeatBound (p : Parameters) : ℝ :=
  (p.strike - perpetualBoundary p) / initialHeatScale p

theorem initialHeatBound_pos (p : Parameters) : 0 < initialHeatBound p :=
  div_pos (sub_pos.mpr (perpetualBoundary_lt_strike p)) (initialHeatScale_pos p)

private theorem perpetualPut_at_heatCoordinate (p : Parameters) {y : ℝ} (hy : 0 ≤ y) :
    perpetualPut p (stockAtHeatCoordinate p y) =
      (p.strike - perpetualBoundary p) *
        Real.exp ((heatLengthScale p * y) * (-perpetualExponent p)) := by
  rcases hy.eq_or_lt with hzero | hy
  · subst y
    simp [stockAtHeatCoordinate, perpetualPut]
  · have hstock : perpetualBoundary p < stockAtHeatCoordinate p y := by
      simpa only [mul_one, stockAtHeatCoordinate] using mul_lt_mul_of_pos_left
        (Real.one_lt_exp_iff.mpr (mul_pos (heatLengthScale_pos p) hy)) (perpetualBoundary_pos p)
    rw [perpetualPut, ite_eq_right (not_le.mpr hstock)]
    change (p.strike - perpetualBoundary p) *
        (stockAtHeatCoordinate p y / perpetualBoundary p) ^ (-perpetualExponent p) = _
    have hratio : stockAtHeatCoordinate p y / perpetualBoundary p =
        Real.exp (heatLengthScale p * y) := by
      rw [stockAtHeatCoordinate, mul_div_cancel_left₀ _ (perpetualBoundary_pos p).ne']
    rw [hratio, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]

theorem initialHeatProfile_eq (p : Parameters) {y : ℝ} (hy : 0 ≤ y) :
    initialHeatProfile p y = initialHeatBound p * Real.exp (-y) -
      Real.exp (-heatDrift p * y) * max (p.strike - stockAtHeatCoordinate p y) 0 /
        initialHeatScale p := by
  rw [initialHeatProfile, perpetualPut_at_heatCoordinate p hy, mul_sub, sub_div]
  congr 1
  have hexp : -heatDrift p * y + (heatLengthScale p * y) * (-perpetualExponent p) = -y := by
    calc
      _ = -(heatDrift p + heatLengthScale p * perpetualExponent p) * y := by ring
      _ = -y := by rw [heatLengthScale_mul_perpetualExponent]; ring
  rw [show Real.exp (-heatDrift p * y) * ((p.strike - perpetualBoundary p) *
        Real.exp ((heatLengthScale p * y) * (-perpetualExponent p))) =
      (p.strike - perpetualBoundary p) *
        (Real.exp (-heatDrift p * y) * Real.exp ((heatLengthScale p * y) * (-perpetualExponent p)))
      by ring, ← Real.exp_add, hexp, initialHeatBound, div_mul_eq_mul_div]

theorem payoff_le_perpetualPut (p : Parameters) {stock : ℝ} (hstock : 0 < stock) :
    max (p.strike - stock) 0 ≤ perpetualPut p stock := by
  have hboundary := perpetualBoundary_pos p
  have hstrike := perpetualBoundary_lt_strike p
  by_cases hexercise : stock ≤ perpetualBoundary p
  · rw [perpetualPut, ite_eq_left hexercise, max_eq_left (sub_nonneg.mpr (hexercise.trans hstrike.le))]
  · rw [perpetualPut, ite_eq_right hexercise]
    change max (p.strike - stock) 0 ≤
      (p.strike - perpetualBoundary p) * (stock / perpetualBoundary p) ^ (-perpetualExponent p)
    rw [Real.rpow_def_of_pos (div_pos hstock hboundary)]
    let u := Real.log (stock / perpetualBoundary p)
    change max (p.strike - stock) 0 ≤
      (p.strike - perpetualBoundary p) * Real.exp (u * -perpetualExponent p)
    have hstock_eq : perpetualBoundary p * Real.exp u = stock := by
      dsimp only [u]
      rw [Real.exp_log (div_pos hstock hboundary)]
      field_simp [hboundary.ne']
    have hjoin : (p.strike - perpetualBoundary p) * perpetualExponent p = perpetualBoundary p := by
      unfold perpetualBoundary
      field_simp [show 1 + perpetualExponent p ≠ 0 by positivity [perpetualExponent_pos p]]
      <;> ring
    apply max_le
    · have htail := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u * -perpetualExponent p))
          (sub_nonneg.mpr hstrike.le)
      have hspot := mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) hboundary.le
      nlinarith only [htail, hspot, hstock_eq, congrArg (fun s : ℝ ↦ s * u) hjoin]
    · exact mul_nonneg (sub_nonneg.mpr hstrike.le) (Real.exp_pos _).le

theorem initialHeatProfile_nonneg (p : Parameters) (y : ℝ) : 0 ≤ initialHeatProfile p y := by
  have hgap := sub_nonneg.mpr (payoff_le_perpetualPut p (stockAtHeatCoordinate_pos p y))
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le hgap) (initialHeatScale_pos p).le

theorem initialHeatProfile_le (p : Parameters) {y : ℝ} (hy : 0 ≤ y) :
    initialHeatProfile p y ≤ initialHeatBound p * Real.exp (-y) := by
  rw [initialHeatProfile_eq p hy]
  exact sub_le_self _ (div_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
    (initialHeatScale_pos p).le)

theorem continuousOn_initialHeatProfile (p : Parameters) :
    ContinuousOn (initialHeatProfile p) (Ici (0 : ℝ)) := by
  refine ContinuousOn.congr ?_ (fun y hy => initialHeatProfile_eq p hy)
  apply Continuous.continuousOn
  unfold stockAtHeatCoordinate
  fun_prop

/-- Above the strike the expiry payoff vanishes and the initial profile is a single exponential. -/
theorem initialHeatProfile_tail_eq (p : Parameters) {y : ℝ} (hy : heatSpot p p.strike ≤ y) :
    initialHeatProfile p y = initialHeatBound p * Real.exp (-y) := by
  have hy₀ := (heatSpot_pos p (perpetualBoundary_lt_strike p)).le.trans hy
  have hlog : Real.log (p.strike / perpetualBoundary p) ≤ heatLengthScale p * y := by
    have h := (div_le_iff₀ (heatLengthScale_pos p)).mp hy
    rwa [mul_comm y (heatLengthScale p)] at h
  have hstock := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) (perpetualBoundary_pos p).le
  rw [Real.exp_log (div_pos p.strike_pos (perpetualBoundary_pos p)),
    ← mul_div_assoc, mul_comm (perpetualBoundary p) p.strike,
    mul_div_cancel_right₀ _ (perpetualBoundary_pos p).ne'] at hstock
  change p.strike ≤ stockAtHeatCoordinate p y at hstock
  rw [initialHeatProfile_eq p hy₀, max_eq_right (sub_nonpos.mpr hstock), mul_zero, zero_div, sub_zero]

/-- The first moment of the initial tail above a nonnegative wall is positive. -/
theorem initialHeatProfile_tail_firstMoment_pos (p : Parameters) {U : ℝ} (hU : 0 ≤ U) :
    0 < ∫ y in Ioi U, (y - U) * initialHeatProfile p y := by
  let f := fun y : ℝ ↦ (y - U) * initialHeatProfile p y
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioi U)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact (continuous_id.sub continuous_const).continuousOn.mul
      ((continuousOn_initialHeatProfile p).mono (fun y hy ↦ hU.trans (le_of_lt hy)))
  have hγ : IntegrableOn (fun y : ℝ ↦ initialHeatBound p * (y * Real.exp (-y))) (Ioi U) := by
    have h : IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y)) (Ioi 0) := by
      simpa only [Real.rpow_one, neg_one_mul] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1)
          (by norm_num) zero_lt_one (b := 1) zero_lt_one
    apply IntegrableOn.mono_set _ (Ioi_subset_Ioi hU)
    exact h.const_mul _
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi U)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    exact mul_nonneg (sub_nonneg.mpr (le_of_lt hy)) (initialHeatProfile_nonneg p y)
  have hf : Integrable f (volume.restrict (Ioi U)) := by
    refine hγ.mono' hmeas ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    have hy₀ := hU.trans (mem_Ioi.mp hy).le
    have hsub := sub_nonneg.mpr (mem_Ioi.mp hy).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsub (initialHeatProfile_nonneg p y))]
    calc
      f y ≤ (y - U) * (initialHeatBound p * Real.exp (-y)) :=
        mul_le_mul_of_nonneg_left (initialHeatProfile_le p hy₀) hsub
      _ ≤ y * (initialHeatBound p * Real.exp (-y)) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ hU)
          (mul_nonneg (initialHeatBound_pos p).le (Real.exp_pos _).le)
      _ = _ := by ring
  rw [integral_pos_iff_support_of_nonneg_ae hnonneg hf]
  let L := max U (heatSpot p p.strike)
  have hsubset : Ioi L ⊆ Function.support f := by
    intro y hy
    have htail : heatSpot p p.strike ≤ y := (le_max_right _ _).trans (le_of_lt hy)
    have huy : U < y := (le_max_left _ _).trans_lt hy
    exact (mul_pos (sub_pos.mpr huy)
      (by rw [initialHeatProfile_tail_eq p htail]; exact mul_pos (initialHeatBound_pos p) (Real.exp_pos _))).ne'
  have hmeasure : volume.restrict (Ioi U) (Ioi L) = ⊤ := by
    rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi (le_max_left _ _)),
      Real.volume_Ioi]
  exact lt_of_lt_of_le (by simp [hmeasure]) (measure_mono hsubset)

private theorem integrable_heatGaussian_firstMoment {t : ℝ} (ht : 0 < t) (z : ℝ) :
    Integrable (fun y ↦ y * heatGaussian t (y - z)) := by
  apply ((integrable_exp_mul_heatGaussian ht 1 z).add (integrable_exp_mul_heatGaussian ht (-1) z)).mono'
    (by unfold heatGaussian; fun_prop)
  filter_upwards with y
  rw [norm_mul, Real.norm_eq_abs y, Real.norm_of_nonneg (heatGaussian_nonneg _ _)]
  change |y| * heatGaussian t (y - z) ≤
    Real.exp (1 * y) * heatGaussian t (y - z) + Real.exp (-1 * y) * heatGaussian t (y - z)
  rw [← add_mul, one_mul, neg_one_mul]
  apply mul_le_mul_of_nonneg_right _ (heatGaussian_nonneg _ _)
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
    linarith [Real.add_one_le_exp y, Real.exp_pos (-y)]
  · rw [abs_of_nonpos h]
    linarith [Real.add_one_le_exp (-y), Real.exp_pos y]

/-- Reflecting the heat kernel at zero preserves its first moment on the positive half-line. -/
theorem integral_dirichletHeat_firstMoment {t : ℝ} (ht : 0 < t) (z : ℝ) :
    (∫ y in Ioi (0 : ℝ), y * (heatGaussian t (y - z) - heatGaussian t (y + z))) = z := by
  let f := fun y : ℝ ↦ y * heatGaussian t (y - z)
  let g := fun y : ℝ ↦ y * heatGaussian t (y + z)
  have hf : Integrable f := integrable_heatGaussian_firstMoment ht z
  have hg : Integrable g := by
    simpa only [g, sub_neg_eq_add] using integrable_heatGaussian_firstMoment ht (-z)
  have hneg (y : ℝ) : f (-y) = -g y := by
    dsimp only [f, g]
    rw [show -y - z = -(y + z) by ring, heatGaussian_neg, neg_mul]
  have hrefl : (∫ y in Iic (0 : ℝ), f y) = -(∫ y in Ioi (0 : ℝ), g y) := by
    rw [← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
    simp only [hneg, integral_neg]
  have hfull : (∫ y : ℝ, f y) = z := by
    have hv : Real.toNNReal (2 * t) ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
    rw [← integral_id_gaussianReal (μ := z) (v := Real.toNNReal (2 * t)),
      integral_gaussianReal_eq_integral_smul hv]
    simp only [f, heatGaussian_eq_gaussianPDFReal ht.le, smul_eq_mul, mul_comm]
  calc
    _ = (∫ y in Ioi (0 : ℝ), f y) - ∫ y in Ioi (0 : ℝ), g y := by
      simp only [mul_sub, integral_sub hf.integrableOn hg.integrableOn, f, g]
    _ = _ := by
      rw [sub_eq_add_neg, ← hrefl, ← compl_Ioi, integral_add_compl measurableSet_Ioi hf, hfull]

/-- A candidate price equal to the payoff at expiry has the stated initial gap profile. -/
theorem initialHeatProfile_eq_heatPriceGap_zero (p : Parameters) (V : ℝ → ℝ → ℝ)
    (hV : ∀ stock > 0, V stock 0 = max (p.strike - stock) 0) (y : ℝ) :
    initialHeatProfile p y = heatPriceGap p V (stockAtHeatCoordinate p y) 0 := by
  have hspot : heatSpot p (stockAtHeatCoordinate p y) = y := by
    rw [heatSpot, stockAtHeatCoordinate, mul_div_cancel_left₀ _ (perpetualBoundary_pos p).ne',
      Real.log_exp, mul_div_cancel_left₀ _ (heatLengthScale_pos p).ne']
  rw [initialHeatProfile, heatPriceGap, Real.exp_zero, one_mul, mul_zero, heatPriceFactor, hspot,
    hV _ (stockAtHeatCoordinate_pos p y)]
  unfold initialHeatScale
  ring

private noncomputable def initialHeatLaplaceIntegrand (p : Parameters) (z : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (-z * (y : ℂ)) * (initialHeatProfile p y : ℂ)

/-- The Laplace transform of the initial heat profile on the positive half-line. -/
noncomputable def initialHeatTransform (p : Parameters) (z : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), initialHeatLaplaceIntegrand p z y

private theorem norm_initialHeatLaplaceIntegrand_le (p : Parameters) (z : ℂ) {y : ℝ} (hy : 0 ≤ y) :
    ‖initialHeatLaplaceIntegrand p z y‖ ≤ initialHeatBound p * Real.exp (-(z.re + 1) * y) := by
  simp only [initialHeatLaplaceIntegrand, norm_mul, Complex.norm_exp, Complex.mul_re,
    Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (initialHeatProfile_nonneg p y)]
  calc
    _ ≤ Real.exp (-z.re * y) * (initialHeatBound p * Real.exp (-y)) :=
      mul_le_mul_of_nonneg_left (initialHeatProfile_le p hy) (Real.exp_pos _).le
    _ = initialHeatBound p * Real.exp (-(z.re + 1) * y) := by
      rw [show -(z.re + 1) * y = -z.re * y + -y by ring, Real.exp_add]
      ring

/-- Exponential decay of the initial profile gives a holomorphic transform on
the half-plane where the real part of the transform parameter exceeds −1. -/
theorem analyticOnNhd_initialHeatTransform (p : Parameters) :
    AnalyticOnNhd ℂ (initialHeatTransform p) {z | -1 < z.re} := by
  let U := {z : ℂ | -1 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  apply analyticOnNhd_integral_Ioi_of_local_bound (F := initialHeatLaplaceIntegrand p) hU
  · have hprofile : ContinuousOn (fun w : ℂ × ℝ => initialHeatProfile p w.2) (U ×ˢ Ici 0) :=
      (continuousOn_initialHeatProfile p).comp continuous_snd.continuousOn (fun _ hw => hw.2)
    change ContinuousOn (fun w : ℂ × ℝ => Complex.exp (-w.1 * (w.2 : ℂ)) *
      (initialHeatProfile p w.2 : ℂ)) (U ×ˢ Ici 0)
    exact (show Continuous (fun w : ℂ × ℝ => Complex.exp (-w.1 * (w.2 : ℂ))) by
      fun_prop).continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hprofile)
  · intro y hy z hz
    unfold initialHeatLaplaceIntegrand
    fun_prop
  · intro Q hQU hQ
    by_cases hn : Q.Nonempty
    · obtain ⟨z₀, hz₀, hminimum⟩ := hQ.exists_isMinOn hn
        (f := fun z : ℂ => z.re + 1) (by fun_prop)
      let δ := z₀.re + 1
      have hδ : 0 < δ := by
        have h : -1 < z₀.re := hQU hz₀
        dsimp only [δ]
        linarith
      refine ⟨fun y => initialHeatBound p * Real.exp (-δ * y),
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).const_mul (initialHeatBound p), ?_⟩
      intro z hz y hy
      have hlower : δ ≤ z.re + 1 := hminimum hz
      exact (norm_initialHeatLaplaceIntegrand_le p z hy.le).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlower) hy.le))
          (initialHeatBound_pos p).le)
    · exact ⟨0, integrable_zero _ _ _, fun z hz => (hn ⟨z, hz⟩).elim⟩

/-- The initial transform is uniformly bounded on the closed right half-plane. -/
theorem norm_initialHeatTransform_le (p : Parameters) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖initialHeatTransform p z‖ ≤ initialHeatBound p := by
  have hi := (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul (initialHeatBound p)
  calc
    _ ≤ ∫ y in Ioi (0 : ℝ), initialHeatBound p * Real.exp (-1 * y) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with y hy
      apply (norm_initialHeatLaplaceIntegrand_le p z hy.le).trans
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hz hy.le]))
        (initialHeatBound_pos p).le
    _ = _ := by rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0)]; norm_num

/-- The initial contribution to the odd square-root coefficient is its first moment. -/
theorem deriv_initialHeatTransform_zero (p : Parameters) :
    deriv (initialHeatTransform p) 0 =
      -((∫ y in Ioi (0 : ℝ), y * initialHeatProfile p y : ℝ) : ℂ) := by
  let f (y : ℝ) := (initialHeatProfile p (max y 0) : ℂ)
  have hf : Measurable f := by
    have hc : Continuous (fun y : ℝ ↦ initialHeatProfile p (max y 0)) :=
      (continuousOn_initialHeatProfile p).comp_continuous
        (continuous_id.max continuous_const) (fun y ↦ le_max_right y 0)
    exact (Complex.continuous_ofReal.comp hc).measurable
  have hbound (y : ℝ) (hy : 0 < y) : ‖f y‖ ≤ initialHeatBound p * Real.exp (-1 * y) := by
    simp only [f, max_eq_left hy.le, Complex.norm_real, Real.norm_of_nonneg
      (initialHeatProfile_nonneg p y), neg_one_mul]
    exact initialHeatProfile_le p hy.le
  have hLaplace : initialHeatTransform p = oneSidedLaplace f := by
    funext z
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp [initialHeatLaplaceIntegrand, f, max_eq_left (mem_Ioi.mp hy).le]
  have hD := (hasDerivAt_oneSidedLaplace hf (initialHeatBound_pos p).le hbound
    (s := 0) (by norm_num)).deriv
  rw [hLaplace, hD, ← integral_complex_ofReal, ← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp [f, max_eq_left (mem_Ioi.mp hy).le]

theorem neg_deriv_initialHeatTransform_zero_re_pos (p : Parameters) :
    0 < (-deriv (initialHeatTransform p) 0).re := by
  simpa only [deriv_initialHeatTransform_zero, neg_neg, Complex.ofReal_re, sub_zero] using
    initialHeatProfile_tail_firstMoment_pos p le_rfl

end AmericanPut.Dividends
