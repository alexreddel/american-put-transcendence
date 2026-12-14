import AmericanPut.Analysis.RealDirichletKernel
import AmericanPut.Analysis.StefanPotential
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial reflection of the Gaussian layer evolution

Subtracting whole-line evaluations at opposite spatial points recovers
the Dirichlet heat operator for a layer supported on the positive side.
-/

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory Set

private theorem reflected_integral_of_zero_extension (w : DirichletProfile) {V : ℝ → ℝ}
    (hneg : ∀ x < 0, V x = 0) (hpos : ∀ x ≥ 0, w.val.1 x = (V x : ℂ))
    {L R : ℝ → ℝ} (hL : Integrable L) (hR : Integrable R) :
    (((∫ x, L x * V x) - ∫ x, R x * V x : ℝ) : ℂ) =
      ∫ x in Ioi (0 : ℝ), ((L x - R x : ℝ) : ℂ) * w.val.1 x := by
  have hV₀ : V 0 = 0 := Complex.ofReal_eq_zero.mp ((hpos 0 le_rfl).symm.trans w.value_zero)
  have hV : V = fun x ↦ (w.val.1 (max x 0)).re := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx, hpos x hx, Complex.ofReal_re]
    · have hlt := lt_of_not_ge hx
      rw [hneg x hlt, max_eq_right hlt.le, w.value_zero, Complex.zero_re]
  have hVc : Continuous V := by
    rw [hV]
    exact Complex.continuous_re.comp (w.val.1.continuous.comp (continuous_id.max continuous_const))
  have hVb (x : ℝ) : ‖V x‖ ≤ ‖w.val.1‖ := by
    rw [hV, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (w.val.1.norm_coe_le_norm _)
  have hi (f : ℝ → ℝ) (hf : Integrable f) : Integrable (fun x ↦ f x * V x) := by
    refine (hf.norm.mul_const ‖w.val.1‖).mono'
      (hf.aestronglyMeasurable.mul hVc.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hVb x) (norm_nonneg _)
  rw [← integral_sub (hi L hL) (hi R hR)]
  have hcast : (∫ x, ((L x * V x - R x * V x : ℝ) : ℂ)) =
      ((∫ x, L x * V x - R x * V x : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm ((hi L hL).sub (hi R hR))
  rw [← hcast, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  change ((L x * V x - R x * V x : ℝ) : ℂ) = (Ioi (0 : ℝ)).indicator
    (fun z ↦ ((L z - R z : ℝ) : ℂ) * w.val.1 z) x
  by_cases hx : 0 < x
  · rw [indicator_of_mem hx, hpos x hx.le, ← ofReal_mul, sub_mul]
  · have hz : V x = 0 := by
      rcases (le_of_not_gt hx).lt_or_eq with hlt | rfl
      · exact hneg x hlt
      · exact hV₀
    rw [indicator_of_notMem hx, hz, mul_zero, mul_zero, sub_self, ofReal_zero]

private theorem integrable_heatGaussian_unshifted {h : ℝ} (hh : 0 < h) :
    Integrable (heatGaussian h) := by
  simpa only [zero_mul, Real.exp_zero, one_mul, sub_zero] using integrable_exp_mul_heatGaussian hh 0 0

private theorem integrable_deriv_heatGaussian {h : ℝ} (hh : 0 < h) :
    Integrable (deriv (heatGaussian h)) := by
  let A := (Real.sqrt (4 * Real.pi * h))⁻¹
  let b := 1 / (4 * h)
  have hb : 0 < b := by positivity
  have he : deriv (heatGaussian h) = fun x ↦ (-(A / (2 * h))) * (x * Real.exp (-b * x ^ 2)) := by
    funext x
    rw [(hasDerivAt_heatGaussian_space h x).deriv]
    unfold heatGaussian A b
    rw [show -(x ^ 2) / (4 * h) = -(1 / (4 * h)) * x ^ 2 by ring]
    ring
  rw [he]
  exact (integrable_mul_exp_neg_mul_sq hb).const_mul _

private theorem deriv_heatGaussian_neg (h x : ℝ) :
    deriv (heatGaussian h) (-x) = -deriv (heatGaussian h) x := by
  simp only [(hasDerivAt_heatGaussian_space h _).deriv, heatGaussian_neg, neg_div, neg_neg, neg_mul]

/-- The reflected whole-line heat evolution of a zero-extended value
agrees with Dirichlet heat evolution on the half-line. -/
theorem dirichletHeat_real_value_of_zero_extension {h : ℝ} (hh : 0 < h) (w : DirichletProfile)
    (V : ℝ → ℝ) (hneg : ∀ x < 0, V x = 0) (hpos : ∀ x ≥ 0, w.val.1 x = (V x : ℂ)) (y : ℝ) :
    (dirichletHeat (h : ℂ) (dirichletValue w)).val.1 y =
      (((∫ x, heatGaussian h (y - x) * V x) - ∫ x, heatGaussian h (-y - x) * V x : ℝ) : ℂ) := by
  rw [dirichletHeat_real_value hh, reflected_integral_of_zero_extension w hneg hpos
    ((integrable_heatGaussian_unshifted hh).comp_sub_left y)
    ((integrable_heatGaussian_unshifted hh).comp_sub_left (-y))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx₀ : 0 ≤ x := (show 0 < x from hx).le
  simp only [realDirichletKernel, halfLineExtension, max_eq_left hx₀, dirichletValue_apply,
    show -y - x = -(y + x) by ring, heatGaussian_neg]

/-- The reflected whole-line forcing agrees with the Dirichlet heat
evolution of the drift and killing terms of the profile. -/
theorem dirichletHeat_real_forcing_of_zero_extension {h : ℝ} (hh : 0 < h) (w : DirichletProfile)
    (V : ℝ → ℝ) (hneg : ∀ x < 0, V x = 0) (hpos : ∀ x ≥ 0, w.val.1 x = (V x : ℂ)) (k d y : ℝ) :
    (dirichletHeat (h : ℂ) ((d : ℂ) • dirichletDerivative w - (k : ℂ) • dirichletValue w)).val.1 y =
      (((∫ x, (d * deriv (heatGaussian h) (y - x) - k * heatGaussian h (y - x)) * V x) -
        ∫ x, (d * deriv (heatGaussian h) (-y - x) - k * heatGaussian h (-y - x)) * V x : ℝ) : ℂ) := by
  have hF (z : ℝ) : Integrable (fun x ↦ d * deriv (heatGaussian h) (z - x) - k * heatGaussian h (z - x)) :=
    (((integrable_deriv_heatGaussian hh).comp_sub_left z).const_mul d).sub
      (((integrable_heatGaussian_unshifted hh).comp_sub_left z).const_mul k)
  rw [dirichletHeat_real_forcing_value hh, reflected_integral_of_zero_extension w hneg hpos (hF y) (hF (-y))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp only [realDirichletKernel, show -y - x = -(y + x) by ring,
    deriv_heatGaussian_neg, heatGaussian_neg, ofReal_sub, ofReal_add, ofReal_mul, ofReal_neg]
  ring

private theorem integral_norm_deriv_heatGaussian_le {h : ℝ} (hh : 0 < h) :
    (∫ x, ‖deriv (heatGaussian h) x‖) ≤ 4 * (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt h)⁻¹ := by
  have hz : (h : ℂ) ∈ timeSector (h + 1) :=
    ⟨by simpa using hh, by simp [norm_real, Real.norm_eq_abs, abs_of_pos hh]⟩
  have he (x : ℝ) : complexHeatGaussianDx (h : ℂ) x = ((deriv (heatGaussian h) x : ℝ) : ℂ) := by
    rw [complexHeatGaussianDx, complexHeatGaussian_ofReal hh, (hasDerivAt_heatGaussian_space h x).deriv]
    push_cast
    ring
  simpa only [he, norm_real, Real.norm_eq_abs, abs_of_pos hh] using
    integral_norm_complexHeatGaussianDx_le hz

set_option maxHeartbeats 800000 in
/-- With bounded drift and bounded layer values on a compact time interval,
each whole-line forcing integral is time integrable. The L¹ norm of the
Gaussian derivative gives the integrable inverse-square-root bound. -/
theorem intervalIntegrable_wholeLine_heatForcing {V : ℝ → ℝ → ℝ} {d : ℝ → ℝ}
    (hVm : Measurable (Function.uncurry V)) (hdm : Measurable d) {s T k M D : ℝ}
    (hsT : s ≤ T) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hV : ∀ u ∈ Icc s T, ∀ x, |V u x| ≤ M) (hd : ∀ u ∈ Icc s T, |d u| ≤ D) (y : ℝ) :
    IntervalIntegrable (fun u ↦ ∫ x, (d u * deriv (heatGaussian (T - u)) (y - x) -
      k * heatGaussian (T - u) (y - x)) * V u x) volume s T := by
  let F := fun u x : ℝ ↦ (d u * deriv (heatGaussian (T - u)) (y - x) -
    k * heatGaussian (T - u) (y - x)) * V u x
  let C := 4 * (Real.sqrt (4 * Real.pi))⁻¹
  let J := fun u : ℝ ↦ (D * C * (Real.sqrt (T - u))⁻¹ + |k|) * M
  have hJ : IntervalIntegrable J volume s T := by
    have hi := ((intervalIntegrable_inv_sqrt_of_nonneg (sub_nonneg.mpr hsT)).comp_sub_left T).symm
    rw [sub_sub_cancel, sub_zero] at hi
    exact (((hi.const_mul (D * C)).add intervalIntegrable_const).mul_const M)
  have hFm : Measurable (Function.uncurry F) := by
    have hg : Measurable (fun p : ℝ × ℝ ↦ heatGaussian (T - p.1) (y - p.2)) := by
      unfold heatGaussian
      fun_prop
    have hgd : Measurable (fun p : ℝ × ℝ ↦ deriv (heatGaussian (T - p.1)) (y - p.2)) := by
      simp only [(hasDerivAt_heatGaussian_space _ _).deriv]
      exact (measurable_const.sub measurable_snd).div
        (measurable_const.mul (measurable_const.sub measurable_fst)) |>.neg |>.mul hg
    exact (((hdm.comp measurable_fst).mul hgd).sub (measurable_const.mul hg)).mul hVm
  change IntervalIntegrable (fun u ↦ ∫ x, F u x) volume s T
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hsT]
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hsT).mp hJ).mono'
    hFm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu' : u ∈ Icc s T := ⟨hu.1.le, hu.2.le⟩
  let h := T - u
  have hh : 0 < h := sub_pos.mpr hu.2
  have hG₀ := (integrable_heatGaussian_unshifted hh).comp_sub_left y
  have hG₁ := (integrable_deriv_heatGaussian hh).norm.comp_sub_left y
  have hL (x : ℝ) : ‖d u * deriv (heatGaussian h) (y - x) - k * heatGaussian h (y - x)‖ ≤
      D * ‖deriv (heatGaussian h) (y - x)‖ + |k| * heatGaussian h (y - x) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs (d u), Real.norm_eq_abs k,
      Real.norm_of_nonneg (heatGaussian_nonneg _ _)]
    exact add_le_add (mul_le_mul_of_nonneg_right (hd u hu')
      (norm_nonneg (deriv (heatGaussian h) (y - x)))) le_rfl
  calc
    _ ≤ ∫ x, (D * ‖deriv (heatGaussian h) (y - x)‖ + |k| * heatGaussian h (y - x)) * M := by
      refine norm_integral_le_of_norm_le (f := F u)
        (((hG₁.const_mul D).add (hG₀.const_mul |k|)).mul_const M)
        (Eventually.of_forall fun x ↦ ?_)
      change ‖(d u * deriv (heatGaussian h) (y - x) - k * heatGaussian h (y - x)) * V u x‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs (V u x)]
      exact mul_le_mul (hL x) (hV u hu' x) (abs_nonneg _) (le_trans (norm_nonneg _) (hL x))
    _ = (D * (∫ x, ‖deriv (heatGaussian h) x‖) + |k|) * M := by
      have hMass : (∫ x, heatGaussian h x) = 1 := by
        simpa only [sub_zero] using integral_heatGaussian hh 0
      rw [integral_mul_const, integral_add (hG₁.const_mul D) (hG₀.const_mul |k|), integral_const_mul,
        integral_const_mul, integral_sub_left_eq_self (fun x ↦ ‖deriv (heatGaussian h) x‖) volume y,
        integral_sub_left_eq_self (heatGaussian h) volume y, hMass, mul_one]
    _ ≤ _ := by
      have hb := mul_le_mul_of_nonneg_right
        (add_le_add_left (mul_le_mul_of_nonneg_left (integral_norm_deriv_heatGaussian_le hh) hD) |k|) hM
      simpa only [J, C, h, mul_assoc] using hb

end AmericanPut.Analysis
