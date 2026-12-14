import AmericanPut.Analysis.StefanGaussian
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Differentiating the Gaussian potential along a moving boundary

At each strictly positive spatial distance from the boundary a common
integrable bound controls a whole spatial neighborhood. This justifies
differentiating the near-time part of the potential in Section 2.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Interval Topology

theorem intervalIntegrable_inv_sqrt_of_nonneg {δ : ℝ} (hδ : 0 ≤ δ) :
    IntervalIntegrable (fun h : ℝ ↦ (Real.sqrt h)⁻¹) volume 0 δ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ]
  apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ).mp
    (intervalIntegral.intervalIntegrable_rpow' (r := - (1 / 2 : ℝ)) (by norm_num))).congr_fun
  · intro h hh
    change h ^ (-(1 / 2 : ℝ)) = (Real.sqrt h)⁻¹
    rw [Real.rpow_neg hh.1.le, Real.sqrt_eq_rpow]
  · exact measurableSet_Ioc

theorem integral_inv_sqrt_of_nonneg {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ h : ℝ in (0 : ℝ)..δ, (Real.sqrt h)⁻¹) = 2 * Real.sqrt δ := by
  have he : (∫ h : ℝ in (0 : ℝ)..δ, (Real.sqrt h)⁻¹) =
      ∫ h : ℝ in (0 : ℝ)..δ, h ^ (-(1 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_of_le hδ, intervalIntegral.integral_of_le hδ]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro h hh
    change (Real.sqrt h)⁻¹ = h ^ (-(1 / 2 : ℝ))
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hh.1.le]
  rw [he, integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ))),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
    sub_zero, ← Real.sqrt_eq_rpow]
  ring

private theorem gaussianTimeWeight_le_mul {x y A h : ℝ} (hh : 0 < h)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ A * y) :
    gaussianTimeWeight x h ≤ A * gaussianTimeWeight y h := by
  have hh' : 0 < 2 * h := by positivity
  have hG : heatGaussian h x ≤ heatGaussian h y := by
    unfold heatGaussian
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hxy := mul_le_mul hyx hyx hy (hy.trans hyx)
    nlinarith only [hxy]
  unfold gaussianTimeWeight
  calc
    _ ≤ (A * y / (2 * h)) * heatGaussian h y :=
      mul_le_mul (div_le_div_of_nonneg_right hx hh'.le) hG (heatGaussian_nonneg _ _)
        (div_nonneg ((hy.trans hyx).trans hx) hh'.le)
    _ = _ := by ring

/-- The signed Gaussian contribution at distance `y` from the current
boundary. The displacement and velocity depend on elapsed time. -/
noncomputable def stefanSource (k : ℝ) (d g : ℝ → ℝ) (y h : ℝ) : ℝ :=
  stefanGaussian k h (y + d h) * g h

theorem measurable_stefanSource {k : ℝ} {d g : ℝ → ℝ} (hd : Measurable d)
    (hg : Measurable g) (y : ℝ) : Measurable (stefanSource k d g y) := by
  unfold stefanSource stefanGaussian heatGaussian
  fun_prop

theorem hasDerivAt_stefanSource (k : ℝ) (d g : ℝ → ℝ) (y h : ℝ) :
    HasDerivAt (fun q ↦ stefanSource k d g q h)
      (-((y + d h + (k - 1) * h) / (2 * h)) * stefanSource k d g y h) y := by
  have htrans : HasDerivAt (fun q : ℝ ↦ q + d h) 1 y := (hasDerivAt_id y).add_const (d h)
  have hd := (hasDerivAt_stefanGaussian_space k h (y + d h)).comp y htrans
  change HasDerivAt (fun q ↦ stefanGaussian k h (q + d h))
      ((-((y + d h + (k - 1) * h) / (2 * h)) * stefanGaussian k h (y + d h)) * 1) y at hd
  rw [mul_one] at hd
  simpa only [stefanSource, mul_assoc] using hd.mul_const (g h)

theorem norm_stefanSource_le_sqrt {k M : ℝ} {d g : ℝ → ℝ} {h : ℝ} (y : ℝ)
    (hk : 0 ≤ k) (hh : 0 < h) (hg : |g h| ≤ M) :
    |stefanSource k d g y h| ≤ ((Real.sqrt (4 * Real.pi))⁻¹ * M) * (Real.sqrt h)⁻¹ := by
  rw [stefanSource, abs_mul, abs_of_nonneg (stefanGaussian_nonneg _ _ _)]
  refine (mul_le_mul (stefanGaussian_le_of_time_le (y + d h) hk hh le_rfl) hg
    (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem intervalIntegrable_stefanSource_near {k M δ y : ℝ} {d g : ℝ → ℝ} (hk : 0 ≤ k)
    (hδ : 0 ≤ δ) (hdm : Measurable d) (hgm : Measurable g)
    (hG : ∀ h ∈ Ioc 0 δ, |g h| ≤ M) :
    IntervalIntegrable (stefanSource k d g y) volume 0 δ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ]
  apply ((intervalIntegrable_inv_sqrt_of_nonneg hδ).const_mul
    ((Real.sqrt (4 * Real.pi))⁻¹ * M)).1.mono'
    (measurable_stefanSource hdm hgm y).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
  exact (Real.norm_eq_abs _).trans_le (norm_stefanSource_le_sqrt y hk hh.1 (hG h hh))

theorem intervalIntegrable_stefanSource_far {k δ s y : ℝ} {d g : ℝ → ℝ} (hk : 0 ≤ k)
    (hδ : 0 < δ) (hδs : δ ≤ s) (hdm : Measurable d) (hgm : Measurable g)
    (hgi : IntervalIntegrable (fun h ↦ |g h|) volume δ s) :
    IntervalIntegrable (stefanSource k d g y) volume δ s := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδs]
  apply (hgi.const_mul ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt δ)⁻¹)).1.mono'
    (measurable_stefanSource hdm hgm y).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
  rw [Real.norm_eq_abs, stefanSource, abs_mul, abs_of_nonneg (stefanGaussian_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_right (stefanGaussian_le_of_time_le (y + d h) hk hδ hh.1.le) (abs_nonneg _)

/-- The near-time source potential is differentiable under the integral. -/
theorem hasDerivAt_stefanSource_integral_near {k B M δ y : ℝ} {d g : ℝ → ℝ}
    (hk : 0 ≤ k) (hB : 0 ≤ B) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hy : 0 < y)
    (hdm : Measurable d) (hgm : Measurable g)
    (hD : ∀ h ∈ Ioc 0 δ, |d h + (k - 1) * h| ≤ B * h)
    (hG : ∀ h ∈ Ioc 0 δ, |g h| ≤ M) :
    IntervalIntegrable
      (fun h ↦ -((y + d h + (k - 1) * h) / (2 * h)) * stefanSource k d g y h) volume 0 δ ∧
    HasDerivAt (fun x ↦ ∫ h in (0 : ℝ)..δ, stefanSource k d g x h)
      (∫ h in (0 : ℝ)..δ, -((y + d h + (k - 1) * h) / (2 * h)) * stefanSource k d g y h) y := by
  let F' (x h : ℝ) := -((x + d h + (k - 1) * h) / (2 * h)) * stefanSource k d g x h
  let x₀ : ℝ := (y / 2) / Real.sqrt 2
  let D₁ : ℝ := M * Real.exp (B ^ 2 / 4) * (3 * Real.sqrt 2)
  let D₂ : ℝ := M * Real.exp (B ^ 2 / 4) * (B / (2 * Real.sqrt (4 * Real.pi)))
  have hx₀ : 0 < x₀ := by dsimp [x₀]; positivity
  have hF_meas x : AEStronglyMeasurable (stefanSource k d g x) volume :=
    (measurable_stefanSource hdm hgm x).aestronglyMeasurable
  have hm' : Measurable (F' y) := by
    unfold F' stefanSource stefanGaussian heatGaussian
    fun_prop
  have hi : IntervalIntegrable (stefanSource k d g y) volume 0 δ :=
    intervalIntegrable_stefanSource_near hk hδ.le hdm hgm hG
  have hb : IntervalIntegrable (fun h ↦ D₁ * gaussianTimeWeight x₀ h + D₂ * (Real.sqrt h)⁻¹)
      volume 0 δ :=
    (((gaussianTimeWeight_integral_le hx₀ hδ.le).1).const_mul D₁).add
      ((intervalIntegrable_inv_sqrt_of_nonneg hδ.le).const_mul D₂)
  refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := F') (s := Ioo (y / 2) (3 * y / 2))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun x ↦ (hF_meas x).restrict) hi hm'.aestronglyMeasurable ?_ hb ?_
  · refine Eventually.of_forall fun h hh x hx ↦ ?_
    rw [uIoc_of_le hδ.le] at hh
    have hx' : 0 ≤ x := by linarith [hx.1]
    have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hw := gaussianTimeWeight_le_mul hh.1 hx₀.le
      (div_le_div_of_nonneg_right hx.1.le hr.le)
      (show x / Real.sqrt 2 ≤ 3 * x₀ by
        rw [show 3 * x₀ = (3 * y / 2) / Real.sqrt 2 by dsimp [x₀]; ring]
        exact div_le_div_of_nonneg_right hx.2.le hr.le)
    have hD' := abs_deriv_stefanGaussian_near_le hk hh.1 (hh.2.trans hδ₁) hx' hB (hD h hh)
    rw [(hasDerivAt_stefanGaussian_space k h _).deriv] at hD'
    have h₂ : 0 ≤ Real.exp (B ^ 2 / 4) * (Real.sqrt 2 * (3 * gaussianTimeWeight x₀ h) +
        B / (2 * Real.sqrt (4 * Real.pi)) * (Real.sqrt h)⁻¹) := by
      have hg₀ := gaussianTimeWeight_nonneg hx₀.le hh.1.le
      positivity
    calc
      ‖F' x h‖ = |(-((x + d h + (k - 1) * h) / (2 * h))) * stefanGaussian k h (x + d h)| *
          |g h| := by rw [Real.norm_eq_abs]; simp only [F', stefanSource, ← mul_assoc, abs_mul]
      _ ≤ (Real.exp (B ^ 2 / 4) * (Real.sqrt 2 * (3 * gaussianTimeWeight x₀ h) +
        B / (2 * Real.sqrt (4 * Real.pi)) * (Real.sqrt h)⁻¹)) * M := by
        apply mul_le_mul _ (hG h hh) (abs_nonneg _) h₂
        exact hD'.trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hw hr.le) le_rfl) (Real.exp_pos _).le)
      _ = _ := by unfold D₁ D₂; ring
  · exact Eventually.of_forall fun h _ x _ ↦ hasDerivAt_stefanSource k d g x h

/-- At any fixed positive cut the integrable velocity alone dominates the
spatial derivative of the remaining source term. -/
theorem hasDerivAt_stefanSource_integral_far {k δ s y : ℝ} {d g : ℝ → ℝ}
    (hk : 0 ≤ k) (hδ : 0 < δ) (hδs : δ ≤ s) (hdm : Measurable d) (hgm : Measurable g)
    (hgi : IntervalIntegrable (fun h ↦ |g h|) volume δ s) :
    IntervalIntegrable
      (fun h ↦ -((y + d h + (k - 1) * h) / (2 * h)) * stefanSource k d g y h) volume δ s ∧
    HasDerivAt (fun x ↦ ∫ h in δ..s, stefanSource k d g x h)
      (∫ h in δ..s, -((y + d h + (k - 1) * h) / (2 * h)) * stefanSource k d g y h) y := by
  let F' (x h : ℝ) := -((x + d h + (k - 1) * h) / (2 * h)) * stefanSource k d g x h
  let K₁ : ℝ := (Real.sqrt (4 * Real.pi))⁻¹ / δ
  have hF_meas x : AEStronglyMeasurable (stefanSource k d g x) volume :=
    (measurable_stefanSource hdm hgm x).aestronglyMeasurable
  have hm' : Measurable (F' y) := by
    unfold F' stefanSource stefanGaussian heatGaussian
    fun_prop
  have hi : IntervalIntegrable (stefanSource k d g y) volume δ s :=
    intervalIntegrable_stefanSource_far hk hδ hδs hdm hgm hgi
  refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := F') (s := univ) univ_mem
    (Eventually.of_forall fun x ↦ (hF_meas x).restrict) hi hm'.aestronglyMeasurable ?_
    (hgi.const_mul K₁) ?_
  · refine Eventually.of_forall fun h hh x _ ↦ ?_
    rw [uIoc_of_le hδs] at hh
    have hd := abs_deriv_stefanGaussian_le_of_time_le (x + d h) hk hδ hh.1.le
    rw [(hasDerivAt_stefanGaussian_space k h _).deriv] at hd
    simpa only [F', Real.norm_eq_abs, stefanSource, ← mul_assoc, abs_mul] using
      mul_le_mul_of_nonneg_right hd (abs_nonneg (g h))
  · exact Eventually.of_forall fun h _ x _ ↦ hasDerivAt_stefanSource k d g x h

/-- The explicit near-time bound is uniform down to the spatial boundary. -/
theorem norm_stefanSource_deriv_integral_near_le {k B M δ y : ℝ} {d g : ℝ → ℝ}
    (hk : 0 ≤ k) (hB : 0 ≤ B) (hM : 0 ≤ M) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hy : 0 < y)
    (hD : ∀ h ∈ Ioc 0 δ, |d h + (k - 1) * h| ≤ B * h)
    (hG : ∀ h ∈ Ioc 0 δ, |g h| ≤ M) :
    |∫ h in (0 : ℝ)..δ, -((y + d h + (k - 1) * h) / (2 * h)) * stefanSource k d g y h| ≤
      M * Real.exp (B ^ 2 / 4) *
        (Real.sqrt 2 + (B / Real.sqrt (4 * Real.pi)) * Real.sqrt δ) := by
  let D := B / (2 * Real.sqrt (4 * Real.pi))
  let Y := y / Real.sqrt 2
  let S := M * Real.exp (B ^ 2 / 4)
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hS : 0 ≤ S := mul_nonneg hM (Real.exp_pos _).le
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨hi₁, hv₁⟩ := gaussianTimeWeight_integral_le hY hδ.le
  have hi₂ := intervalIntegrable_inv_sqrt_of_nonneg hδ.le
  have hDom : IntervalIntegrable (fun h ↦ S * (Real.sqrt 2 * gaussianTimeWeight Y h +
      D * (Real.sqrt h)⁻¹)) volume 0 δ :=
    ((hi₁.const_mul (Real.sqrt 2)).add (hi₂.const_mul D)).const_mul S
  calc
    _ ≤ ∫ h in (0 : ℝ)..δ, S * (Real.sqrt 2 * gaussianTimeWeight Y h + D * (Real.sqrt h)⁻¹) := by
      rw [← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_of_norm_le hδ.le _ hDom
      refine Eventually.of_forall fun h hh ↦ ?_
      have hM' := abs_deriv_stefanGaussian_near_le hk hh.1 (hh.2.trans hδ₁) hy.le hB (hD h hh)
      rw [(hasDerivAt_stefanGaussian_space k h _).deriv] at hM'
      have hp : 0 ≤ Real.exp (B ^ 2 / 4) * (Real.sqrt 2 * gaussianTimeWeight Y h + D * (Real.sqrt h)⁻¹) :=
        mul_nonneg (Real.exp_pos _).le (add_nonneg
          (mul_nonneg (Real.sqrt_nonneg _) (gaussianTimeWeight_nonneg hY.le hh.1.le))
          (mul_nonneg hD₀ (by positivity)))
      rw [Real.norm_eq_abs, stefanSource, ← mul_assoc, abs_mul]
      exact (mul_le_mul hM' (hG h hh) (abs_nonneg _) hp).trans_eq (by dsimp [S, D, Y]; ring)
    _ = S * (Real.sqrt 2 * (∫ h in (0 : ℝ)..δ, gaussianTimeWeight Y h) +
        D * (2 * Real.sqrt δ)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hi₁.const_mul (Real.sqrt 2)) (hi₂.const_mul D),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_inv_sqrt_of_nonneg hδ.le]
    _ ≤ S * (Real.sqrt 2 * 1 + D * (2 * Real.sqrt δ)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hv₁ (Real.sqrt_nonneg _)) le_rfl) hS
    _ = _ := by dsimp [S, D]; ring

end AmericanPut
