import AmericanPut.Analysis.HeatGaussianTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
# Gaussian estimates for the time derivative of the put value

For small elapsed times, Lipschitz motion of the log-stock boundary is
sufficient for an integrable estimate uniform in distance to the boundary.
-/

namespace AmericanPut

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval Topology

/-- The heat kernel for drift (k-1) and killing rate (k) in diffusion time. -/
noncomputable def stefanGaussian (k h x : ℝ) : ℝ :=
  Real.exp (-k * h) * heatGaussian h (x + (k - 1) * h)

theorem stefanGaussian_nonneg (k h x : ℝ) : 0 ≤ stefanGaussian k h x :=
  mul_nonneg (Real.exp_pos _).le (heatGaussian_nonneg _ _)

set_option maxHeartbeats 800000 in
theorem hasDerivAt_stefanGaussian_space (k h x : ℝ) :
    HasDerivAt (stefanGaussian k h)
      (-((x + (k - 1) * h) / (2 * h)) * stefanGaussian k h x) x := by
  have hx := (hasDerivAt_id x).add_const ((k - 1) * h)
  have hd : HasDerivAt (stefanGaussian k h)
      (Real.exp (-k * h) * ((-((x + (k - 1) * h) / (2 * h)) *
        heatGaussian h (x + (k - 1) * h)) * 1)) x :=
    ((hasDerivAt_heatGaussian_space h (x + (k - 1) * h)).comp x hx).const_mul
      (Real.exp (-k * h))
  simpa only [mul_one, stefanGaussian, mul_left_comm] using hd

/-- As elapsed time increases, the Gaussian heat tail at a positive fixed
spatial point loses mass at this rate. -/
noncomputable def gaussianTimeWeight (x h : ℝ) : ℝ :=
  (x / (2 * h)) * heatGaussian h x

theorem gaussianTimeWeight_nonneg {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    0 ≤ gaussianTimeWeight x h :=
  mul_nonneg (div_nonneg hx (mul_nonneg (by norm_num) hh)) (heatGaussian_nonneg _ _)

private theorem heatTail_complement_value_zero_time {x : ℝ} (hx : 0 < x) :
    Tendsto (fun h ↦ 1 - heatGaussianTail 0 0 h x) (𝓝[>] 0) (𝓝 0) := by
  simpa using (tendsto_heatGaussianTail_of_gt 0 hx).const_sub (1 : ℝ)

/-- The mass of the Gaussian time weight equals the complement of the heat tail. -/
theorem gaussianTimeWeight_integral_eq {x T : ℝ} (hx : 0 < x) (hT : 0 < T) :
    IntervalIntegrable (gaussianTimeWeight x) volume 0 T ∧
      (∫ h : ℝ in (0 : ℝ)..T, gaussianTimeWeight x h) = 1 - heatGaussianTail 0 0 T x := by
  have hT' := hT.le
  let F : ℝ → ℝ := Function.update (fun h ↦ 1 - heatGaussianTail 0 0 h x) 0 0
  have hF (h : ℝ) (hh : 0 < h) : HasDerivAt F (gaussianTimeWeight x h) h := by
    have hp := (hasDerivAt_heatGaussianTail_time hh 0 0 x).const_sub (1 : ℝ)
    have hd : HasDerivAt (fun s ↦ 1 - heatGaussianTail 0 0 s x) (gaussianTimeWeight x h) h := by
      simpa [gaussianTimeWeight] using hp
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hh] with s hs
    exact Function.update_of_ne (show s ≠ 0 from ne_of_gt hs) ..
  have hcont : ContinuousOn F (Icc 0 T) := by
    have hcont_pos : ContinuousOn (fun h ↦ 1 - heatGaussianTail 0 0 h x) (Ioc 0 T) := by
      intro h hh
      exact ((hasDerivAt_heatGaussianTail_time hh.1 0 0 x).const_sub (1 : ℝ)).continuousAt.continuousWithinAt
    rw [continuousOn_update_iff]
    rw [Icc_sdiff_left]
    exact ⟨hcont_pos, fun _ ↦ (heatTail_complement_value_zero_time hx).mono_left
      (nhdsWithin_mono _ Ioc_subset_Ioi_self)⟩
  have hderiv (h : ℝ) (hh : h ∈ Ioo 0 T) : HasDerivAt F (gaussianTimeWeight x h) h := hF h hh.1
  have hi : IntervalIntegrable (gaussianTimeWeight x) volume 0 T := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · rwa [uIcc_of_le hT']
    · rwa [min_eq_left hT', max_eq_right hT']
    · rw [min_eq_left hT', max_eq_right hT']
      exact fun _ h ↦ gaussianTimeWeight_nonneg hx.le h.1.le
  have h0 : F 0 = 0 := Function.update_self ..
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT' hcont hderiv hi, h0, sub_zero]
  exact Function.update_of_ne hT.ne' ..

/-- The singular Gaussian factor is integrable uniformly in the spatial
distance, even as that distance approaches zero. -/
theorem gaussianTimeWeight_integral_le {x T : ℝ} (hx : 0 < x) (hT : 0 ≤ T) :
    IntervalIntegrable (gaussianTimeWeight x) volume 0 T ∧
      (∫ h : ℝ in (0 : ℝ)..T, gaussianTimeWeight x h) ≤ 1 := by
  rcases hT.eq_or_lt with rfl | hT
  · simp
  obtain ⟨hi, he⟩ := gaussianTimeWeight_integral_eq hx hT
  rw [he]
  exact ⟨hi, sub_le_self _ (mul_nonneg (Real.exp_pos _).le (cdf_nonneg _ _))⟩

/-- The Gaussian time weight tends to one half unit of mass on a fixed positive
elapsed-time interval as its spatial argument approaches zero from above. -/
theorem tendsto_integral_gaussianTimeWeight {T : ℝ} (hT : 0 < T) :
    Tendsto (fun x : ℝ ↦ ∫ h in (0 : ℝ)..T, gaussianTimeWeight x h) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  let f := heatGaussian 1
  have hf : Integrable f volume := by
    simpa [f] using integrable_exp_mul_heatGaussian (show (0 : ℝ) < 1 by norm_num) 0 0
  have hcomp := integral_add_compl (s := Ici (0 : ℝ)) measurableSet_Ici hf
  rw [compl_Ici, ← integral_Iic_eq_integral_Iio] at hcomp
  have heven : (∫ y in Iic (0 : ℝ), f y) = ∫ y in Ici (0 : ℝ), f y := by
    rw [integral_Ici_eq_integral_Ioi]
    simpa [f, heatGaussian_neg] using (integral_comp_neg_Ioi (0 : ℝ) f).symm
  rw [heven] at hcomp
  have hall : (∫ y : ℝ, f y) = 1 := by
    simpa [f] using integral_heatGaussian (show (0 : ℝ) < 1 by norm_num) (0 : ℝ)
  have h0 : normalCDF 0 = 1 / 2 := by
    have h1 := heatGaussianTail_eq_integral (show (0 : ℝ) < 1 by norm_num) 0 0 0
    norm_num [heatGaussianTail, heatGaussian_neg] at h1
    linarith [hcomp, hall, h1]
  have hc : Continuous (fun x : ℝ ↦ 1 - heatGaussianTail 0 0 T x) := by
    have hn : Continuous normalCDF := continuous_iff_continuousAt.mpr
      (fun x ↦ (hasDerivAt_normalCDF x).continuousAt)
    unfold heatGaussianTail
    fun_prop
  have hl := hc.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := (0 : ℝ))
  have he : 1 - heatGaussianTail 0 0 T 0 = 1 / 2 := by simp [heatGaussianTail, h0]; norm_num
  rw [ContinuousWithinAt, he] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (gaussianTimeWeight_integral_eq hx hT).2.symm

private theorem heatGaussian_le_inv_sqrt {h : ℝ} (hh : 0 < h) (x : ℝ) :
    heatGaussian h x ≤ (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt h)⁻¹ := by
  rw [heatGaussian, Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi), mul_inv_rev,
    mul_comm (Real.sqrt h)⁻¹]
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity))

private theorem stefanGaussian_near_le {k h y d B : ℝ}
    (hk : 0 ≤ k) (hh : 0 < h) (hh₁ : h ≤ 1) (hB : 0 ≤ B)
    (hd : |d + (k - 1) * h| ≤ B * h) :
    stefanGaussian k h (y + d) ≤ Real.exp (B ^ 2 / 4) *
      heatGaussian h (y / Real.sqrt 2) := by
  let e := d + (k - 1) * h
  have he : e ^ 2 ≤ (B * h) ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (mul_nonneg hB hh.le)]
    exact hd
  have hy : (y / Real.sqrt 2) ^ 2 = y ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hsq := sq_nonneg (y + 2 * e)
  have hk' := mul_nonneg hk hh.le
  have hB' := mul_nonneg (sq_nonneg B) (mul_nonneg hh.le (sub_nonneg.mpr hh₁))
  have he' : -k * h + -((y + e) ^ 2) / (4 * h) ≤ B ^ 2 / 4 - (y ^ 2 / 2) / (4 * h) := by
    apply (mul_le_mul_iff_of_pos_right (mul_pos (by norm_num : (0 : ℝ) < 4) hh)).mp
    field_simp [hh.ne']
    nlinarith [mul_nonneg hk' hh.le]
  unfold stefanGaussian heatGaussian
  rw [show y + d + (k - 1) * h = y + e by simp [e, add_assoc], hy,
    mul_left_comm (Real.exp (-k * h)), mul_left_comm (Real.exp (B ^ 2 / 4)),
    ← Real.exp_add, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simpa only [sub_eq_add_neg, neg_div] using he'))
    (by positivity)

/-- The spatial derivative near zero elapsed time is controlled by a Gaussian
time weight and an inverse square root. The shift (d) represents the motion
of the log-stock boundary over the elapsed time (h). -/
theorem abs_deriv_stefanGaussian_near_le {k h y d B : ℝ}
    (hk : 0 ≤ k) (hh : 0 < h) (hh₁ : h ≤ 1) (hy : 0 ≤ y) (hB : 0 ≤ B)
    (hd : |d + (k - 1) * h| ≤ B * h) :
    |deriv (stefanGaussian k h) (y + d)| ≤
      Real.exp (B ^ 2 / 4) * (Real.sqrt 2 * gaussianTimeWeight (y / Real.sqrt 2) h +
        (B / (2 * Real.sqrt (4 * Real.pi))) * (Real.sqrt h)⁻¹) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2h : 0 < 2 * h := mul_pos (by norm_num) hh
  have htriangle : |y + d + (k - 1) * h| ≤ y + B * h := by
    rw [add_assoc]
    exact (abs_add_le y (d + (k - 1) * h)).trans (by rw [abs_of_nonneg hy]; exact add_le_add le_rfl hd)
  let Y := y / Real.sqrt 2
  let E := Real.exp (B ^ 2 / 4)
  have hG := stefanGaussian_near_le (y := y) hk hh hh₁ hB hd
  have hG' : 0 ≤ E * heatGaussian h Y := mul_nonneg (Real.exp_pos _).le (heatGaussian_nonneg _ _)
  rw [(hasDerivAt_stefanGaussian_space k h _).deriv, abs_mul, abs_neg, abs_div,
    abs_of_pos h2h, abs_of_nonneg (stefanGaussian_nonneg _ _ _)]
  calc
    _ ≤ ((y + B * h) / (2 * h)) * (E * heatGaussian h Y) :=
      mul_le_mul (div_le_div_of_nonneg_right htriangle h2h.le) hG (stefanGaussian_nonneg _ _ _) (by positivity)
    _ = E * (Real.sqrt 2 * gaussianTimeWeight Y h + (B / 2) * heatGaussian h Y) := by
      unfold gaussianTimeWeight Y
      field_simp [hs.ne', hh.ne']
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.exp_pos _).le
      have h := mul_le_mul_of_nonneg_left (heatGaussian_le_inv_sqrt hh Y) (div_nonneg hB (by norm_num : (0 : ℝ) ≤ 2))
      exact h.trans_eq (by ring)

/-- The Gaussian itself is bounded uniformly in space on each positive time
tail. The killing factor decreases this bound. -/
theorem stefanGaussian_le_of_time_le {k h ℓ : ℝ} (x : ℝ) (hk : 0 ≤ k) (hℓ : 0 < ℓ) (hh : ℓ ≤ h) :
    stefanGaussian k h x ≤ (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt ℓ)⁻¹ := by
  have hhpos := hℓ.trans_le hh
  have he : Real.exp (-k * h) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg hk hhpos.le]
  unfold stefanGaussian
  calc
    _ ≤ heatGaussian h (x + (k - 1) * h) :=
      mul_le_of_le_one_left (heatGaussian_nonneg _ _) he
    _ ≤ (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt h)⁻¹ := heatGaussian_le_inv_sqrt hhpos _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (inv_anti₀ (Real.sqrt_pos.mpr hℓ) (Real.sqrt_le_sqrt hh)) (by positivity)

private theorem mul_exp_neg_square_le_one (z : ℝ) : z * Real.exp (-z ^ 2) ≤ 1 := by
  have hz' : z ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (z - 1 / 2)]
  calc
    _ ≤ Real.exp (z ^ 2) * Real.exp (-z ^ 2) :=
      mul_le_mul_of_nonneg_right (hz'.trans (by simpa [add_comm] using Real.add_one_le_exp (z ^ 2)))
        (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- The spatial derivative of the kernel is bounded uniformly in space at
elapsed times bounded away from zero. -/
theorem abs_deriv_stefanGaussian_le_of_time_le {k h ℓ : ℝ}
    (x : ℝ) (hk : 0 ≤ k) (hℓ : 0 < ℓ) (hh : ℓ ≤ h) :
    |deriv (stefanGaussian k h) x| ≤ (Real.sqrt (4 * Real.pi))⁻¹ / ℓ := by
  let z := x + (k - 1) * h
  let R := |z| / (2 * Real.sqrt h)
  have hhpos := hℓ.trans_le hh
  have hs := Real.sqrt_pos.mpr hhpos
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR2 : R ^ 2 = z ^ 2 / (4 * h) := by
    unfold R
    rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt hhpos.le]
    ring
  have hfactor : |z| / (2 * h) * (Real.sqrt h)⁻¹ =
      R / h := by
    unfold R
    field_simp [hhpos.ne', hs.ne']
  have hgeom : heatGaussian h z =
      ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt h)⁻¹) * Real.exp (-R ^ 2) := by
    rw [heatGaussian, Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi), hR2]
    simp only [mul_inv_rev, neg_div]
    ring
  unfold z at hgeom
  rw [(hasDerivAt_stefanGaussian_space k h x).deriv, abs_mul, abs_neg, abs_div,
    abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hhpos),
    abs_of_nonneg (stefanGaussian_nonneg _ _ _), stefanGaussian, hgeom]
  change |z| / (2 * h) *
    (Real.exp (-k * h) * (((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt h)⁻¹) * Real.exp (-R ^ 2))) ≤ _
  calc
    _ = ((Real.sqrt (4 * Real.pi))⁻¹ / h) * (Real.exp (-k * h) * (R * Real.exp (-R ^ 2))) := by
      calc
        _ = (|z| / (2 * h) * (Real.sqrt h)⁻¹) *
          (Real.exp (-k * h) * ((Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-R ^ 2))) := by ring
        _ = _ := by rw [hfactor]; ring
    _ ≤ (Real.sqrt (4 * Real.pi))⁻¹ / h := by
      apply mul_le_of_le_one_right (by positivity)
      have he : Real.exp (-k * h) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        nlinarith [mul_nonneg hk hhpos.le]
      exact (mul_le_mul_of_nonneg_right he (mul_nonneg hR (Real.exp_pos _).le)).trans
        (by simpa only [one_mul] using mul_exp_neg_square_le_one R)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hℓ hh

end AmericanPut
