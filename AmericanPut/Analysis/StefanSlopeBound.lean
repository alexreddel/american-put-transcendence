import AmericanPut.Analysis.StefanProfile
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stefan slope bound from the Gaussian boundary velocity formula

The estimate uses monotonicity of the log boundary. The small-time part
of the Gaussian difference contributes at most a fraction of the
boundary slope, which can be absorbed using the Stefan trace identity.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Interval Topology

private noncomputable def gaussianLoss (y h : ℝ) : ℝ :=
  1 - Real.exp (-(y ^ 2 / (4 * h)))

private theorem gaussianLoss_bounds {y h : ℝ} (hh : 0 ≤ h) :
    0 ≤ gaussianLoss y h ∧ gaussianLoss y h ≤ 1 ∧ gaussianLoss y h ≤ y ^ 2 / (4 * h) := by
  unfold gaussianLoss
  have hq : 0 ≤ y ^ 2 / (4 * h) := by positivity
  have he := Real.add_one_le_exp (-(y ^ 2 / (4 * h)))
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq)),
    sub_le_self _ (Real.exp_nonneg _), by linarith⟩

private theorem intervalIntegrable_invSqrt_gaussianLoss (y : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    IntervalIntegrable (fun h : ℝ ↦ (Real.sqrt h)⁻¹ * gaussianLoss y h) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hI := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hab)).mp
    (intervalIntegrable_inv_sqrt_of_nonneg (ha.trans hab))).mono_set
      (Ioc_subset_Ioc_left ha)
  apply hI.mono'
  · exact (show Measurable (fun h : ℝ ↦ (Real.sqrt h)⁻¹ * gaussianLoss y h) by
      unfold gaussianLoss
      fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    have hh₀ := ha.trans hh.1.le
    have hl := gaussianLoss_bounds (y := y) hh₀
    have hpos : 0 ≤ (Real.sqrt h)⁻¹ := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpos hl.1)]
    exact mul_le_of_le_one_right hpos hl.2.1

private theorem integral_invSqrt_gaussianLoss_le {y s : ℝ} (hy : 0 < y)
    (hs : (y / 2) ^ 2 ≤ s) :
    (∫ h in (0 : ℝ)..s, (Real.sqrt h)⁻¹ * gaussianLoss y h) ≤ 2 * y := by
  let a := (y / 2) ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : Real.sqrt a = y / 2 := Real.sqrt_sq (by positivity)
  let F := fun h : ℝ ↦ (Real.sqrt h)⁻¹ * gaussianLoss y h
  have hN : (∫ h in (0 : ℝ)..a, F h) ≤ y := by
    calc
      _ ≤ ∫ h in (0 : ℝ)..a, (Real.sqrt h)⁻¹ := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo ha.le
          (intervalIntegrable_invSqrt_gaussianLoss y le_rfl ha.le) (intervalIntegrable_inv_sqrt_of_nonneg ha.le)
        intro h hh
        exact mul_le_of_le_one_right (by positivity) (gaussianLoss_bounds hh.1.le).2.1
      _ = y := by rw [integral_inv_sqrt_of_nonneg ha.le, ha']; ring
  have hnot : (0 : ℝ) ∉ uIcc a s := by
    rw [uIcc_of_le hs]
    exact fun hh ↦ ha.not_ge hh.1
  have hI : IntervalIntegrable (fun h : ℝ ↦ h ^ (- (3 / 2 : ℝ))) volume a s :=
    intervalIntegral.intervalIntegrable_rpow (.inr hnot)
  have hR : (∫ h in a..s, h ^ (- (3 / 2 : ℝ))) ≤ 2 * (Real.sqrt a)⁻¹ := by
    rw [integral_rpow (Or.inr ⟨by norm_num, hnot⟩), show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (ha.le.trans hs), Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hp : 0 ≤ (Real.sqrt s)⁻¹ := by positivity
    linarith
  have hF : (∫ h in a..s, F h) ≤ y := by
    calc
      _ ≤ ∫ h in a..s, a * h ^ (- (3 / 2 : ℝ)) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hs
          (intervalIntegrable_invSqrt_gaussianLoss y ha.le hs) (hI.const_mul a)
        intro h hh
        have hh' : 0 < h := ha.trans hh.1
        refine (mul_le_mul_of_nonneg_left (gaussianLoss_bounds hh'.le).2.2 (by positivity)).trans_eq ?_
        have he : (Real.sqrt h)⁻¹ * h⁻¹ = h ^ (- (3 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hh'.le, ← Real.rpow_neg_one h,
            ← Real.rpow_add hh']
          congr 1
          norm_num
        rw [← he]
        change (Real.sqrt h)⁻¹ * (y ^ 2 / (4 * h)) = (y / 2) ^ 2 * ((Real.sqrt h)⁻¹ * h⁻¹)
        ring
      _ ≤ a * (2 * (Real.sqrt a)⁻¹) := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left hR ha.le
      _ = y := by
        rw [ha']
        dsimp [a]
        field_simp [hy.ne']
  change (∫ h in (0 : ℝ)..s, F h) ≤ 2 * y
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_invSqrt_gaussianLoss y le_rfl ha.le)
    (intervalIntegrable_invSqrt_gaussianLoss y ha.le hs)]
  linarith

private noncomputable def positiveDrift (k : ℝ) : ℝ := max ((k - 1) / 2) 0

private theorem stefanGaussian_shift_lower {k h d y : ℝ} (hh : 0 < h) (hd : d ≤ 0)
    (hy : 0 ≤ y) :
    stefanGaussian k h d * Real.exp (-(positiveDrift k * y + y ^ 2 / (4 * h))) ≤
      stefanGaussian k h (y + d) := by
  let D := d + (k - 1) * h
  have hC : (k - 1) / 2 ≤ positiveDrift k := le_max_left _ _
  have hDb : D / (2 * h) ≤ positiveDrift k := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * h)).2
    dsimp [D]
    have h := mul_le_mul_of_nonneg_right hC hh.le
    linarith
  have hE : stefanGaussian k h (y + d) = stefanGaussian k h d *
      Real.exp (-(y * (D / (2 * h)) + y ^ 2 / (4 * h))) := by
    unfold stefanGaussian heatGaussian
    simp only [mul_assoc]
    rw [← Real.exp_add]
    congr 3
    dsimp [D]
    ring
  rw [hE]
  apply mul_le_mul_of_nonneg_left _ (stefanGaussian_nonneg _ _ _)
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hDb hy])

private theorem stefanSource_diff_upper {k y h : ℝ} {d g : ℝ → ℝ} (hh : 0 < h)
    (hy : 0 ≤ y) (hd : d h ≤ 0) (hg : g h ≤ 0) :
    stefanSource k d g y h - stefanSource k d g 0 h ≤
      -stefanSource k d g 0 h * (positiveDrift k * y + gaussianLoss y h) := by
  let C := positiveDrift k
  have hC : 0 ≤ C := le_max_right _ _
  have he : 1 - Real.exp (-(C * y + y ^ 2 / (4 * h))) ≤ C * y + gaussianLoss y h := by
    have h1 : 0 ≤ 1 - Real.exp (-(C * y)) := sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hC hy)))
    have h2 : Real.exp (-(y ^ 2 / (4 * h))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h3 := mul_le_of_le_one_left h1 h2
    have h4 := Real.add_one_le_exp (-(C * y))
    rw [neg_add, Real.exp_add, gaussianLoss]
    linarith
  have hshift := stefanGaussian_shift_lower (k := k) hh hd hy
  have hshift' := mul_le_mul_of_nonpos_right hshift hg
  have hW : 0 ≤ -stefanGaussian k h (d h) * g h := by
    rw [neg_mul]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (stefanGaussian_nonneg _ _ _) hg)
  simp only [stefanSource, zero_add]
  calc
    _ ≤ (-stefanGaussian k h (d h) * g h) *
        (1 - Real.exp (-(C * y + y ^ 2 / (4 * h)))) := by
      apply (sub_le_sub_right hshift' _).trans_eq
      ring
    _ ≤ _ := by simpa only [neg_mul] using mul_le_mul_of_nonneg_left he hW

private theorem intervalIntegrable_weighted_gaussianLoss {W : ℝ → ℝ} {a b y : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hW : Measurable W) (hI : IntervalIntegrable W volume a b) :
    IntervalIntegrable (fun h ↦ W h * gaussianLoss y h) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hI).norm.mono'
    (f := fun h : ℝ ↦ W h * gaussianLoss y h) ?_ ?_
  · exact (show Measurable (fun h : ℝ ↦ W h * gaussianLoss y h) by
      unfold gaussianLoss
      fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    have hl := gaussianLoss_bounds (y := y) (ha.trans hh.1.le)
    rw [norm_mul, Real.norm_eq_abs (gaussianLoss y h), abs_of_nonneg hl.1]
    exact mul_le_of_le_one_right (norm_nonneg (W h)) hl.2.1

private theorem integral_weighted_gaussianLoss_le {W : ℝ → ℝ} {A δ s y : ℝ}
    (hδ : 0 < δ) (hδs : δ ≤ s) (hA : 0 ≤ A) (hy : 0 < y) (hyδ : (y / 2) ^ 2 ≤ δ)
    (hW : Measurable W) (hN : IntervalIntegrable W volume 0 δ)
    (hF : IntervalIntegrable W volume δ s) (hpos : ∀ h ∈ Ioo 0 s, 0 ≤ W h)
    (hsmall : ∀ h ∈ Ioo 0 δ, W h ≤ A * (Real.sqrt h)⁻¹) :
    (∫ h in (0 : ℝ)..s, W h * gaussianLoss y h) ≤
      2 * A * y + (y ^ 2 / (4 * δ)) * ∫ h in (0 : ℝ)..s, W h := by
  have hI₁ := intervalIntegrable_weighted_gaussianLoss (y := y) le_rfl hδ.le hW hN
  have hI₂ := intervalIntegrable_weighted_gaussianLoss (y := y) hδ.le hδs hW hF
  have hnear : (∫ h in (0 : ℝ)..δ, W h * gaussianLoss y h) ≤ 2 * A * y := by
    calc
      _ ≤ ∫ h in (0 : ℝ)..δ, A * ((Real.sqrt h)⁻¹ * gaussianLoss y h) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hδ.le hI₁
          ((intervalIntegrable_invSqrt_gaussianLoss y le_rfl hδ.le).const_mul A)
        intro h hh
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hsmall h hh) (gaussianLoss_bounds hh.1.le).1
      _ ≤ A * (2 * y) := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_invSqrt_gaussianLoss_le hy hyδ) hA
      _ = _ := by ring
  let R := y ^ 2 / (4 * δ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hfar : (∫ h in δ..s, W h * gaussianLoss y h) ≤ R * ∫ h in (0 : ℝ)..s, W h := by
    calc
      _ ≤ ∫ h in δ..s, R * W h := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hδs hI₂ (hF.const_mul R)
        intro h hh
        rw [mul_comm (W h)]
        have hh' := hδ.trans hh.1
        apply mul_le_mul_of_nonneg_right _ (hpos h ⟨hh', hh.2⟩)
        exact (gaussianLoss_bounds hh'.le).2.2.trans
          (div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith [hh.1]))
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add_adjacent_intervals hN hF]
        apply mul_le_mul_of_nonneg_left _ hR
        have hnonneg : 0 ≤ ∫ h in (0 : ℝ)..δ, W h := by
          simpa only [intervalIntegral.integral_zero] using
            intervalIntegral.integral_mono_on_of_le_Ioo hδ.le intervalIntegrable_const hN
              (fun h (hh : h ∈ Ioo 0 δ) ↦ hpos h ⟨hh.1, hh.2.trans_le hδs⟩)
        linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂]
  exact add_le_add hnear hfar

private noncomputable def gaussianNormalization : ℝ := (Real.sqrt (4 * Real.pi))⁻¹

private theorem stefanGaussian_sub_le {k ε s center y : ℝ} (hk : 0 ≤ k) (hε : 0 < ε)
    (hs : ε ≤ s) (hy : 0 ≤ y) :
    stefanGaussian k s (center + y) - stefanGaussian k s center ≤
      (gaussianNormalization / ε) * y := by
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hasDerivAt_stefanGaussian_space k s x).differentiableAt)
    (fun x _ ↦ (Real.norm_eq_abs _).trans_le
      (abs_deriv_stefanGaussian_le_of_time_le x hk hε hs))
    (x := center) (y := center + y) trivial trivial
  simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hy] at h
  exact (le_abs_self _).trans h

private theorem stefanProfile_slope_le {k ε s center M δ y : ℝ} {d g : ℝ → ℝ}
    (hk : 0 < k) (hε : 0 < ε) (hs : ε ≤ s) (hM : 0 ≤ M)
    (hδ : 0 < δ) (hδs : δ ≤ s) (hy : 0 < y) (hyδ : (y / 2) ^ 2 ≤ δ)
    (hdm : Measurable d) (hgm : Measurable g)
    (hd : ∀ h ∈ Ioc 0 s, d h ≤ 0) (hg : ∀ h ∈ Ioc 0 s, g h ≤ 0)
    (hG : ∀ h ∈ Ioc 0 δ, |g h| ≤ M) (hgi : IntervalIntegrable (fun h ↦ |g h|) volume δ s)
    (hzero : stefanProfile k s center d g 0 = 0) :
    slope (stefanProfile k s center d g) 0 y ≤
      gaussianNormalization / ε + positiveDrift k * stefanGaussian k s center +
        2 * k * gaussianNormalization * M + stefanGaussian k s center * y / (4 * δ) := by
  let W := fun h ↦ -stefanSource k d g 0 h
  let G := stefanGaussian k s center
  let C := positiveDrift k
  let A := gaussianNormalization * M
  let R := y ^ 2 / (4 * δ)
  have hwm : Measurable W := (measurable_stefanSource hdm hgm 0).neg
  have hn (x : ℝ) : IntervalIntegrable (stefanSource k d g x) volume 0 δ :=
    intervalIntegrable_stefanSource_near hk.le hδ.le hdm hgm hG
  have hf (x : ℝ) : IntervalIntegrable (stefanSource k d g x) volume δ s :=
    intervalIntegrable_stefanSource_far hk.le hδ hδs hdm hgm hgi
  have hi (x : ℝ) : IntervalIntegrable (stefanSource k d g x) volume 0 s :=
    (hn x).trans (hf x)
  have hW (h : ℝ) (hh : h ∈ Ioo 0 s) : 0 ≤ W h := by
    simpa [W, stefanSource] using mul_nonpos_of_nonneg_of_nonpos
      (stefanGaussian_nonneg k h (d h)) (hg h ⟨hh.1, hh.2.le⟩)
  have hsmall (h : ℝ) (hh : h ∈ Ioo 0 δ) : W h ≤ A * (Real.sqrt h)⁻¹ :=
    (neg_le_abs _).trans (norm_stefanSource_le_sqrt 0 hk.le hh.1 (hG h ⟨hh.1, hh.2.le⟩))
  have hloss : (∫ h in (0 : ℝ)..s, W h * gaussianLoss y h) ≤
      2 * A * y + R * ∫ h in (0 : ℝ)..s, W h :=
    integral_weighted_gaussianLoss_le hδ hδs (by dsimp [A, gaussianNormalization]; positivity)
      hy hyδ hwm (hn 0).neg (hf 0).neg hW hsmall
  have hmass : k * (∫ h in (0 : ℝ)..s, W h) = G := by
    simp only [W, intervalIntegral.integral_neg, stefanProfile, add_zero, G] at hzero ⊢
    linarith
  have hGs := stefanGaussian_sub_le (center := center) hk.le hε hs hy.le
  have hdiff : (∫ h in (0 : ℝ)..s, stefanSource k d g y h) -
      (∫ h in (0 : ℝ)..s, stefanSource k d g 0 h) ≤
      (C * y) * (∫ h in (0 : ℝ)..s, W h) + ∫ h in (0 : ℝ)..s, W h * gaussianLoss y h := by
    have hwI : IntervalIntegrable W volume 0 s := (hi 0).neg
    have hl := intervalIntegrable_weighted_gaussianLoss (y := y) le_rfl (hε.le.trans hs) hwm hwI
    rw [← intervalIntegral.integral_sub (hi y) (hi 0), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hwI.const_mul (C * y)) hl]
    apply intervalIntegral.integral_mono_on_of_le_Ioo (hε.le.trans hs) ((hi y).sub (hi 0))
      ((hwI.const_mul (C * y)).add hl)
    intro h hh
    simpa [W, C, mul_add, mul_comm] using
      stefanSource_diff_upper (k := k) hh.1 hy.le (hd h ⟨hh.1, hh.2.le⟩) (hg h ⟨hh.1, hh.2.le⟩)
  rw [slope_def_field, sub_zero, div_le_iff₀ hy]
  simp only [stefanProfile, add_zero]
  change stefanGaussian k s (center + y) + k * _ - (G + k * _) ≤
    (gaussianNormalization / ε + C * G + 2 * k * gaussianNormalization * M + G * y / (4 * δ)) * y
  have hterm := mul_le_mul_of_nonneg_left (hdiff.trans (add_le_add le_rfl hloss)) hk.le
  have hterm' : k * ((∫ h in (0 : ℝ)..s, stefanSource k d g y h) -
      (∫ h in (0 : ℝ)..s, stefanSource k d g 0 h)) ≤ 2 * k * A * y + (C * y + R) * G := by
    refine hterm.trans_eq ?_
    rw [← hmass]
    ring
  calc
    _ = (stefanGaussian k s (center + y) - G) + k *
        ((∫ h in (0 : ℝ)..s, stefanSource k d g y h) -
         (∫ h in (0 : ℝ)..s, stefanSource k d g 0 h)) := by ring
    _ ≤ (gaussianNormalization / ε) * y + (2 * k * A * y + (C * y + R) * G) :=
      add_le_add hGs hterm'
    _ = _ := by dsimp [R, A]; ring

private theorem two_mul_gaussianNormalization_lt_one : 2 * gaussianNormalization < 1 := by
  have hπ : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have hroot : 2 < Real.sqrt (4 * Real.pi) := by
    calc
      2 = Real.sqrt 4 := by rw [← show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < _ := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  unfold gaussianNormalization
  rw [← div_eq_mul_inv]
  exact (div_lt_iff₀ (by positivity)).2 (by simpa using hroot)

/-- A bound for the magnitude of the log-boundary slope on times at least `ε`. -/
noncomputable def stefanSlopeBound (k ε : ℝ) : ℝ :=
  (gaussianNormalization / ε + positiveDrift k * (gaussianNormalization * (Real.sqrt ε)⁻¹) +
      2 * k * gaussianNormalization) / (k * (1 - 2 * gaussianNormalization))

/-- Bound the current slope from the zero value and inward derivative traces of the
Gaussian velocity profile. The elapsed-time slope `g` is right-continuous at zero.
This gives a local bound by `|g 0| + 1`, which is absorbed in the derivative inequality.
The older-time part of `g` only needs local integrability away from zero. -/
theorem abs_stefanSlope_le_of_profile_traces {k ε s center : ℝ} {d g : ℝ → ℝ}
    (hk : 0 < k) (hε : 0 < ε) (hs : ε ≤ s) (hdm : Measurable d) (hgm : Measurable g)
    (hd : ∀ h ∈ Ioc 0 s, d h ≤ 0) (hg : ∀ h ∈ Ioc 0 s, g h ≤ 0) (hg₀ : g 0 ≤ 0)
    (hgc : ContinuousWithinAt g (Ici 0) 0)
    (hgi : ∀ δ, 0 < δ → δ ≤ s → IntervalIntegrable (fun h ↦ |g h|) volume δ s)
    (hzero : stefanProfile k s center d g 0 = 0)
    (htrace : HasDerivWithinAt (stefanProfile k s center d g) (-k * g 0) (Ici 0) 0) :
    |g 0| ≤ stefanSlopeBound k ε := by
  let M := |g 0| + 1
  have hM : |g 0| < M := lt_add_of_pos_right _ (by norm_num)
  have hloc : {h : ℝ | |g h| < M} ∈ 𝓝[Ici 0] 0 :=
    hgc.abs.tendsto (Iio_mem_nhds hM)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hloc
  let δ := min (r / 2) s
  have hδ : 0 < δ := lt_min (by positivity) (hε.trans_le hs)
  have hδs : δ ≤ s := min_le_right _ _
  have hG (h : ℝ) (hh : h ∈ Ioc 0 δ) : |g h| ≤ M := by
    have hrad : h < r := (hh.2.trans (min_le_left _ _)).trans_lt (by linarith)
    have hh' : h ∈ Metric.ball (0 : ℝ) r ∩ Ici 0 := by
      refine ⟨?_, hh.1.le⟩
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hh.1.le] using hrad
    exact le_of_lt (hball hh')
  have hderiv := hasDerivWithinAt_iff_tendsto_slope.mp htrace
  rw [Ici_sdiff_left] at hderiv
  let G := stefanGaussian k s center
  let B := gaussianNormalization / ε + positiveDrift k * G + 2 * k * gaussianNormalization * M
  have hB : Tendsto (fun y : ℝ ↦ B + G * y / (4 * δ)) (𝓝[Ioi 0] 0) (𝓝 B) := by
    have hc : Continuous (fun y : ℝ ↦ B + G * y / (4 * δ)) := by fun_prop
    simpa using (hc.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
  have hδeventually : ∀ᶠ y : ℝ in 𝓝[Ioi 0] 0, (y / 2) ^ 2 < δ := by
    have hc : Continuous (fun y : ℝ ↦ (y / 2) ^ 2) := by fun_prop
    have ht : Tendsto (fun y : ℝ ↦ (y / 2) ^ 2) (𝓝[Ioi 0] 0) (𝓝 0) := by
      simpa using (hc.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact ht (Iio_mem_nhds hδ)
  have htrace_le : -k * g 0 ≤ B := by
    apply le_of_tendsto_of_tendsto hderiv hB
    filter_upwards [self_mem_nhdsWithin, hδeventually] with y hy hyδ
    exact stefanProfile_slope_le hk hε hs (by dsimp [M]; positivity) hδ hδs hy hyδ.le
      hdm hgm hd hg hG (hgi δ hδ hδs) hzero
  have hmax := mul_le_mul_of_nonneg_left (stefanGaussian_le_of_time_le center hk.le hε hs)
    (le_max_right ((k - 1) / 2) 0)
  have hden : 0 < k * (1 - 2 * gaussianNormalization) :=
    mul_pos hk (sub_pos.mpr two_mul_gaussianNormalization_lt_one)
  apply (le_div_iff₀ hden).2
  have hneg : -k * g 0 = k * |g 0| := by rw [abs_of_nonpos hg₀]; ring
  rw [hneg] at htrace_le
  change positiveDrift k * G ≤ positiveDrift k * (gaussianNormalization * (Real.sqrt ε)⁻¹) at hmax
  unfold B M at htrace_le
  nlinarith only [htrace_le, hmax]

end AmericanPut
