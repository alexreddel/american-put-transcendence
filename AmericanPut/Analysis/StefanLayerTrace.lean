import AmericanPut.Analysis.GaussianTimeLebesguePoint
import AmericanPut.Analysis.StefanProfile
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# One-sided derivative of the Gaussian velocity potential

The normalized displacement remains bounded at small elapsed times. The
derivative decomposes into a dominated integral and a concentrating Gaussian
mass. Reflection gives the opposite contribution from the other side.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Interval Topology

private noncomputable def stefanScaledShift (k : ℝ) (d : ℝ → ℝ) (h : ℝ) : ℝ :=
  (d h + (k - 1) * h) / (2 * h)

private noncomputable def stefanJumpCoefficient (k : ℝ) (Q g : ℝ → ℝ) (y h : ℝ) : ℝ :=
  Real.exp (-(k * h + h * (Q h) ^ 2 + y * Q h)) * g h

private theorem stefanSource_eq_jumpCoefficient {k h y : ℝ} {d g : ℝ → ℝ} (hh : 0 < h) :
    stefanSource k d g y h =
      heatGaussian h y * stefanJumpCoefficient k (stefanScaledShift k d) g y h := by
  let q := stefanScaledShift k d h
  let X := y + d h + (k - 1) * h
  let C := (Real.sqrt (4 * Real.pi * h))⁻¹
  have he : -k * h + -X ^ 2 / (4 * h) = -y ^ 2 / (4 * h) + -(k * h + h * q ^ 2 + y * q) := by
    dsimp [q, X, stefanScaledShift]
    field_simp [hh.ne']
    ring
  change (Real.exp (-k * h) * (C * Real.exp (-X ^ 2 / (4 * h)))) * g h =
    (C * Real.exp (-y ^ 2 / (4 * h))) * (Real.exp (-(k * h + h * q ^ 2 + y * q)) * g h)
  calc
    _ = C * Real.exp (-k * h + -X ^ 2 / (4 * h)) * g h := by rw [Real.exp_add]; ring
    _ = _ := by rw [he, Real.exp_add]; ring

/-- Separate the centered Gaussian from the effect of the elapsed-time shift. -/
theorem stefanSource_eq_heatGaussian_mul_exp {k h y : ℝ} {d g : ℝ → ℝ} (hh : 0 < h) :
    let q := (d h + (k - 1) * h) / (2 * h)
    stefanSource k d g y h = heatGaussian h y * (Real.exp (-(k * h + h * q ^ 2 + y * q)) * g h) :=
  stefanSource_eq_jumpCoefficient hh

private theorem stefanJumpCoefficient_near {s k B : ℝ} {Q g : ℝ → ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (hQ : ∀ h ∈ Ioo 0 s, |Q h| ≤ B)
    (hg : ContinuousWithinAt g (Ici 0) 0) :
    ∀ ε > 0, ∃ δ ∈ Ioc 0 s, ∃ η > 0,
      ∀ y ∈ Ioo 0 η, ∀ h ∈ Ioo 0 δ, |stefanJumpCoefficient k Q g y h - g 0| ≤ ε := by
  intro ε hε
  let F := fun q : ℝ × ℝ ↦ Real.exp q.1 * q.2
  have hF : ContinuousAt F ((0 : ℝ), g 0) := by dsimp [F]; fun_prop
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hF ε hε
  obtain ⟨r', hr', hball'⟩ := Metric.continuousWithinAt_iff.mp hg r hr
  let C := |k| + B ^ 2 + B + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let w := r / (4 * C)
  have hw : 0 < w := by dsimp [w]; positivity
  let δ := min s (min r' w)
  have hδ : 0 < δ := lt_min hs (lt_min hr' hw)
  have hδs : δ ≤ s := min_le_left _ _
  refine ⟨δ, ⟨hδ, hδs⟩, w, hw, ?_⟩
  intro y hy h hh
  have hh' : h ∈ Ioo 0 s := ⟨hh.1, hh.2.trans_le hδs⟩
  have hhr' : dist h 0 < r' := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]
    exact hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hhw : h < w := hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hQ' := hQ h hh'
  have hsq : (Q h) ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hB])
  let u := -(k * h + h * (Q h) ^ 2 + y * Q h)
  have hu : |u| < r := by
    dsimp only [u]
    rw [abs_neg]
    calc
      _ ≤ (|k| + B ^ 2) * h + B * y := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
        · rw [abs_mul, abs_mul, abs_of_pos hh.1, abs_of_nonneg (sq_nonneg (Q h))]
          nlinarith [mul_le_mul_of_nonneg_left hsq hh.1.le]
        · rw [abs_mul, abs_of_pos hy.1]
          nlinarith [mul_le_mul_of_nonneg_left hQ' hy.1.le]
      _ ≤ C * (h + y) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hh.1.le)
          (mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [abs_nonneg k, sq_nonneg B]) hy.1.le)
      _ < r := by
        have he : C * (w + w) = r / 2 := by dsimp [w]; field_simp; ring
        linarith [mul_lt_mul_of_pos_left (add_lt_add hhw hy.2) hC]
  have hdist : dist (u, g h) ((0 : ℝ), g 0) < r := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨hu, hball' hh.1.le hhr'⟩
  simpa [F, stefanJumpCoefficient, u, Real.dist_eq] using (hball hdist).le

private theorem intervalIntegrable_stefanLayerTime {g : ℝ → ℝ} {M δ s : ℝ}
    (hgm : Measurable g) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hG : ∀ h ∈ Ioc 0 δ, |g h| ≤ M) (hgi : IntervalIntegrable (fun h ↦ |g h|) volume δ s) :
    IntervalIntegrable (fun h ↦ |g h|) volume 0 s ∧
      IntervalIntegrable (fun h ↦ (Real.sqrt h)⁻¹ * |g h|) volume 0 s := by
  have hnear : IntervalIntegrable (fun h ↦ |g h|) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le]
    refine (intervalIntegrable_const (μ := volume) (a := 0) (b := δ) (c := M)).1.mono'
      (show Measurable (fun h ↦ |g h|) by fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    simpa using hG h hh
  have hN : IntervalIntegrable (fun h ↦ (Real.sqrt h)⁻¹ * |g h|) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le]
    refine ((intervalIntegrable_inv_sqrt_of_nonneg hδ.le).const_mul M).1.mono'
      (show Measurable (fun h ↦ (Real.sqrt h)⁻¹ * |g h|) by fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _)), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hG h hh) (by positivity)
  have hR : IntervalIntegrable (fun h ↦ (Real.sqrt h)⁻¹ * |g h|) volume δ s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδs]
    refine (hgi.const_mul (Real.sqrt δ)⁻¹).1.mono'
      (show Measurable (fun h ↦ (Real.sqrt h)⁻¹ * |g h|) by fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt hh.1.le))
      (abs_nonneg _)
  exact ⟨hnear.trans hgi, hN.trans hR⟩

private theorem abs_stefanJumpCoefficient_le {k B y h L : ℝ} {Q g : ℝ → ℝ}
    (hk : 0 ≤ k) (hh : 0 ≤ h) (hQ : |Q h| ≤ B) (hy : y ∈ Ioo 0 1) :
    |stefanJumpCoefficient k Q g y h - L| ≤ Real.exp B * |g h| + |L| := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hQ
  have he : -(k * h + h * (Q h) ^ 2 + y * Q h) ≤ B := by
    have h1 := mul_le_mul_of_nonneg_left ((neg_le_abs (Q h)).trans hQ) hy.1.le
    have h2 := mul_le_mul_of_nonneg_right hy.2.le hB
    nlinarith only [h1, h2, mul_nonneg hk hh, mul_nonneg hh (sq_nonneg (Q h))]
  calc
    _ ≤ |stefanJumpCoefficient k Q g y h| + |L| := abs_sub _ _
    _ ≤ _ := by
      unfold stefanJumpCoefficient
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (abs_nonneg _)) le_rfl

private theorem tendsto_stefanJumpCoefficient_at_lebesguePoint {s k B M δ : ℝ} {Q g : ℝ → ℝ}
    (hk : 0 ≤ k) (hs : 0 < s) (hB : 0 ≤ B) (hM : 0 ≤ M) (hQm : Measurable Q)
    (hgm : Measurable g) (hQ : ∀ h ∈ Ioo 0 s, |Q h| ≤ B)
    (hδ : 0 < δ) (hδs : δ ≤ s) (hG : ∀ h ∈ Ioc 0 δ, |g h| ≤ M)
    (hgi : IntervalIntegrable g volume 0 s)
    (hmean : ∀ ε > 0, ∃ r ∈ Ioc 0 s, ∀ t ∈ Icc 0 r,
      (∫ h in (0 : ℝ)..t, |g h - g 0|) ≤ ε * t) :
    Tendsto (fun y : ℝ ↦ ∫ h in (0 : ℝ)..s,
      gaussianTimeWeight y h * stefanJumpCoefficient k Q g y h) (𝓝[>] 0) (𝓝 (g 0 / 2)) := by
  let E := fun y h ↦ stefanJumpCoefficient k Q g y h - g h
  have hEm (y : ℝ) : Measurable (E y) := by unfold E stefanJumpCoefficient; fun_prop
  have hI : IntervalIntegrable (fun h ↦ Real.exp B * |g h| + |g h|) volume 0 s :=
    (hgi.abs.const_mul (Real.exp B)).add hgi.abs
  have hdom (y : ℝ) (hy : y ∈ Ioo 0 1) (h : ℝ) (hh : h ∈ Ioo 0 s) :
      |E y h - 0| ≤ Real.exp B * |g h| + |g h| := by
    simpa only [E, sub_zero] using
      (abs_stefanJumpCoefficient_le (L := g h) (g := g) hk hh.1.le (hQ h hh) hy)
  have hElim := tendsto_integral_gaussianTimeWeight_mul hs hEm hI hdom (by
    intro ε hε
    have hε' : 0 < ε / (M + 1) := by positivity
    obtain ⟨r, hr, η, hη, hbound⟩ := stefanJumpCoefficient_near hs hB hQ
      (continuousWithinAt_const (b := (1 : ℝ))) _ hε'
    refine ⟨min δ r, ⟨lt_min hδ hr.1, (min_le_left _ _).trans hδs⟩, η, hη, ?_⟩
    intro y hy h hh
    have hhr : h ∈ Ioo 0 r := ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩
    have hhδ : h ∈ Ioc 0 δ := ⟨hh.1, hh.2.le.trans (min_le_left _ _)⟩
    have he : E y h = (stefanJumpCoefficient k Q (fun _ ↦ 1) y h - 1) * g h := by
      simp only [E, stefanJumpCoefficient, mul_one]
      ring
    rw [sub_zero, he, abs_mul]
    calc
      _ ≤ (ε / (M + 1)) * (M + 1) :=
        mul_le_mul (hbound y hy h hhr) ((hG h hhδ).trans (by linarith)) (abs_nonneg _) hε'.le
      _ = ε := div_mul_cancel₀ _ (by positivity))
  have hGlim := tendsto_integral_gaussianTimeWeight_at_lebesguePoint hs hgi hmean
  have hlim := hGlim.add hElim
  rw [zero_div, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with y hy hy'
  have hEI : IntervalIntegrable (E y) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le] at hI ⊢
    refine hI.mono' (hEm y).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
    simpa only [Real.norm_eq_abs, sub_zero] using hdom y ⟨hy, hy'⟩ h hh
  rw [← intervalIntegral.integral_add (intervalIntegrable_gaussianTimeWeight_mul hy le_rfl hs.le hgi)
    (intervalIntegrable_gaussianTimeWeight_mul hy le_rfl hs.le hEI)]
  apply intervalIntegral.integral_congr
  intro h _
  unfold E
  ring

private theorem stefanLayer_regular {k s B : ℝ} {d g Q : ℝ → ℝ}
    (hk : 0 ≤ k) (hs : 0 < s) (hB : 0 ≤ B) (hQm : Measurable Q)
    (hdm : Measurable d) (hgm : Measurable g) (hQ : ∀ h ∈ Ioc 0 s, |Q h| ≤ B)
    (hgi : IntervalIntegrable (fun h ↦ (Real.sqrt h)⁻¹ * |g h|) volume 0 s) :
    (∀ y, IntervalIntegrable (fun h ↦ Q h * stefanSource k d g y h) volume 0 s) ∧
      ContinuousAt (fun y ↦ ∫ h in (0 : ℝ)..s, Q h * stefanSource k d g y h) 0 := by
  let C := (Real.sqrt (4 * Real.pi))⁻¹
  let D := fun h ↦ (B * C) * ((Real.sqrt h)⁻¹ * |g h|)
  have hD : IntervalIntegrable D volume 0 s := hgi.const_mul (B * C)
  have hm (y : ℝ) : Measurable (fun h ↦ Q h * stefanSource k d g y h) :=
    hQm.mul (measurable_stefanSource hdm hgm y)
  have hb (y h : ℝ) (hh : h ∈ Ioc 0 s) : ‖Q h * stefanSource k d g y h‖ ≤ D h := by
    rw [Real.norm_eq_abs, stefanSource, abs_mul, abs_mul, abs_of_nonneg (stefanGaussian_nonneg _ _ _)]
    calc
      _ ≤ B * ((C * (Real.sqrt h)⁻¹) * |g h|) :=
        mul_le_mul (hQ h hh) (mul_le_mul_of_nonneg_right
          (stefanGaussian_le_of_time_le _ hk hh.1 le_rfl) (abs_nonneg _))
          (mul_nonneg (stefanGaussian_nonneg _ _ _) (abs_nonneg _)) hB
      _ = _ := by dsimp [D]; ring
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le]
    refine hD.1.mono' (hm y).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    exact hb y h hh
  · refine intervalIntegral.continuousAt_of_dominated_interval
      (Eventually.of_forall fun y ↦ (hm y).aestronglyMeasurable) ?_ hD ?_
    · exact Eventually.of_forall fun y ↦ ae_of_all _ fun h hh ↦ hb y h (by rwa [uIoc_of_le hs.le] at hh)
    · refine ae_of_all _ fun h _ ↦ ?_
      have hc : Continuous (fun y : ℝ ↦ Q h * stefanSource k d g y h) := by
        unfold stefanSource stefanGaussian heatGaussian
        fun_prop
      exact hc.continuousAt

/-- The regular part of the spatial derivative trace, before adding the
one-sided Gaussian mass at zero elapsed time. -/
noncomputable def stefanTraceRegular (k s center : ℝ) (d g : ℝ → ℝ) : ℝ :=
  -((center + (k - 1) * s) / (2 * s)) * stefanGaussian k s center -
    k * ∫ h in (0 : ℝ)..s, stefanScaledShift k d h * stefanSource k d g 0 h

/-- The right spatial derivative limit of the velocity profile. The Gaussian
concentrates on the current boundary velocity with half its total jump. -/
private theorem tendsto_deriv_stefanProfile_right {k s center B : ℝ} {d g : ℝ → ℝ}
    (hk : 0 ≤ k) (hs : 0 < s) (hB : 0 ≤ B) (hdm : Measurable d) (hgm : Measurable g)
    (hD : ∀ h ∈ Ioc 0 s, |d h + (k - 1) * h| ≤ B * h)
    (hloc : ∃ δ ∈ Ioc 0 s, δ ≤ 1 ∧ ∃ M ≥ 0, ∀ h ∈ Ioc 0 δ, |g h| ≤ M)
    (hmean : ∀ ε > 0, ∃ δ ∈ Ioc 0 s, ∀ t ∈ Icc 0 δ,
      (∫ h in (0 : ℝ)..t, |g h - g 0|) ≤ ε * t)
    (hgi : ∀ δ, 0 < δ → δ ≤ s → IntervalIntegrable (fun h ↦ |g h|) volume δ s) :
    Tendsto (deriv (stefanProfile k s center d g)) (𝓝[>] 0)
      (𝓝 (stefanTraceRegular k s center d g - k * (g 0 / 2))) ∧
      (∀ y > 0, DifferentiableAt ℝ (stefanProfile k s center d g) y) ∧
      ContinuousAt (stefanProfile k s center d g) 0 := by
  let Q := stefanScaledShift k d
  have hQm : Measurable Q := by unfold Q stefanScaledShift; fun_prop
  have hQ (h : ℝ) (hh : h ∈ Ioc 0 s) : |Q h| ≤ B := by
    dsimp [Q, stefanScaledShift]
    rw [abs_div, abs_of_pos (mul_pos (by norm_num) hh.1)]
    exact (div_le_iff₀ (mul_pos (by norm_num) hh.1)).2
      ((hD h hh).trans (by nlinarith [mul_nonneg hB hh.1.le]))
  obtain ⟨δ, ⟨hδ, hδs⟩, hδ₁, M, hM, hG⟩ := hloc
  have hI := intervalIntegrable_stefanLayerTime hgm hδ hδs hG (hgi δ hδ hδs)
  have hR := stefanLayer_regular hk hs hB hQm hdm hgm hQ hI.2
  let J := stefanJumpCoefficient k Q g
  have hgi' : IntervalIntegrable g volume 0 s :=
    (IntervalIntegrable.intervalIntegrable_norm_iff hgm.aestronglyMeasurable).mp
      (by simpa only [Real.norm_eq_abs] using hI.1)
  have hJ := tendsto_stefanJumpCoefficient_at_lebesguePoint hk hs hB hM hQm hgm
    (fun h hh ↦ hQ h ⟨hh.1, hh.2.le⟩) hδ hδs hG hgi' hmean
  let A := fun y ↦ -((center + y + (k - 1) * s) / (2 * s)) * stefanGaussian k s (center + y)
  have hA : Continuous A := by dsimp [A, stefanGaussian, heatGaussian]; fun_prop
  have hAL := (hA.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
  have hRL := (hR.2.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
  have hT := hAL.sub ((hRL.add hJ).const_mul k)
  have he : A 0 - k * ((∫ h in (0 : ℝ)..s, Q h * stefanSource k d g 0 h) + g 0 / 2) =
      stefanTraceRegular k s center d g - k * (g 0 / 2) := by
    simp only [A, stefanTraceRegular, Q, add_zero]
    ring
  rw [he] at hT
  have hformula (y : ℝ) (hy : 0 < y) : HasDerivAt (stefanProfile k s center d g)
      (A y - k * ((∫ h in (0 : ℝ)..s, Q h * stefanSource k d g y h) +
        ∫ h in (0 : ℝ)..s, gaussianTimeWeight y h * J y h)) y := by
    have hnear := hasDerivAt_stefanSource_integral_near hk hB hδ hδ₁ hy hdm hgm
      (fun h hh ↦ hD h ⟨hh.1, hh.2.trans hδs⟩) hG
    have hfar := hasDerivAt_stefanSource_integral_far (y := y) hk hδ hδs hdm hgm (hgi δ hδ hδs)
    let dx := fun h ↦ -((y + d h + (k - 1) * h) / (2 * h)) * stefanSource k d g y h
    have hsplit (x : ℝ) : (∫ h in (0 : ℝ)..s, stefanSource k d g x h) =
        (∫ h in (0 : ℝ)..δ, stefanSource k d g x h) + ∫ h in δ..s, stefanSource k d g x h :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_stefanSource_near hk hδ.le hdm hgm hG)
        (intervalIntegrable_stefanSource_far hk hδ hδs hdm hgm (hgi δ hδ hδs))).symm
    have hAd : HasDerivAt (fun x ↦ stefanGaussian k s (center + x)) (A y) y := by
      simpa only [A, mul_one, Function.comp_def] using
        (hasDerivAt_stefanGaussian_space k s (center + y)).comp y ((hasDerivAt_id y).const_add center)
    have hprof : HasDerivAt (stefanProfile k s center d g)
        (A y + k * ((∫ h in (0 : ℝ)..δ, dx h) + ∫ h in δ..s, dx h)) y :=
      (hAd.add ((hnear.2.add hfar.2).const_mul k)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp only [stefanProfile, hsplit x, Pi.add_apply])
    refine hprof.congr_deriv ?_
    rw [intervalIntegral.integral_add_adjacent_intervals hnear.1 hfar.1]
    have hdx (h : ℝ) (hh : h ∈ Ioo 0 s) :
        dx h = -(Q h * stefanSource k d g y h + gaussianTimeWeight y h * J y h) := by
      rw [gaussianTimeWeight, mul_assoc (y / (2 * h)) (heatGaussian h y)]
      change dx h = -(Q h * stefanSource k d g y h +
        y / (2 * h) * (heatGaussian h y * stefanJumpCoefficient k (stefanScaledShift k d) g y h))
      rw [← stefanSource_eq_jumpCoefficient hh.1]
      dsimp only [dx, Q, stefanScaledShift]
      ring
    have hJI : IntervalIntegrable (fun h ↦ gaussianTimeWeight y h * J y h) volume 0 s := by
      apply ((hnear.1.trans hfar.1).neg.sub (hR.1 y)).congr_uIoo
      rw [uIoo_of_le hs.le]
      intro h hh
      change -dx h - Q h * stefanSource k d g y h = _
      rw [hdx h hh]
      ring
    rw [intervalIntegral.integral_congr_Ioo_of_le hs.le hdx, intervalIntegral.integral_neg,
      intervalIntegral.integral_add (hR.1 y) hJI]
    ring

  refine ⟨hT.congr' ?_, fun y hy ↦ (hformula y hy).differentiableAt, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hformula y hy).deriv.symm
  · have hA₀ : Continuous (fun y ↦ stefanGaussian k s (center + y)) := by
      unfold stefanGaussian heatGaussian
      fun_prop
    have hV := (stefanLayer_regular (Q := fun _ ↦ 1) hk hs zero_le_one measurable_const hdm hgm
      (by simp) hI.2).2
    unfold stefanProfile
    simpa only [Pi.add_def, one_mul] using hA₀.continuousAt.add (hV.const_mul k)

private theorem stefanGaussian_reflect (k h x : ℝ) :
    stefanGaussian k h (-x - 2 * (k - 1) * h) = stefanGaussian k h x := by
  rw [stefanGaussian, stefanGaussian,
    show -x - 2 * (k - 1) * h + (k - 1) * h = -(x + (k - 1) * h) by ring,
    heatGaussian_neg]

/-- When the same velocity formula vanishes on the stopping side, the
Gaussian jump determines the inward derivative and its right limit. -/
theorem stefanProfile_inward_trace_at_lebesguePoint {k s center B : ℝ} {d g : ℝ → ℝ}
    (hk : 0 ≤ k) (hs : 0 < s) (hB : 0 ≤ B) (hdm : Measurable d) (hgm : Measurable g)
    (hD : ∀ h ∈ Ioc 0 s, |d h + (k - 1) * h| ≤ B * h)
    (hloc : ∃ δ ∈ Ioc 0 s, δ ≤ 1 ∧ ∃ M ≥ 0, ∀ h ∈ Ioc 0 δ, |g h| ≤ M)
    (hmean : ∀ ε > 0, ∃ δ ∈ Ioc 0 s, ∀ t ∈ Icc 0 δ,
      (∫ h in (0 : ℝ)..t, |g h - g 0|) ≤ ε * t)
    (hgi : ∀ δ, 0 < δ → δ ≤ s → IntervalIntegrable (fun h ↦ |g h|) volume δ s)
    (hstop : ∀ y < 0, stefanProfile k s center d g y = 0) :
    stefanProfile k s center d g 0 = 0 ∧
      Tendsto (deriv (stefanProfile k s center d g)) (𝓝[>] 0) (𝓝 (-k * g 0)) ∧
      HasDerivWithinAt (stefanProfile k s center d g) (-k * g 0) (Ici 0) 0 ∧
      stefanTraceRegular k s center d g = -k * (g 0 / 2) := by
  let d' := fun h ↦ -d h - 2 * (k - 1) * h
  let c' := -center - 2 * (k - 1) * s
  have hdm' : Measurable d' := by unfold d'; fun_prop
  have hd' (h : ℝ) : d' h + (k - 1) * h = -(d h + (k - 1) * h) := by dsimp [d']; ring
  have hsrc (y h : ℝ) : stefanSource k d' g y h = stefanSource k d g (-y) h := by
    rw [stefanSource, stefanSource,
      show y + d' h = -(-y + d h) - 2 * (k - 1) * h by dsimp [d']; ring,
      stefanGaussian_reflect]
  have hreflection (y : ℝ) : stefanProfile k s c' d' g y = stefanProfile k s center d g (-y) := by
    rw [stefanProfile, stefanProfile,
      show c' + y = -(center + -y) - 2 * (k - 1) * s by dsimp [c']; ring,
      stefanGaussian_reflect]
    simp only [hsrc]
  have hRight := tendsto_deriv_stefanProfile_right (center := center) hk hs hB hdm hgm hD hloc hmean hgi
  have hLeft := tendsto_deriv_stefanProfile_right (center := c') hk hs hB hdm' hgm
    (fun h hh ↦ by rw [hd', abs_neg]; exact hD h hh) hloc hmean hgi
  have hconst : Tendsto (deriv (stefanProfile k s c' d' g)) (𝓝[>] 0) (𝓝 0) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hEq : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 y] stefanProfile k s c' d' g := by
      filter_upwards [Ioi_mem_nhds (show 0 < y from hy)] with z hz
      rw [hreflection, hstop (-z) (neg_lt_zero.mpr hz)]
    exact ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hEq.symm).deriv.symm
  have hL := tendsto_nhds_unique hLeft.1 hconst
  have hR : stefanTraceRegular k s c' d' g = -stefanTraceRegular k s center d g := by
    have hQ (h : ℝ) : stefanScaledShift k d' h = -stefanScaledShift k d h := by
      rw [stefanScaledShift, hd', neg_div, ← stefanScaledShift]
    have hc : c' + (k - 1) * s = -(center + (k - 1) * s) := by dsimp [c']; ring
    rw [stefanTraceRegular, stefanTraceRegular, hc, neg_div, neg_neg]
    dsimp only [c']
    rw [stefanGaussian_reflect]
    simp only [hsrc, neg_zero, hQ, neg_mul, intervalIntegral.integral_neg]
    ring
  have hlim : Tendsto (deriv (stefanProfile k s center d g)) (𝓝[>] 0) (𝓝 (-k * g 0)) := by
    rw [hR] at hL
    convert hRight.1 using 2
    linarith
  have hzero : stefanProfile k s center d g 0 = 0 := by
    apply tendsto_nhds_unique (hRight.2.2.continuousWithinAt (s := Iio (0 : ℝ))).tendsto
    apply (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[<] 0) (𝓝 0)).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hstop y hy).symm
  have hReg : stefanTraceRegular k s center d g = -k * (g 0 / 2) := by
    rw [hR] at hL
    linarith
  refine ⟨hzero, hlim, ?_, hReg⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  have hT : Tendsto (stefanProfile k s center d g) (𝓝[>] 0) (𝓝 0) := by
    have ht := (hRight.2.2.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
    rwa [hzero] at ht
  have hI : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hfd : ∀ᶠ y : ℝ in 𝓝[>] 0,
      HasDerivAt (stefanProfile k s center d g) (deriv (stefanProfile k s center d g) y) y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hRight.2.1 y hy).hasDerivAt
  have hDQ := HasDerivAt.lhopital_zero_nhdsGT hfd
    (Eventually.of_forall hasDerivAt_id) (Eventually.of_forall (fun _ ↦ one_ne_zero)) hT hI
    (show Tendsto (fun x ↦ deriv (stefanProfile k s center d g) x / 1) (𝓝[>] 0)
      (𝓝 (-k * g 0)) by simpa only [div_one] using hlim)
  have he : slope (stefanProfile k s center d g) 0 = fun y ↦ stefanProfile k s center d g y / y := by
    funext y
    rw [slope_def_field, hzero, sub_zero, sub_zero]
  rw [he]
  exact hDQ

private theorem stefan_localMeans_of_continuousWithinAt {s : ℝ} {g : ℝ → ℝ}
    (hs : 0 < s) (hgm : Measurable g) (hgc : ContinuousWithinAt g (Ici 0) 0) :
    (∃ δ ∈ Ioc 0 s, δ ≤ 1 ∧ ∃ M ≥ 0, ∀ h ∈ Ioc 0 δ, |g h| ≤ M) ∧
      (∀ ε > 0, ∃ δ ∈ Ioc 0 s, ∀ t ∈ Icc 0 δ,
        (∫ h in (0 : ℝ)..t, |g h - g 0|) ≤ ε * t) := by
  have hclose (η : ℝ) (hη : 0 < η) : ∃ δ ∈ Ioc 0 s, δ ≤ 1 ∧
      ∀ h ∈ Icc 0 δ, |g h - g 0| ≤ η := by
    obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp hgc η hη
    let δ := min (min (r / 2) s) 1
    refine ⟨δ, ⟨lt_min (lt_min (by positivity) hs) zero_lt_one,
      (min_le_left _ _).trans (min_le_right _ _)⟩, min_le_right _ _, ?_⟩
    intro h hh
    have hrad : h < r := (hh.2.trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt (by linarith)
    have hdist : dist h 0 < r := by simpa [Real.dist_eq, abs_of_nonneg hh.1] using hrad
    simpa only [Real.dist_eq] using (hball hh.1 hdist).le
  obtain ⟨δ₀, hδ₀, hδ₀₁, hclose₀⟩ := hclose 1 zero_lt_one
  have hloc : ∃ δ ∈ Ioc 0 s, δ ≤ 1 ∧ ∃ M ≥ 0, ∀ h ∈ Ioc 0 δ, |g h| ≤ M := by
    refine ⟨δ₀, hδ₀, hδ₀₁, |g 0| + 1, by positivity, fun h hh ↦ ?_⟩
    grw [← sub_add_cancel (g h) (g 0), abs_add_le, hclose₀ h ⟨hh.1.le, hh.2⟩, add_comm]
  have hmean : ∀ ε > 0, ∃ δ ∈ Ioc 0 s, ∀ t ∈ Icc 0 δ,
      (∫ h in (0 : ℝ)..t, |g h - g 0|) ≤ ε * t := by
    intro ε hε
    obtain ⟨δ, hδ, _, hclose'⟩ := hclose ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have hb (h : ℝ) (hh : h ∈ Ioc 0 t) : |g h - g 0| ≤ ε := hclose' h ⟨hh.1.le, hh.2.trans ht.2⟩
    have hi : IntervalIntegrable (fun h ↦ |g h - g 0|) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      have hm : Measurable (fun h ↦ |g h - g 0|) := by
        simpa only [Real.norm_eq_abs] using (hgm.sub_const (g 0)).norm
      refine (intervalIntegrable_const (μ := volume) (a := 0) (b := t) (c := ε)).1.mono'
        hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
      simpa only [Real.norm_eq_abs, abs_abs] using hb h hh
    have h := intervalIntegral.integral_mono_on_of_le_Ioo ht.1 hi intervalIntegrable_const
      (fun h hh ↦ hb h ⟨hh.1, hh.2.le⟩)
    simpa [mul_comm] using h
  exact ⟨hloc, hmean⟩

/-- At a continuous elapsed-time velocity, the one-sided Lebesgue-point
conditions follow from continuity at zero. -/
theorem stefanProfile_inward_trace {k s center B : ℝ} {d g : ℝ → ℝ}
    (hk : 0 ≤ k) (hs : 0 < s) (hB : 0 ≤ B) (hdm : Measurable d) (hgm : Measurable g)
    (hD : ∀ h ∈ Ioc 0 s, |d h + (k - 1) * h| ≤ B * h)
    (hgc : ContinuousWithinAt g (Ici 0) 0)
    (hgi : ∀ δ, 0 < δ → δ ≤ s → IntervalIntegrable (fun h ↦ |g h|) volume δ s)
    (hstop : ∀ y < 0, stefanProfile k s center d g y = 0) :
    stefanProfile k s center d g 0 = 0 ∧
      Tendsto (deriv (stefanProfile k s center d g)) (𝓝[>] 0) (𝓝 (-k * g 0)) ∧
      HasDerivWithinAt (stefanProfile k s center d g) (-k * g 0) (Ici 0) 0 := by
  obtain ⟨hloc, hmean⟩ := stefan_localMeans_of_continuousWithinAt hs hgm hgc
  obtain ⟨hzero, hlim, htrace, _⟩ :=
    stefanProfile_inward_trace_at_lebesguePoint hk hs hB hdm hgm hD hloc hmean hgi hstop
  exact ⟨hzero, hlim, htrace⟩

/-- The Gaussian velocity layer with killing rate one and an arbitrary free
spatial profile at the observation time. -/
noncomputable def stefanProfileWithFree (s : ℝ) (f d g : ℝ → ℝ) (y : ℝ) : ℝ :=
  f y + ∫ h in (0 : ℝ)..s, stefanSource 1 d g y h

/-- The ordinary spatial derivative part of the modified profile's wall trace. -/
noncomputable def stefanRegularWithFree (s : ℝ) (f d g : ℝ → ℝ) : ℝ :=
  deriv f 0 + stefanTraceRegular 1 s 0 d g

set_option maxHeartbeats 800000 in
private theorem tendsto_deriv_stefanProfileWithFree_right {s B : ℝ} {f d g : ℝ → ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (hdm : Measurable d) (hgm : Measurable g)
    (hD : ∀ h ∈ Ioc 0 s, |d h| ≤ B * h) (hf : Differentiable ℝ f)
    (hfc : ContinuousAt (deriv f) 0)
    (hloc : ∃ δ ∈ Ioc 0 s, δ ≤ 1 ∧ ∃ M ≥ 0, ∀ h ∈ Ioc 0 δ, |g h| ≤ M)
    (hmean : ∀ ε > 0, ∃ δ ∈ Ioc 0 s, ∀ t ∈ Icc 0 δ,
      (∫ h in (0 : ℝ)..t, |g h - g 0|) ≤ ε * t)
    (hgi : ∀ δ, 0 < δ → δ ≤ s → IntervalIntegrable (fun h ↦ |g h|) volume δ s) :
    Tendsto (deriv (stefanProfileWithFree s f d g)) (𝓝[>] 0)
      (𝓝 (stefanRegularWithFree s f d g - g 0 / 2)) ∧
      (∀ y > 0, DifferentiableAt ℝ (stefanProfileWithFree s f d g) y) ∧
      ContinuousAt (stefanProfileWithFree s f d g) 0 := by
  let A := stefanProfile 1 s 0 d g
  let B₀ := stefanGaussian 1 s
  let L := stefanProfileWithFree s f d g
  have hA := tendsto_deriv_stefanProfile_right (k := 1) (center := 0) zero_le_one hs hB hdm hgm
    (by simpa only [sub_self, zero_mul, add_zero] using hD) hloc hmean hgi
  have hB₀ (y : ℝ) : HasDerivAt B₀ (-(y / (2 * s)) * B₀ y) y := by
    simpa only [B₀, sub_self, zero_mul, add_zero] using hasDerivAt_stefanGaussian_space 1 s y
  have hBc : ContinuousAt (deriv B₀) 0 := by
    have he : deriv B₀ = fun y ↦ -(y / (2 * s)) * B₀ y := funext fun y ↦ (hB₀ y).deriv
    rw [he]
    exact ((continuous_id.div_const (2 * s)).neg.continuousAt).mul (hB₀ 0).continuousAt
  have hBzero : deriv B₀ 0 = 0 := by rw [(hB₀ 0).deriv, zero_div, neg_zero, zero_mul]
  have he : L = fun y ↦ f y + (A y - B₀ y) := by
    funext y
    simp only [L, A, B₀, stefanProfileWithFree, stefanProfile, zero_add, one_mul, add_sub_cancel_left]
  have hD₀ (y : ℝ) (hy : 0 < y) : HasDerivAt L (deriv f y + (deriv A y - deriv B₀ y)) y := by
    rw [he]
    exact (hf y).hasDerivAt.add ((hA.2.1 y hy).hasDerivAt.sub (hB₀ y).differentiableAt.hasDerivAt)
  have hT := (hfc.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto.add
    (hA.1.sub (hBc.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto)
  have hlim : Tendsto (deriv L) (𝓝[>] (0 : ℝ))
      (𝓝 (stefanRegularWithFree s f d g - g 0 / 2)) := by
    have hv : deriv f 0 + (stefanTraceRegular 1 s 0 d g - 1 * (g 0 / 2) - deriv B₀ 0) =
        stefanRegularWithFree s f d g - g 0 / 2 := by rw [hBzero, stefanRegularWithFree]; ring
    rw [hv] at hT
    apply hT.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
    exact (hD₀ y hy).deriv.symm
  refine ⟨hlim, fun y hy ↦ (hD₀ y hy).differentiableAt, ?_⟩
  change ContinuousAt L 0
  rw [he]
  exact (hf 0).continuousAt.add (hA.2.2.sub (hB₀ 0).continuousAt)

set_option maxHeartbeats 800000 in
/-- The Gaussian jump with a smooth free term. Vanishing on the stopped side
identifies the regular trace and the inward derivative. -/
theorem stefanProfileWithFree_inward_trace_at_lebesguePoint {s B : ℝ} {f d g : ℝ → ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (hdm : Measurable d) (hgm : Measurable g)
    (hD : ∀ h ∈ Ioc 0 s, |d h| ≤ B * h) (hf : Differentiable ℝ f)
    (hfc : ContinuousAt (deriv f) 0)
    (hloc : ∃ δ ∈ Ioc 0 s, δ ≤ 1 ∧ ∃ M ≥ 0, ∀ h ∈ Ioc 0 δ, |g h| ≤ M)
    (hmean : ∀ ε > 0, ∃ δ ∈ Ioc 0 s, ∀ t ∈ Icc 0 δ,
      (∫ h in (0 : ℝ)..t, |g h - g 0|) ≤ ε * t)
    (hgi : ∀ δ, 0 < δ → δ ≤ s → IntervalIntegrable (fun h ↦ |g h|) volume δ s)
    (hstop : ∀ y < 0, stefanProfileWithFree s f d g y = 0) :
    stefanProfileWithFree s f d g 0 = 0 ∧
      Tendsto (deriv (stefanProfileWithFree s f d g)) (𝓝[>] 0) (𝓝 (-g 0)) ∧
      HasDerivWithinAt (stefanProfileWithFree s f d g) (-g 0) (Ici 0) 0 ∧
      stefanRegularWithFree s f d g = -(g 0 / 2) := by
  let d' := fun h ↦ -d h
  let f' := fun y ↦ f (-y)
  have hdm' : Measurable d' := hdm.neg
  have hf' : Differentiable ℝ f' := hf.comp differentiable_neg
  have hfc' : ContinuousAt (deriv f') 0 := by
    have he : deriv f' = fun y ↦ -deriv f (-y) := funext fun y ↦ deriv_comp_neg _ y
    rw [he]
    exact (hfc.comp_of_eq continuous_neg.continuousAt (neg_zero)).neg
  have hsrc (y h : ℝ) : stefanSource 1 d' g y h = stefanSource 1 d g (-y) h := by
    rw [stefanSource, stefanSource,
      show y + d' h = -(-y + d h) - 2 * ((1 : ℝ) - 1) * h by dsimp [d']; ring,
      stefanGaussian_reflect]
  have hreflect (y : ℝ) : stefanProfileWithFree s f' d' g y = stefanProfileWithFree s f d g (-y) := by
    simp only [stefanProfileWithFree, f', hsrc]
  have hRight := tendsto_deriv_stefanProfileWithFree_right hs hB hdm hgm hD hf hfc hloc hmean hgi
  have hLeft := tendsto_deriv_stefanProfileWithFree_right hs hB hdm' hgm
    (fun h hh ↦ by simpa only [d', abs_neg] using hD h hh) hf' hfc' hloc hmean hgi
  have hconst : Tendsto (deriv (stefanProfileWithFree s f' d' g)) (𝓝[>] 0) (𝓝 0) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have he : stefanProfileWithFree s f' d' g =ᶠ[𝓝 y] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (show 0 < y from hy)] with z hz
      rw [hreflect, hstop (-z) (neg_lt_zero.mpr hz)]
    exact ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq he).deriv.symm
  have hLeftEq := tendsto_nhds_unique hLeft.1 hconst
  have hReg : stefanRegularWithFree s f' d' g = -stefanRegularWithFree s f d g := by
    have hQ (h : ℝ) : stefanScaledShift 1 d' h = -stefanScaledShift 1 d h := by
      unfold stefanScaledShift
      simp only [sub_self, zero_mul, add_zero, d', neg_div]
    simp only [stefanRegularWithFree, f', deriv_comp_neg, neg_zero, stefanTraceRegular, hQ, hsrc,
      neg_mul, intervalIntegral.integral_neg, sub_self, zero_mul, add_zero, zero_div, zero_sub, one_mul]
    ring
  rw [hReg] at hLeftEq
  have hRegEq : stefanRegularWithFree s f d g = -(g 0 / 2) := by linarith
  have hlim : Tendsto (deriv (stefanProfileWithFree s f d g)) (𝓝[>] 0) (𝓝 (-g 0)) := by
    convert hRight.1 using 2
    linarith only [hRegEq]
  have hzero : stefanProfileWithFree s f d g 0 = 0 := by
    apply tendsto_nhds_unique (hRight.2.2.continuousWithinAt (s := Iio (0 : ℝ))).tendsto
    apply (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[<] 0) (𝓝 0)).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hstop y hy).symm
  refine ⟨hzero, hlim, ?_, hRegEq⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  have hT : Tendsto (stefanProfileWithFree s f d g) (𝓝[>] 0) (𝓝 0) := by
    have h := (hRight.2.2.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
    rwa [hzero] at h
  have hfd : ∀ᶠ y : ℝ in 𝓝[>] 0,
      HasDerivAt (stefanProfileWithFree s f d g) (deriv (stefanProfileWithFree s f d g) y) y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hRight.2.1 y hy).hasDerivAt
  have hDQ := HasDerivAt.lhopital_zero_nhdsGT hfd (Eventually.of_forall hasDerivAt_id)
    (Eventually.of_forall (fun _ ↦ one_ne_zero)) hT (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from
      nhdsWithin_le_nhds) (show Tendsto (fun y ↦ deriv (stefanProfileWithFree s f d g) y / 1)
        (𝓝[>] 0) (𝓝 (-g 0)) by simpa only [div_one] using hlim)
  have he : slope (stefanProfileWithFree s f d g) 0 = fun y ↦ stefanProfileWithFree s f d g y / y := by
    funext y
    rw [slope_def_field, hzero, sub_zero, sub_zero]
  rw [he]
  exact hDQ

/-- The inward weighted trace when the elapsed source density is continuous
at the wall time. -/
theorem stefanProfileWithFree_inward_trace {s B : ℝ} {f d g : ℝ → ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (hdm : Measurable d) (hgm : Measurable g)
    (hD : ∀ h ∈ Ioc 0 s, |d h| ≤ B * h) (hf : Differentiable ℝ f)
    (hfc : ContinuousAt (deriv f) 0) (hgc : ContinuousWithinAt g (Ici 0) 0)
    (hgi : ∀ δ, 0 < δ → δ ≤ s → IntervalIntegrable (fun h ↦ |g h|) volume δ s)
    (hstop : ∀ y < 0, stefanProfileWithFree s f d g y = 0) :
    stefanProfileWithFree s f d g 0 = 0 ∧
      Tendsto (deriv (stefanProfileWithFree s f d g)) (𝓝[>] 0) (𝓝 (-g 0)) ∧
      HasDerivWithinAt (stefanProfileWithFree s f d g) (-g 0) (Ici 0) 0 := by
  obtain ⟨hloc, hmean⟩ := stefan_localMeans_of_continuousWithinAt hs hgm hgc
  obtain ⟨hzero, hlim, hderiv, _⟩ := stefanProfileWithFree_inward_trace_at_lebesguePoint hs hB hdm hgm hD hf hfc
    hloc hmean hgi hstop
  exact ⟨hzero, hlim, hderiv⟩

end AmericanPut
