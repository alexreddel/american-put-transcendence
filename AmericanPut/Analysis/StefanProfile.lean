import AmericanPut.Analysis.StefanPotential
import AmericanPut.Analysis.LogStockBoundary

/-!
# Uniform real profile bounds from the drifted Gaussian formula

The estimate separates short elapsed times with a bounded boundary
velocity from the remaining times controlled by its total variation.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Interval

/-- The spatial profile given by the Section 2 Gaussian representation of
the time derivative. The coordinate `y` is measured from the boundary. -/
noncomputable def stefanProfile (k s center : ℝ) (d g : ℝ → ℝ) (y : ℝ) : ℝ :=
  stefanGaussian k s (center + y) + k * ∫ h in (0 : ℝ)..s, stefanSource k d g y h

/-- Bounds for the profile itself and its spatial derivative. The displacement
and velocity are given as elapsed-time functions. -/
theorem stefanProfile_bounds {k s center δ B M V y : ℝ} {d g : ℝ → ℝ}
    (hk : 0 ≤ k) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hs : δ ≤ s)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hy : 0 < y)
    (hdm : Measurable d) (hgm : Measurable g)
    (hD : ∀ h ∈ Ioc 0 δ, |d h + (k - 1) * h| ≤ B * h)
    (hG : ∀ h ∈ Ioc 0 δ, |g h| ≤ M)
    (hgi : IntervalIntegrable (fun h ↦ |g h|) volume δ s)
    (hV : (∫ h in δ..s, |g h|) ≤ V) :
    |stefanProfile k s center d g y| ≤
      ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt δ)⁻¹) * (1 + k * V) +
        k * ((Real.sqrt (4 * Real.pi))⁻¹ * M) * (2 * Real.sqrt δ) ∧
    DifferentiableAt ℝ (stefanProfile k s center d g) y ∧
    |deriv (stefanProfile k s center d g) y| ≤
      ((Real.sqrt (4 * Real.pi))⁻¹ / δ) * (1 + k * V) +
        k * (M * Real.exp (B ^ 2 / 4) *
          (Real.sqrt 2 + (B / Real.sqrt (4 * Real.pi)) * Real.sqrt δ)) := by
  let C₀ : ℝ := (Real.sqrt (4 * Real.pi))⁻¹
  let K₀ : ℝ := C₀ * (Real.sqrt δ)⁻¹
  let K₁ : ℝ := C₀ / δ
  let A₀ : ℝ := (C₀ * M) * (2 * Real.sqrt δ)
  let A₁ : ℝ := M * Real.exp (B ^ 2 / 4) *
    (Real.sqrt 2 + (B / Real.sqrt (4 * Real.pi)) * Real.sqrt δ)
  let dx (x h : ℝ) := -((x + d h + (k - 1) * h) / (2 * h)) * stefanSource k d g x h
  have hnear₀ (x : ℝ) : IntervalIntegrable (stefanSource k d g x) volume 0 δ :=
    intervalIntegrable_stefanSource_near hk hδ.le hdm hgm hG
  have hfar₀ (x : ℝ) : IntervalIntegrable (stefanSource k d g x) volume δ s :=
    intervalIntegrable_stefanSource_far hk hδ hs hdm hgm hgi
  have hIntegral (x : ℝ) : (∫ h in (0 : ℝ)..s, stefanSource k d g x h) =
      (∫ h in (0 : ℝ)..δ, stefanSource k d g x h) + ∫ h in δ..s, stefanSource k d g x h :=
    (intervalIntegral.integral_add_adjacent_intervals (hnear₀ x) (hfar₀ x)).symm
  have hn₀ : |∫ h in (0 : ℝ)..δ, stefanSource k d g y h| ≤ A₀ := by
    rw [← Real.norm_eq_abs]
    have hbound := (intervalIntegrable_inv_sqrt_of_nonneg hδ.le).const_mul (C₀ * M)
    refine (intervalIntegral.norm_integral_le_of_norm_le hδ.le
      (Eventually.of_forall fun h hh ↦ (Real.norm_eq_abs _).trans_le
        (norm_stefanSource_le_sqrt y hk hh.1 (hG h hh))) hbound).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_of_nonneg hδ.le]
  have hf₀ : |∫ h in δ..s, stefanSource k d g y h| ≤ K₀ * V := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ h in δ..s, K₀ * |g h| := by
        apply intervalIntegral.norm_integral_le_of_norm_le hs _ (hgi.const_mul K₀)
        refine Eventually.of_forall fun h hh ↦ ?_
        rw [Real.norm_eq_abs, stefanSource, abs_mul, abs_of_nonneg (stefanGaussian_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_right (stefanGaussian_le_of_time_le _ hk hδ hh.1.le) (abs_nonneg _)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left hV (by dsimp [K₀, C₀]; positivity)
  have hn₁ : |∫ h in (0 : ℝ)..δ, dx y h| ≤ A₁ :=
    norm_stefanSource_deriv_integral_near_le hk hB hM hδ hδ₁ hy hD hG
  have hf₁ : |∫ h in δ..s, dx y h| ≤ K₁ * V := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ h in δ..s, K₁ * |g h| := by
        apply intervalIntegral.norm_integral_le_of_norm_le hs _ (hgi.const_mul K₁)
        refine Eventually.of_forall fun h hh ↦ ?_
        have hd := abs_deriv_stefanGaussian_le_of_time_le (y + d h) hk hδ hh.1.le
        rw [(hasDerivAt_stefanGaussian_space k h _).deriv] at hd
        simpa only [dx, Real.norm_eq_abs, stefanSource, ← mul_assoc, abs_mul] using
          mul_le_mul_of_nonneg_right hd (abs_nonneg (g h))
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left hV (by dsimp [K₁, C₀]; positivity)
  have hst : HasDerivAt (fun x ↦ stefanGaussian k s (center + x))
      (-((center + y + (k - 1) * s) / (2 * s)) * stefanGaussian k s (center + y)) y := by
    have htrans : HasDerivAt (fun x : ℝ ↦ center + x) 1 y :=
      (hasDerivAt_id y).const_add center
    have hd := (hasDerivAt_stefanGaussian_space k s (center + y)).comp y htrans
    have hd' : HasDerivAt (fun x ↦ stefanGaussian k s (center + x))
        ((-((center + y + (k - 1) * s) / (2 * s)) * stefanGaussian k s (center + y)) * 1) y := hd
    rwa [mul_one] at hd'
  have hdd := (hasDerivAt_stefanSource_integral_near hk hB hδ hδ₁ hy hdm hgm hD hG).2
  have hdf := (hasDerivAt_stefanSource_integral_far (y := y) hk hδ hs hdm hgm hgi).2
  have hprof := hst.add ((hdd.add hdf).const_mul k)
  have hprof' : HasDerivAt (stefanProfile k s center d g)
      ((-((center + y + (k - 1) * s) / (2 * s)) * stefanGaussian k s (center + y)) +
        k * ((∫ h in (0 : ℝ)..δ, dx y h) + ∫ h in δ..s, dx y h)) y :=
    hprof.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      change stefanGaussian k s (center + x) + k * (∫ h in (0 : ℝ)..s, stefanSource k d g x h) = _
      rw [hIntegral]
      rfl)
  refine ⟨?_, hprof'.differentiableAt, ?_⟩
  · unfold stefanProfile
    rw [hIntegral]
    have hst₀ : |stefanGaussian k s (center + y)| ≤ K₀ := by
      rw [abs_of_nonneg (stefanGaussian_nonneg _ _ _)]
      exact stefanGaussian_le_of_time_le _ hk hδ hs
    calc
      _ ≤ K₀ + k * (A₀ + K₀ * V) := by
        refine (abs_add_le _ _).trans (add_le_add hst₀ ?_)
        rw [abs_mul, abs_of_nonneg hk]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hn₀ hf₀)) hk
      _ = _ := by dsimp [K₀, C₀, A₀]; ring
  · rw [hprof'.deriv]
    have hst₁ := abs_deriv_stefanGaussian_le_of_time_le (center + y) hk hδ hs
    rw [(hasDerivAt_stefanGaussian_space k s (center + y)).deriv] at hst₁
    calc
      _ ≤ K₁ + k * (A₁ + K₁ * V) := by
        refine (abs_add_le _ _).trans (add_le_add hst₁ ?_)
        rw [abs_mul, abs_of_nonneg hk]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hn₁ hf₁)) hk
      _ = _ := by dsimp [K₁, C₀, A₁]; ring


/-- The Section 2 Gaussian profile for the log-stock exercise boundary. -/
noncomputable def logStockStefanProfile (p : Parameters) (b : ℝ → ℝ) (k s : ℝ) : ℝ → ℝ :=
  let a := logStockBoundary p b
  stefanProfile k s (a s) (fun h ↦ a s - a (max (s - h) 0)) (fun h ↦ deriv a (s - h))

/-- A uniform bound on the log-boundary velocity on a positive time tail
gives bounds on the Gaussian profile and its spatial derivative. -/
theorem uniform_logStockStefanProfile_bounds_of_velocity_bound {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ (logStockBoundary p b) s)
    {ε k A : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) (hA : 0 ≤ A)
    (hVel : ∀ s ≥ ε, |deriv (logStockBoundary p b) s| ≤ A) :
    ∃ C ≥ (0 : ℝ), ∀ s ≥ 2 * ε, ∀ y > 0,
      |logStockStefanProfile p b k s y| ≤ C ∧
        DifferentiableAt ℝ (logStockStefanProfile p b k s) y ∧
      |deriv (logStockStefanProfile p b k s) y| ≤ C := by
  let a := logStockBoundary p b
  let δ : ℝ := min 1 ε
  let B := A + |k - 1|
  let V := -Real.log (perpetualBoundary p / p.strike)
  let C₀ := (Real.sqrt (4 * Real.pi))⁻¹
  let K₀ := C₀ * (Real.sqrt δ)⁻¹
  let K₁ := C₀ / δ
  let C := K₀ * (1 + k * V) + k * (C₀ * A) * (2 * Real.sqrt δ)
  let D := K₁ * (1 + k * V) +
    k * (A * Real.exp (B ^ 2 / 4) * (Real.sqrt 2 + (B / Real.sqrt (4 * Real.pi)) * Real.sqrt δ))
  have hδ : 0 < δ := lt_min (by norm_num) hε
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε := min_le_right _ _
  have hK : perpetualBoundary p ≤ p.strike :=
    (perpetualBoundary_le_boundary hb (t := 0) le_rfl).trans_eq hb.expiry
  have hB : 0 ≤ B := add_nonneg hA (abs_nonneg _)
  have hV : 0 ≤ V := neg_nonneg.mpr (Real.log_nonpos
    (div_nonneg (perpetualBoundary_pos p).le p.strike_pos.le)
    ((div_le_one p.strike_pos).mpr hK))
  refine ⟨max C D, le_trans (show 0 ≤ C by positivity) (le_max_left _ _), ?_⟩
  intro s hs y hy
  have hδεs : δ ≤ s := by linarith
  let d : ℝ → ℝ := fun h ↦ a s - a (max (s - h) 0)
  let g : ℝ → ℝ := fun h ↦ deriv a (s - h)
  have hdc : Continuous d := by
    have h := (continuousOn_logStockBoundary hb).comp_continuous
      (f := fun h : ℝ ↦ max (s - h) 0) (by fun_prop)
      (fun x ↦ mem_Ici.mpr (le_max_right (s - x) 0))
    exact continuous_const.sub h
  have hgm : Measurable g :=
    (measurable_deriv a).comp (measurable_const.sub measurable_id)
  have hD (h : ℝ) (hh : h ∈ Ioc 0 δ) : |d h + (k - 1) * h| ≤ B * h := by
    have hsmall : ε ≤ s - h := by linarith [hh.2]
    have hlarge : ε ≤ s := by linarith
    have hh₀ : 0 ≤ s - h := hε.le.trans hsmall
    have hd : |d h| ≤ A * h := by
      dsimp [d, a]
      rw [max_eq_left hh₀]
      have habs : s - (s - h) = h := by ring
      have h := (convex_Ici ε).norm_image_sub_le_of_norm_deriv_le
        (fun q hq ↦ hDiff q (hε.trans_le hq))
        (fun q hq ↦ (Real.norm_eq_abs _).trans_le (hVel q hq)) hsmall hlarge
      simpa only [Real.norm_eq_abs, habs, abs_of_pos hh.1] using h
    calc
      _ ≤ |d h| + |(k - 1) * h| := abs_add_le _ _
      _ ≤ A * h + |k - 1| * h := by rw [abs_mul, abs_of_pos hh.1]; exact add_le_add hd le_rfl
      _ = _ := by unfold B; ring
  have hg (h : ℝ) (hh : h ∈ Ioc 0 δ) : |g h| ≤ A := by
    have hsmall : ε ≤ s - h := by linarith [hh.2]
    exact hVel (s - h) hsmall
  have hVariation := intervalIntegrable_abs_deriv_logStockBoundary_of_differentiable hb hDiff
    (sub_nonneg.mpr hδεs)
  have hgi : IntervalIntegrable (fun h ↦ |g h|) volume δ s := by
    have hi := hVariation.1.comp_sub_left s
    rw [sub_zero, sub_sub_cancel] at hi
    exact hi.symm
  have hV' : (∫ h in δ..s, |g h|) ≤ V := by
    change (∫ h in δ..s, |deriv a (s - h)|) ≤ V
    rw [intervalIntegral.integral_comp_sub_left (fun h ↦ |deriv a h|) s, sub_self, hVariation.2]
    exact neg_le_neg (logStockBoundary_lower hb (sub_nonneg.mpr hδεs))
  have hp := stefanProfile_bounds (center := a s) hk hδ hδ₁ hδεs hB hA hy
    hdc.measurable hgm hD hg hgi hV'
  exact ⟨hp.1.trans (le_max_left _ _), hp.2.1, hp.2.2.trans (le_max_right _ _)⟩

/-- The Gaussian profile has uniform value and spatial derivative bounds
on every positive time tail of a differentiable convex exercise boundary. -/
theorem uniform_logStockStefanProfile_bounds {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hconv : ConvexOn ℝ (Ici (0 : ℝ)) b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    {ε k : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) :
    ∃ C ≥ (0 : ℝ), ∀ s ≥ 2 * ε, ∀ y > 0,
      |logStockStefanProfile p b k s y| ≤ C ∧
        DifferentiableAt ℝ (logStockStefanProfile p b k s) y ∧
      |deriv (logStockStefanProfile p b k s) y| ≤ C := by
  have hK : perpetualBoundary p ≤ p.strike :=
    (perpetualBoundary_le_boundary hb (t := 0) le_rfl).trans_eq hb.expiry
  apply uniform_logStockStefanProfile_bounds_of_velocity_bound hb
    (fun _ hs ↦ differentiableAt_logStockBoundary_of_stock hb hDiff hs) hε hk
    (div_nonneg (sub_nonneg.mpr hK) (mul_nonneg hε.le (perpetualBoundary_pos p).le))
  exact fun s hs ↦ norm_logStockBoundary_deriv_le hb hconv hε hs
    (hDiff s (hε.trans_le hs)).hasDerivAt

end AmericanPut
