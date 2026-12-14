import AmericanPut.Analysis.LogStockPremium
import AmericanPut.Analysis.StefanLayerRestart

/-!
# The exact log-stock velocity as a real heat potential

The pure-heat representation of the Gaussian layer applies to the
log-stock exercise curve. The explicit point-source terms are even in
the spatial coordinate.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Interval Topology

private noncomputable def clampedLogStockBoundary (p : Parameters) (b : ℝ → ℝ) (s : ℝ) : ℝ :=
  logStockBoundary p b (max s 0)

private theorem clampedLogStockBoundary_eq {p : Parameters} {b : ℝ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) : clampedLogStockBoundary p b s = logStockBoundary p b s := by
  rw [clampedLogStockBoundary, max_eq_left hs]

private theorem clampedLogStockBoundary_eventuallyEq {p : Parameters} {b : ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) : clampedLogStockBoundary p b =ᶠ[𝓝 s] logStockBoundary p b := by
  filter_upwards [Ioi_mem_nhds hs] with r hr
  exact clampedLogStockBoundary_eq (show 0 < r from hr).le

set_option maxHeartbeats 600000 in
private theorem logStockStefanProfile_eq_wholeLineLayer
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 0 < s) (k y : ℝ) :
    logStockStefanProfile p b k s y =
      stefanWholeLineLayer (clampedLogStockBoundary p b) (deriv (clampedLogStockBoundary p b)) k s y := by
  let a := logStockBoundary p b
  let A := clampedLogStockBoundary p b
  have h₀ : A 0 = 0 := (clampedLogStockBoundary_eq le_rfl).trans (logStockBoundary_zero hb)
  have hsA : A s = a s := clampedLogStockBoundary_eq hs.le
  unfold logStockStefanProfile stefanProfile stefanWholeLineLayer
  change stefanGaussian k s (a s + y) +
      k * (∫ h in (0 : ℝ)..s, stefanSource k (fun h ↦ a s - a (max (s - h) 0))
        (fun h ↦ deriv a (s - h)) y h) =
    stefanGaussian k s (y + A s - A 0) +
      k * (∫ r in (0 : ℝ)..s, stefanGaussian k (s - r) (y + A s - A r) * deriv A r)
  have hInit : stefanGaussian k s (y + A s - A 0) = stefanGaussian k s (a s + y) := by
    rw [h₀, hsA, sub_zero, add_comm y (a s)]
  rw [hInit]
  apply congrArg (fun v : ℝ ↦ stefanGaussian k s (a s + y) + k * v)
  rw [hsA]
  calc
    _ = ∫ h in (0 : ℝ)..s, stefanGaussian k (s - (s - h)) (y + a s - A (s - h)) *
        deriv A (s - h) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hs.le
      intro h hh
      have hpos := sub_pos.mpr hh.2
      have hAeq : A (s - h) = a (s - h) := clampedLogStockBoundary_eq hpos.le
      have hD : deriv A (s - h) = deriv a (s - h) := (clampedLogStockBoundary_eventuallyEq hpos).deriv_eq
      simp only [stefanSource, sub_sub_cancel, max_eq_left hpos.le, hAeq, hD, add_sub_assoc]
    _ = _ := by
      let F := fun r ↦ stefanGaussian k (s - r) (y + a s - A r) * deriv A r
      change (∫ h in (0 : ℝ)..s, F (s - h)) = ∫ r in (0 : ℝ)..s, F r
      rw [intervalIntegral.integral_comp_sub_left F s, sub_self, sub_zero]

private theorem logStockStefanForcing_eq_wholeLineLayer
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b) {u : ℝ} (hu : 0 < u) (k h y : ℝ) :
    let a := logStockBoundary p b
    let A := clampedLogStockBoundary p b
    (∫ x : ℝ, heatForcingKernel k (k - 1 + deriv A u) h y x *
      stefanWholeLineLayer A (deriv A) k u x) =
      ∫ x : ℝ, heatForcingKernel k (k - 1 + deriv a u) h y x * logStockStefanProfile p b k u x := by
  dsimp only
  rw [(clampedLogStockBoundary_eventuallyEq (p := p) (b := b) hu).deriv_eq]
  exact integral_congr_ae (Eventually.of_forall fun x ↦
    congrArg (heatForcingKernel k (k - 1 + deriv (logStockBoundary p b) u) h y x * ·)
      (logStockStefanProfile_eq_wholeLineLayer hb hu k x).symm)

private theorem clampedLogStockBoundary_heatData
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let A := clampedLogStockBoundary p b
    Continuous A ∧ (∀ u ∈ Ioo 0 t, HasDerivAt A (deriv A u) u) ∧
      IntervalIntegrable (fun r ↦ |deriv A r|) volume 0 t ∧
      ∃ M ≥ 0, ∀ r ∈ Ioc (t / 2) t, |deriv A r| ≤ M := by
  dsimp only
  let a := logStockBoundary p b
  let A := clampedLogStockBoundary p b
  have hAc : Continuous A := (continuousOn_logStockBoundary hb).comp_continuous
    (f := fun u : ℝ ↦ max u 0) (by fun_prop) (fun _ ↦ mem_Ici.mpr (le_max_right _ _))
  have hA' (u : ℝ) (hu : u ∈ Ioo 0 t) : HasDerivAt A (deriv A u) u := by
    have hd := differentiableAt_logStockBoundary_of_stock hb hDiff hu.1
    have he : A =ᶠ[𝓝 u] a := clampedLogStockBoundary_eventuallyEq hu.1
    exact (hd.hasDerivAt.congr_of_eventuallyEq he).congr_deriv he.deriv_eq.symm
  have hI : IntervalIntegrable (fun r ↦ |deriv A r|) volume 0 t := by
    refine (intervalIntegrable_abs_deriv_logStockBoundary hb hDiff ht.le).1.congr_uIoo ?_
    rw [uIoo_of_le ht.le]
    exact fun r hr ↦ congrArg abs (clampedLogStockBoundary_eventuallyEq hr.1).deriv_eq.symm
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := t / 2) (b := t)).exists_bound_of_continuousOn
    (hc.mono fun r hr ↦ (div_pos ht two_pos).trans_le hr.1)
  have hM₀ : 0 ≤ M :=
    (norm_nonneg _).trans (hM (t / 2) ⟨le_rfl, by linarith⟩)
  have hLoc (r : ℝ) (hr : r ∈ Ioc (t / 2) t) : |deriv A r| ≤ M := by
    have he : deriv A r = deriv a r := (clampedLogStockBoundary_eventuallyEq
      ((div_pos ht two_pos).trans hr.1)).deriv_eq
    simpa only [he, Real.norm_eq_abs] using hM r ⟨hr.1.le, hr.2⟩
  exact ⟨hAc, hA', hI, M, hM₀, hLoc⟩

/-- The exact log-stock velocity profile satisfies the pure-heat Duhamel
formula with its Gaussian initial source and moving-boundary source. -/
theorem logStockStefanProfile_eq_heatDuhamel_from_expiry
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    let k := diffusionDiscountRate p
    let a := logStockBoundary p b
    logStockStefanProfile p b k t y =
      heatGaussian t y + k * (∫ r in (0 : ℝ)..t, heatGaussian (t - r) y * deriv a r) +
        ∫ u in (0 : ℝ)..t, ∫ x : ℝ,
          heatForcingKernel k (k - 1 + deriv a u) (t - u) y x *
            logStockStefanProfile p b k u x := by
  dsimp only
  let k := diffusionDiscountRate p
  let a := logStockBoundary p b
  let A := clampedLogStockBoundary p b
  obtain ⟨hAc, hA', hI, M, hM₀, hLoc⟩ := clampedLogStockBoundary_heatData hb hDiff hc ht
  have hk : 0 ≤ k := (div_pos p.rate_pos (diffusionTimeScale_pos p)).le
  have h := stefanWholeLineLayer_eq_heatDuhamel hAc.measurable (measurable_deriv A) ht hk hM₀ y
    hAc.continuousOn hA' hI hLoc
  rw [← logStockStefanProfile_eq_wholeLineLayer hb ht] at h
  have hBase : (∫ r in (0 : ℝ)..t, heatGaussian (t - r) y * deriv A r) =
      ∫ r in (0 : ℝ)..t, heatGaussian (t - r) y * deriv a r := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht.le
    intro r hr
    change heatGaussian (t - r) y * deriv A r = heatGaussian (t - r) y * deriv a r
    rw [(clampedLogStockBoundary_eventuallyEq (p := p) (b := b) hr.1).deriv_eq]
  rw [hBase] at h
  rw [h]
  apply congrArg (fun v : ℝ ↦ heatGaussian t y +
    k * (∫ r in (0 : ℝ)..t, heatGaussian (t - r) y * deriv a r) + v)
  apply intervalIntegral.integral_congr_Ioo_of_le ht.le
  intro u hu
  exact logStockStefanForcing_eq_wholeLineLayer hb hu.1 k (t - u) y

/-- Restart the heat evolution of the log-stock velocity at a positive
base time. The initial term evolves the actual profile at that time. -/
theorem logStockStefanProfile_eq_heatDuhamel_from_time
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (y : ℝ) :
    let k := diffusionDiscountRate p
    let a := logStockBoundary p b
    logStockStefanProfile p b k t y =
      (∫ x : ℝ, heatGaussian (t - s) (y - x) * logStockStefanProfile p b k s x) +
        k * (∫ r in s..t, heatGaussian (t - r) y * deriv a r) +
        ∫ u in s..t, ∫ x : ℝ,
          heatForcingKernel k (k - 1 + deriv a u) (t - u) y x * logStockStefanProfile p b k u x := by
  dsimp only
  let k := diffusionDiscountRate p
  let a := logStockBoundary p b
  let A := clampedLogStockBoundary p b
  have ht := hs.trans hst
  obtain ⟨hAc, hA', hI, M, hM₀, hLoc⟩ := clampedLogStockBoundary_heatData hb hDiff hc ht
  have hk : 0 ≤ k := (div_pos p.rate_pos (diffusionTimeScale_pos p)).le
  have h := stefanWholeLineLayer_eq_heatDuhamel_from_time hAc.measurable (measurable_deriv A)
    hs hst hk hM₀ y hAc.continuousOn hA' hI hLoc
  rw [← logStockStefanProfile_eq_wholeLineLayer hb ht] at h
  have hInitial : (∫ x : ℝ, heatGaussian (t - s) (y - x) * stefanWholeLineLayer A (deriv A) k s x) =
      ∫ x : ℝ, heatGaussian (t - s) (y - x) * logStockStefanProfile p b k s x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ congrArg (heatGaussian (t - s) (y - x) * ·)
      (logStockStefanProfile_eq_wholeLineLayer hb hs k x).symm)
  have hBase : (∫ r in s..t, heatGaussian (t - r) y * deriv A r) =
      ∫ r in s..t, heatGaussian (t - r) y * deriv a r := by
    apply intervalIntegral.integral_congr_Ioo_of_le hst.le
    intro r hr
    change heatGaussian (t - r) y * deriv A r = heatGaussian (t - r) y * deriv a r
    rw [(clampedLogStockBoundary_eventuallyEq (p := p) (b := b) (hs.trans hr.1)).deriv_eq]
  have hForcing : (∫ u in s..t, ∫ x : ℝ, heatForcingKernel k (k - 1 + deriv A u) (t - u) y x *
      stefanWholeLineLayer A (deriv A) k u x) =
      ∫ u in s..t, ∫ x : ℝ,
        heatForcingKernel k (k - 1 + deriv a u) (t - u) y x * logStockStefanProfile p b k u x := by
    apply intervalIntegral.integral_congr_Ioo_of_le hst.le
    intro u hu
    exact logStockStefanForcing_eq_wholeLineLayer hb (hs.trans hu.1) k (t - u) y
  rw [hInitial, hBase, hForcing] at h
  exact h

end AmericanPut
