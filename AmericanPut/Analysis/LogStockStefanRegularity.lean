import AmericanPut.Analysis.LogStockPremium
import AmericanPut.Analysis.LogStockStefanTrace
import AmericanPut.Analysis.PremiumBoundaryDensity
import AmericanPut.Analysis.PremiumLocalLipschitz
import AmericanPut.Analysis.StefanRegularTraceContinuity

/-!
# Classical log-boundary differentiability from the Gaussian stopping trace
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

private theorem differentiableAt_stockBoundary_of_logStock {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 0 < s)
    (hDiff : DifferentiableAt ℝ (logStockBoundary p b) s) :
    DifferentiableAt ℝ b (s / diffusionTimeScale p) := by
  let D := diffusionTimeScale p
  have hD : 0 < D := diffusionTimeScale_pos p
  have hτ : 0 < s / D := div_pos hs hD
  have he : D * (s / D) = s := by field_simp [hD.ne']
  have hsmooth : DifferentiableAt ℝ (fun τ ↦ p.strike * Real.exp (logStockBoundary p b (D * τ)))
      (s / D) := by
    have hcomp : DifferentiableAt ℝ (fun τ ↦ logStockBoundary p b (D * τ)) (s / D) := by
      have hDτ : DifferentiableAt ℝ (fun τ : ℝ ↦ D * τ) (s / D) := by fun_prop
      rw [← he] at hDiff
      exact hDiff.comp _ hDτ
    exact (differentiableAt_const _).mul hcomp.exp
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hτ] with τ hτ'
  have hpos := boundary_pos_of_nonneg hb (show 0 < τ from hτ').le
  have htime : D * τ / D = τ := by field_simp [hD.ne']
  change b τ = p.strike * Real.exp (Real.log (b (D * τ / D) / p.strike))
  rw [htime, Real.exp_log (div_pos hpos p.strike_pos)]
  field_simp [p.strike_pos.ne']

private theorem clamped_logStockBoundary_compact_lipschitz {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hLip : ∀ ε > 0, ∃ C ≥ 0, ∀ s ≥ ε, ∀ t ≥ s,
      logStockBoundary p b s - logStockBoundary p b t ≤ C * (t - s)) :
    ∀ u v, 0 < u → u < v → ∃ C : ℝ≥0,
      LipschitzOnWith C (fun s ↦ logStockBoundary p b (max s 0)) (Icc u v) := by
  intro u v hu _
  obtain ⟨C, hC, htail⟩ := hLip u hu
  refine ⟨⟨C, hC⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hx₀ : 0 ≤ x := hu.le.trans hx.1
  have hy₀ : 0 ≤ y := hu.le.trans hy.1
  simp only [max_eq_left hx₀, max_eq_left hy₀, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · have hxy' := antitoneOn_logStockBoundary hb hx₀ hy₀ hxy
    rw [abs_of_nonneg (sub_nonneg.mpr hxy'), abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact htail x hx.1 y hxy
  · have hxy' := antitoneOn_logStockBoundary hb hy₀ hx₀ hyx
    rw [abs_of_nonpos (sub_nonpos.mpr hxy'), neg_sub, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact htail y hy.1 x hyx

/-- Local Lipschitz regularity and the stopped Gaussian velocity identity
give positive-time differentiability and continuity of the log-stock slope. -/
theorem logStockBoundary_regular_of_stefanProfile_zero {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hLip : ∀ ε > 0, ∃ C ≥ 0, ∀ s ≥ ε, ∀ t ≥ s,
      logStockBoundary p b s - logStockBoundary p b t ≤ C * (t - s))
    (hstop : let a := fun s ↦ logStockBoundary p b (max s 0)
      ∀ s > 0, ∀ y < 0, stefanProfile (diffusionDiscountRate p) s (a s)
        (fun h ↦ a s - a (s - h)) (fun h ↦ deriv a (s - h)) y = 0) :
    (∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p)) ∧
      ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0) := by
  let a := fun s ↦ logStockBoundary p b (max s 0)
  let k := diffusionDiscountRate p
  have hk : 0 < k := div_pos p.rate_pos (diffusionTimeScale_pos p)
  have ha : Continuous a := (continuousOn_logStockBoundary hb).comp_continuous
    (continuous_id.max continuous_const) (fun s ↦ le_max_right s 0)
  have ha₀ : a 0 = 0 := by simpa only [a, max_self] using logStockBoundary_zero hb
  have hanti : Antitone a := fun s t hst ↦ antitoneOn_logStockBoundary hb
    (mem_Ici.mpr (le_max_right s 0)) (mem_Ici.mpr (le_max_right t 0)) (max_le_max_right 0 hst)
  have hLocal := clamped_logStockBoundary_compact_lipschitz hb hLip
  obtain ⟨v, hv, hAE⟩ := exists_continuousOn_ae_deriv_of_stefanProfile_zero hk ha ha₀ hanti hLocal hstop
  have hDeriv (s : ℝ) (hs : 0 < s) : HasDerivAt (logStockBoundary p b) (v s) s := by
    have hExact : logStockBoundary p b =ᶠ[𝓝 s] a := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      simp only [a, max_eq_left (show 0 < r from hr).le]
    exact (Analysis.hasDerivAt_of_locallyLipschitz_of_ae_eq_deriv hLocal hv hAE hs).congr_of_eventuallyEq hExact
  exact ⟨fun s hs ↦ differentiableAt_stockBoundary_of_logStock hb hs (hDeriv s hs).differentiableAt,
    hv.congr fun s hs ↦ (hDeriv s hs).deriv⟩

/-- The exercise-premium characterization implies classical differentiability
and continuous log-stock slope throughout positive diffusion time. -/
theorem logStockBoundary_regular_of_isExerciseBoundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) :
    (∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p)) ∧
      ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0) :=
  logStockBoundary_regular_of_stefanProfile_zero hb
    (logStockBoundary_tail_lipschitz_of_isExerciseBoundary hb)
    (fun _ hs _ hy ↦ clampedLogStockStefanProfile_eq_zero_of_neg_of_tailLipschitz hb
      (extendedLogBoundary_tail_lipschitz_of_isExerciseBoundary hb) hs hy)

/-- The actual exercise boundary has the classical inward Stefan traces. -/
theorem logStockStefanProfile_inward_trace_of_isExerciseBoundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 0 < s) :
    logStockStefanProfile p b (diffusionDiscountRate p) s 0 = 0 ∧
      Tendsto (deriv (logStockStefanProfile p b (diffusionDiscountRate p) s)) (𝓝[>] 0)
        (𝓝 (-diffusionDiscountRate p * deriv (logStockBoundary p b) s)) ∧
      HasDerivWithinAt (logStockStefanProfile p b (diffusionDiscountRate p) s)
        (-diffusionDiscountRate p * deriv (logStockBoundary p b) s) (Ici 0) 0 := by
  obtain ⟨hDiff, hc⟩ := logStockBoundary_regular_of_isExerciseBoundary hb
  exact logStockStefanProfile_inward_trace hb hDiff hc hs

/-- The exact Stefan profile and its spatial derivative are uniformly
bounded on every positive-time tail of the exercise boundary. -/
theorem uniform_logStockStefanProfile_bounds_of_isExerciseBoundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ s ≥ 2 * ε, ∀ y > 0,
      |logStockStefanProfile p b (diffusionDiscountRate p) s y| ≤ C ∧
        DifferentiableAt ℝ (logStockStefanProfile p b (diffusionDiscountRate p) s) y ∧
      |deriv (logStockStefanProfile p b (diffusionDiscountRate p) s) y| ≤ C := by
  obtain ⟨hDiff, hc⟩ := logStockBoundary_regular_of_isExerciseBoundary hb
  exact uniform_logStockStefanProfile_bounds_of_continuous hb hDiff hc hε

end AmericanPut
