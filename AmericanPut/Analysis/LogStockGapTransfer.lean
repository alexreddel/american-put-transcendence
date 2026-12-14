import AmericanPut.Analysis.LogStockBoundary
import AmericanPut.Analysis.TailRegularity

/-!
# Transfer from diffusion time to the normalized gap

The two time scales differ by a positive constant. In diffusion time,
the normalized gap is affine in the log-stock boundary.
-/

namespace AmericanPut

open Complex Metric Set
open scoped ContDiff

/-- The log-stock boundary has holomorphic extensions with a common radius and
bound on every positive diffusion-time tail. -/
def HasUniformLogStockBoundaryExtensions (p : Parameters) (b : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r > 0, r ≤ ε / 2 ∧ ∃ M ≥ 0, ∀ s ≥ ε, ∃ f : ℂ → ℂ,
    AnalyticOnNhd ℂ f (ball (s : ℂ) (2 * r)) ∧
    (∀ z ∈ sphere (s : ℂ) r, ‖f z‖ ≤ M) ∧
    EqOn (fun x : ℝ ↦ (logStockBoundary p b x : ℂ)) (fun x ↦ f (x : ℂ))
      (Ioo (s - r) (s + r))

/-- The expiry and perpetual levels bound the log-stock boundary for all
nonnegative diffusion times. -/
theorem exists_bound_logStockBoundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : ∃ A ≥ 0, ∀ t ≥ 0, |logStockBoundary p b t| ≤ A := by
  have hnonpos t (ht : 0 ≤ t) : logStockBoundary p b t ≤ 0 := by
    rw [← logStockBoundary_zero hb]
    exact antitoneOn_logStockBoundary hb self_mem_Ici (mem_Ici.mpr ht) ht
  refine ⟨-Real.log (perpetualBoundary p / p.strike), ?_, fun t ht ↦ ?_⟩
  · exact neg_nonneg.mpr ((logStockBoundary_lower hb zero_le_one).trans (hnonpos 1 zero_le_one))
  · rw [abs_of_nonpos (hnonpos t ht)]
    exact neg_le_neg (logStockBoundary_lower hb ht)

/-- Multiply normalized time by this ratio to obtain diffusion time. -/
noncomputable def normalizedToDiffusionTime (p : Parameters) : ℝ :=
  diffusionTimeScale p / timeScale p

theorem normalizedToDiffusionTime_pos (p : Parameters) :
    0 < normalizedToDiffusionTime p :=
  div_pos (diffusionTimeScale_pos p) (timeScale_pos p)

theorem logStockBoundary_normalizedToDiffusionTime (p : Parameters) (b : ℝ → ℝ) (t : ℝ) :
    logStockBoundary p b (normalizedToDiffusionTime p * t) =
      -(1 + rho p) * logBoundary p b t := by
  have htime : normalizedToDiffusionTime p * t / diffusionTimeScale p = t / timeScale p := by
    unfold normalizedToDiffusionTime
    field_simp [(diffusionTimeScale_pos p).ne', (timeScale_pos p).ne']
  rw [logStockBoundary, htime, logBoundary]
  field_simp [(one_add_rho_pos p).ne']

theorem extendedBoundaryGap_eq_logStockBoundary (p : Parameters) (b : ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    extendedBoundaryGap p b t =
      mu p + logStockBoundary p b (normalizedToDiffusionTime p * t) / (1 + rho p) := by
  rw [extendedBoundaryGap_eq ht, boundaryGap, logStockBoundary_normalizedToDiffusionTime]
  field_simp [(one_add_rho_pos p).ne']
  ring

/-- Uniform holomorphic extensions in diffusion time supply the uniform
extensions required for the normalized gap argument. Radii no larger than
half the time-tail threshold keep the real intervals at positive times. -/
theorem normalizedGap_extensions_of_logStockBoundary {p : Parameters} {b : ℝ → ℝ}
    (hExt : HasUniformLogStockBoundaryExtensions p b) :
    ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∃ M ≥ 0, ∀ t : ℝ, ε ≤ t → ∃ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f (ball (t : ℂ) (2 * r)) ∧
      (∀ z ∈ sphere (t : ℂ) r, ‖f z‖ ≤ M) ∧
      EqOn (fun x : ℝ ↦ (extendedBoundaryGap p b x : ℂ)) (fun x ↦ f (x : ℂ))
        (Ioo (t - r) (t + r)) := by
  intro ε hε
  let timeRatio := normalizedToDiffusionTime p
  let c := 1 + rho p
  have hRatio : 0 < timeRatio := normalizedToDiffusionTime_pos p
  have hc : 0 < c := one_add_rho_pos p
  obtain ⟨r₀, hr₀, hrBound, M, hM, h⟩ := hExt (timeRatio * ε) (mul_pos hRatio hε)
  let r := r₀ / timeRatio
  have hr : 0 < r := div_pos hr₀ hRatio
  have hRatior : timeRatio * r = r₀ := by dsimp [r]; field_simp
  have hrε : r ≤ ε / 2 := by
    apply (div_le_iff₀ hRatio).mpr
    linarith
  refine ⟨r, hr, |mu p| + M / c, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨f, hf, hBound, heq⟩ := h (timeRatio * t) (mul_le_mul_of_nonneg_left ht hRatio.le)
  let g : ℂ → ℂ := fun z ↦ (mu p : ℂ) + f ((timeRatio : ℂ) * z) / (c : ℂ)
  have hd (z : ℂ) : dist ((timeRatio : ℂ) * z) ((timeRatio * t : ℝ) : ℂ) =
      timeRatio * dist z (t : ℂ) := by
    rw [dist_eq_norm, dist_eq_norm, ofReal_mul, ← mul_sub, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos hRatio]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : (timeRatio : ℂ) * z ∈ ball ((timeRatio * t : ℝ) : ℂ) (2 * r₀) := by
      rw [mem_ball, hd]
      calc
        _ < timeRatio * (2 * r) := mul_lt_mul_of_pos_left (mem_ball.mp hz) hRatio
        _ = _ := by rw [mul_left_comm, hRatior]
    have hscale : AnalyticAt ℂ (fun w : ℂ ↦ (timeRatio : ℂ) * w) z :=
      analyticAt_const.mul analyticAt_id
    have ha : AnalyticAt ℂ (fun w : ℂ ↦ f ((timeRatio : ℂ) * w)) z :=
      (hf _ hz').comp hscale
    exact analyticAt_const.add (ha.div_const (c := (c : ℂ)))
  · intro z hz
    have hz' : (timeRatio : ℂ) * z ∈ sphere ((timeRatio * t : ℝ) : ℂ) r₀ := by
      rw [mem_sphere, hd, mem_sphere.mp hz, hRatior]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (hBound _ hz') hc.le)
  · intro x hx
    have hx₀ : 0 ≤ x := by linarith [hx.1]
    have hx' : timeRatio * x ∈ Ioo (timeRatio * t - r₀) (timeRatio * t + r₀) := by
      have hl := mul_lt_mul_of_pos_left hx.1 hRatio
      have hu := mul_lt_mul_of_pos_left hx.2 hRatio
      rw [mul_sub, hRatior] at hl
      rw [mul_add, hRatior] at hu
      exact ⟨hl, hu⟩
    change (extendedBoundaryGap p b x : ℂ) = (mu p : ℂ) + f ((timeRatio : ℂ) * (x : ℂ)) / (c : ℂ)
    rw [extendedBoundaryGap_eq_logStockBoundary p b hx₀, ofReal_add, ofReal_div, ← ofReal_mul]
    congr 2
    exact heq hx'

/-- Uniform log-stock extensions give analyticity of the exercise boundary
and derivative bounds for the exponentially rescaled gap. -/
theorem boundary_regular_of_logStockBoundary_extensions {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hExt : HasUniformLogStockBoundaryExtensions p b) :
    AnalyticOnNhd ℝ b (Ioi 0) ∧
    (∀ t > 0, ContDiffAt ℝ ∞ (scaledGap (extendedBoundaryGap p b)) t) ∧
    ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ t ≥ 1,
      ‖iteratedDeriv n (scaledGap (extendedBoundaryGap p b)) t‖ ≤ N * Real.exp t := by
  obtain ⟨hu, hreg, hderiv⟩ := Analysis.scaledGap_regular_of_uniform_extensions _
    (normalizedGap_extensions_of_logStockBoundary hExt)
  exact ⟨Analysis.analyticOnNhd_boundary_of_extendedBoundaryGap hb hu, hreg, hderiv⟩

end AmericanPut
