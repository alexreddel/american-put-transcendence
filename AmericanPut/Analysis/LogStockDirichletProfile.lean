import AmericanPut.Analysis.DirichletReflection
import AmericanPut.Analysis.LogStockStefanTrace
import AmericanPut.Analysis.StefanProfileContinuity
import AmericanPut.Analysis.StefanProfileTail

/-!
# The reflected log-stock velocity

The Gaussian velocity has zero boundary value and a continuous inward
derivative on the half-line. Its odd reflection is a Dirichlet profile.
-/

namespace AmericanPut

open Analysis Filter Set
open scoped BoundedContinuousFunction Topology

/-- The spatial derivative with its inward Stefan value at zero. -/
noncomputable def logStockStefanProfile_inwardDerivative
    (p : Parameters) (b : ℝ → ℝ) (s : ℝ) : ℝ → ℝ :=
  Function.update (deriv (logStockStefanProfile p b (diffusionDiscountRate p) s)) 0
    (-diffusionDiscountRate p * deriv (logStockBoundary p b) s)

@[simp]
theorem logStockStefanProfile_inwardDerivative_zero (p : Parameters) (b : ℝ → ℝ) (s : ℝ) :
    logStockStefanProfile_inwardDerivative p b s 0 =
      -diffusionDiscountRate p * deriv (logStockBoundary p b) s := by
  simp [logStockStefanProfile_inwardDerivative]

theorem logStockStefanProfile_inwardDerivative_of_pos {p : Parameters} {b : ℝ → ℝ}
    {s x : ℝ} (hx : 0 < x) :
    logStockStefanProfile_inwardDerivative p b s x =
      deriv (logStockStefanProfile p b (diffusionDiscountRate p) s) x :=
  Function.update_of_ne hx.ne' ..

theorem continuousOn_logStockStefanProfile_inwardDerivative {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (logStockStefanProfile_inwardDerivative p b s) (Ici 0) := by
  have hk : 0 ≤ diffusionDiscountRate p := (div_pos p.rate_pos (diffusionTimeScale_pos p)).le
  rw [logStockStefanProfile_inwardDerivative, continuousOn_update_iff, Ici_sdiff_left]
  exact ⟨fun x hx ↦ (continuousAt_deriv_logStockStefanProfile_of_pos hb hDiff hk hs hx).continuousWithinAt,
    fun _ ↦ (logStockStefanProfile_inward_trace hb hDiff hc hs).2.1⟩

private theorem logStockHalfLineVelocity_bound {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ x : Ici (0 : ℝ), ‖(logStockStefanProfile p b (diffusionDiscountRate p) s x : ℂ)‖ ≤ C := by
  obtain ⟨C, hC, hBound⟩ := uniform_logStockStefanProfile_bounds_of_continuous hb hDiff hc
    (show 0 < s / 2 by positivity)
  refine ⟨C, ?_⟩
  intro x
  rw [Complex.norm_real]
  rcases (show 0 ≤ (x : ℝ) from x.2).eq_or_lt with hx | hx
  · rw [← hx, (logStockStefanProfile_inward_trace hb hDiff hc hs).1, norm_zero]
    exact hC
  · exact (hBound s (by linarith) x hx).1

private theorem logStockHalfLineVelocityDerivative_bound {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ x : Ici (0 : ℝ), ‖(logStockStefanProfile_inwardDerivative p b s x : ℂ)‖ ≤ C := by
  obtain ⟨C, _, hBound⟩ := uniform_logStockStefanProfile_bounds_of_continuous hb hDiff hc
    (show 0 < s / 2 by positivity)
  refine ⟨max C |-diffusionDiscountRate p * deriv (logStockBoundary p b) s|, ?_⟩
  intro x
  rw [Complex.norm_real]
  rcases (show 0 ≤ (x : ℝ) from x.2).eq_or_lt with hx | hx
  · rw [← hx, logStockStefanProfile_inwardDerivative_zero]
    exact le_max_right _ _
  · rw [logStockStefanProfile_inwardDerivative_of_pos hx]
    exact (hBound s (by linarith) x hx).2.2.trans (le_max_left _ _)

private theorem continuous_logStockStefanProfile {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    Continuous (logStockStefanProfile p b (diffusionDiscountRate p) s) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hmap : Continuous (fun y : ℝ ↦ (s, y)) := by fun_prop
  change ContinuousAt ((fun q : ℝ × ℝ ↦ logStockStefanProfile p b (diffusionDiscountRate p) q.1 q.2) ∘
    (fun y : ℝ ↦ (s, y))) x
  exact (continuousAt_logStockStefanProfile hb hDiff hc hs x).comp_of_eq hmap.continuousAt rfl

/-- The exact log-stock velocity on the closed positive half-line. -/
noncomputable def logStockHalfLineVelocity {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    HalfLineForcing :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Ici (0 : ℝ) ↦ (logStockStefanProfile p b (diffusionDiscountRate p) s x : ℂ))
    (Complex.continuous_ofReal.comp
      ((continuous_logStockStefanProfile hb hDiff hc hs).continuousOn.domRestrict))
    (Classical.choose (logStockHalfLineVelocity_bound hb hDiff hc hs))
    (Classical.choose_spec (logStockHalfLineVelocity_bound hb hDiff hc hs))

/-- The inward derivative of the log-stock velocity on the closed half-line. -/
noncomputable def logStockHalfLineVelocityDerivative {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    HalfLineForcing :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Ici (0 : ℝ) ↦ (logStockStefanProfile_inwardDerivative p b s x : ℂ))
    (Complex.continuous_ofReal.comp
      ((continuousOn_logStockStefanProfile_inwardDerivative hb hDiff hc hs).domRestrict))
    (Classical.choose (logStockHalfLineVelocityDerivative_bound hb hDiff hc hs))
    (Classical.choose_spec (logStockHalfLineVelocityDerivative_bound hb hDiff hc hs))

theorem logStockHalfLineVelocity_zero {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    logStockHalfLineVelocity hb hDiff hc hs ⟨0, self_mem_Ici⟩ = 0 := by
  change (logStockStefanProfile p b (diffusionDiscountRate p) s 0 : ℂ) = 0
  rw [(logStockStefanProfile_inward_trace hb hDiff hc hs).1, Complex.ofReal_zero]

theorem logStockHalfLineVelocity_hasDerivWithinAt {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {s : ℝ} (hs : 0 < s)
    (x : Ici (0 : ℝ)) :
    HasDerivWithinAt (halfLineExtension (logStockHalfLineVelocity hb hDiff hc hs))
      (logStockHalfLineVelocityDerivative hb hDiff hc hs x) (Ici 0) x := by
  have hd : HasDerivWithinAt (logStockStefanProfile p b (diffusionDiscountRate p) s)
      (logStockStefanProfile_inwardDerivative p b s x) (Ici 0) x := by
    rcases (show 0 ≤ (x : ℝ) from x.2).eq_or_lt with hx | hx
    · rw [← hx, logStockStefanProfile_inwardDerivative_zero]
      exact (logStockStefanProfile_inward_trace hb hDiff hc hs).2.2
    · rw [logStockStefanProfile_inwardDerivative_of_pos hx]
      obtain ⟨_, _, hBound⟩ := uniform_logStockStefanProfile_bounds_of_continuous hb hDiff hc
        (show 0 < s / 2 by positivity)
      exact ((hBound s (by linarith) x hx).2.1.hasDerivAt).hasDerivWithinAt
  apply hd.ofReal_comp.congr_of_mem _ x.2
  intro y hy
  change (logStockStefanProfile p b (diffusionDiscountRate p) s (max y 0) : ℂ) =
    (logStockStefanProfile p b (diffusionDiscountRate p) s y : ℂ)
  rw [max_eq_left hy]

/-- The odd Dirichlet profile obtained from the exact premium velocity. -/
noncomputable def logStockDirichletProfile {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    DirichletProfile :=
  dirichletProfileOfHalfLine (logStockHalfLineVelocity hb hDiff hc hs)
    (logStockHalfLineVelocityDerivative hb hDiff hc hs)
    (logStockHalfLineVelocity_zero hb hDiff hc hs) (logStockHalfLineVelocity_hasDerivWithinAt hb hDiff hc hs)

theorem logStockDirichletProfile_value {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {s : ℝ} (hs : 0 < s)
    (x : Ici (0 : ℝ)) :
    dirichletValue (logStockDirichletProfile hb hDiff hc hs) x =
      (logStockStefanProfile p b (diffusionDiscountRate p) s x : ℂ) := by
  rw [logStockDirichletProfile, dirichletValue_profileOfHalfLine]
  rfl

theorem logStockDirichletProfile_derivative {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {s : ℝ} (hs : 0 < s)
    (x : Ici (0 : ℝ)) :
    dirichletDerivative (logStockDirichletProfile hb hDiff hc hs) x =
      (logStockStefanProfile_inwardDerivative p b s x : ℂ) := by
  rw [logStockDirichletProfile, dirichletDerivative_profileOfHalfLine]
  rfl

theorem logStockDirichletProfile_deriv_at_zero {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    dirichletDerivative (logStockDirichletProfile hb hDiff hc hs) ⟨0, self_mem_Ici⟩ =
      ((-diffusionDiscountRate p * deriv (logStockBoundary p b) s : ℝ) : ℂ) := by
  rw [logStockDirichletProfile_derivative, logStockStefanProfile_inwardDerivative_zero]

/-- The actual reflected profile has bounded Dirichlet norm on each
positive diffusion-time tail. -/
theorem uniform_logStockDirichletProfile_norm {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    (hc : ContinuousOn (deriv (logStockBoundary p b)) (Ioi 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ s : ℝ, ∀ hs : 0 < s, 2 * ε ≤ s →
      ‖logStockDirichletProfile hb hDiff hc hs‖ ≤ C := by
  let k := diffusionDiscountRate p
  obtain ⟨C, hC, hBound⟩ := uniform_logStockStefanProfile_bounds_of_continuous hb hDiff hc hε
  let B := max C (k * stefanSlopeBound k ε)
  have hB : 0 ≤ B := hC.trans (le_max_left _ _)
  have hk : 0 ≤ k := (div_pos p.rate_pos (diffusionTimeScale_pos p)).le
  refine ⟨B, hB, ?_⟩
  intro s hs hsε
  have h₁ : ‖logStockHalfLineVelocity hb hDiff hc hs‖ ≤ B := by
    rw [BoundedContinuousFunction.norm_le hB]
    intro x
    change ‖(logStockStefanProfile p b k s x : ℂ)‖ ≤ B
    rw [Complex.norm_real]
    rcases (show 0 ≤ (x : ℝ) from x.2).eq_or_lt with hx | hx
    · rw [← hx, (logStockStefanProfile_inward_trace hb hDiff hc hs).1, norm_zero]
      exact hB
    · exact (hBound s hsε x hx).1.trans (le_max_left _ _)
  have h₂ : ‖logStockHalfLineVelocityDerivative hb hDiff hc hs‖ ≤ B := by
    rw [BoundedContinuousFunction.norm_le hB]
    intro x
    change ‖(logStockStefanProfile_inwardDerivative p b s x : ℂ)‖ ≤ B
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases (show 0 ≤ (x : ℝ) from x.2).eq_or_lt with hx | hx
    · rw [← hx, logStockStefanProfile_inwardDerivative_zero, abs_mul, abs_neg,
        abs_of_nonneg hk]
      exact (mul_le_mul_of_nonneg_left
        (abs_logStockBoundary_deriv_le_of_continuous hb hDiff hc hε (by linarith)) hk).trans
          (le_max_right _ _)
    · rw [logStockStefanProfile_inwardDerivative_of_pos hx]
      exact (hBound s hsε x hx).2.2.trans (le_max_left _ _)
  exact (norm_dirichletProfileOfHalfLine_le _ _ _ _).trans (max_le h₁ h₂)

end AmericanPut
