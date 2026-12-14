import AmericanPut.Analysis.DirichletProfile
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# The nonlinearity of the flattened American put heat equation

The value, spatial derivative, and derivative at the boundary are
continuous linear functions of a bounded Dirichlet profile.
-/

namespace AmericanPut.Analysis

open Set
open scoped BoundedContinuousFunction

/-- The input space of bounded source terms on the spatial half-line. -/
abbrev HalfLineForcing := (Ici (0 : ℝ) →ᵇ ℂ)

private def halfLineInclusion : C(Ici (0 : ℝ), ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Restriction of an odd reflected profile to the nonnegative axis. -/
noncomputable def dirichletValue : DirichletProfile →L[ℂ] HalfLineForcing :=
  (BoundedContinuousFunction.compContinuousCLM ℂ ℂ halfLineInclusion).comp
    ((ContinuousLinearMap.fst ℂ (ℝ →ᵇ ℂ) (ℝ →ᵇ ℂ)).comp dirichletProfiles.subtypeL)

/-- Restriction of the spatial derivative to the nonnegative axis. -/
noncomputable def dirichletDerivative : DirichletProfile →L[ℂ] HalfLineForcing :=
  (BoundedContinuousFunction.compContinuousCLM ℂ ℂ halfLineInclusion).comp
    ((ContinuousLinearMap.snd ℂ (ℝ →ᵇ ℂ) (ℝ →ᵇ ℂ)).comp dirichletProfiles.subtypeL)

/-- Evaluation of the derivative at the Dirichlet boundary. -/
noncomputable def dirichletBoundaryDerivative : DirichletProfile →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ (0 : ℝ)).comp
    ((ContinuousLinearMap.snd ℂ (ℝ →ᵇ ℂ) (ℝ →ᵇ ℂ)).comp dirichletProfiles.subtypeL)

@[simp] theorem dirichletValue_apply (w : DirichletProfile) (y : Ici (0 : ℝ)) :
    dirichletValue w y = w.val.1 y := rfl

@[simp] theorem dirichletDerivative_apply (w : DirichletProfile) (y : Ici (0 : ℝ)) :
    dirichletDerivative w y = w.val.2 y := rfl

@[simp] theorem dirichletBoundaryDerivative_apply (w : DirichletProfile) :
    dirichletBoundaryDerivative w = w.val.2 0 := rfl

theorem norm_dirichletValue_le (w : DirichletProfile) : ‖dirichletValue w‖ ≤ ‖w‖ := by
  change ‖w.val.1.compContinuous halfLineInclusion‖ ≤ ‖w.val‖
  exact (BoundedContinuousFunction.norm_compContinuous_le _ _).trans (norm_fst_le _)

theorem norm_dirichletDerivative_le (w : DirichletProfile) : ‖dirichletDerivative w‖ ≤ ‖w‖ := by
  change ‖w.val.2.compContinuous halfLineInclusion‖ ≤ ‖w.val‖
  exact (BoundedContinuousFunction.norm_compContinuous_le _ _).trans (norm_snd_le _)

theorem norm_dirichletBoundaryDerivative_le (w : DirichletProfile) :
    ‖dirichletBoundaryDerivative w‖ ≤ ‖w‖ := by
  change ‖w.val.2 0‖ ≤ ‖w.val‖
  exact (w.val.2.norm_coe_le_norm 0).trans (norm_snd_le _)

/-- The drift and killing terms in the fixed-half-line equation (2). -/
noncomputable def dirichletNonlinearity (k : ℂ) (w : DirichletProfile) : HalfLineForcing :=
  (k - 1 - dirichletBoundaryDerivative w / k) • dirichletDerivative w - k • dirichletValue w

theorem dirichletNonlinearity_apply (k : ℂ) (w : DirichletProfile) (y : Ici (0 : ℝ)) :
    dirichletNonlinearity k w y = (k - 1 - w.val.2 0 / k) * w.val.2 y - k * w.val.1 y := by
  simp [dirichletNonlinearity, smul_eq_mul]

theorem analyticOnNhd_dirichletNonlinearity (k : ℂ) : AnalyticOnNhd ℂ (dirichletNonlinearity k) univ := by
  intro w hw
  unfold dirichletNonlinearity
  exact ((analyticAt_const.sub (dirichletBoundaryDerivative.analyticAt w |>.div_const (c := k))).smul
    (dirichletDerivative.analyticAt w)).sub
    ((analyticAt_const : AnalyticAt ℂ (fun _ : DirichletProfile ↦ k) w).smul (dirichletValue.analyticAt w))

/-- Uniform bound for the source term on a ball in profile space. -/
theorem norm_dirichletNonlinearity_le (k : ℂ) {R : ℝ} {w : DirichletProfile} (hw : ‖w‖ ≤ R) :
    ‖dirichletNonlinearity k w‖ ≤ (‖k - 1‖ + R / ‖k‖ + ‖k‖) * R := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hw
  have hc : ‖k - 1 - dirichletBoundaryDerivative w / k‖ ≤ ‖k - 1‖ + R / ‖k‖ := by
    refine (norm_sub_le (k - 1) (dirichletBoundaryDerivative w / k)).trans ?_
    rw [norm_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right ((norm_dirichletBoundaryDerivative_le w).trans hw)
      (norm_nonneg k))
  unfold dirichletNonlinearity
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul]
  exact add_le_add (mul_le_mul hc ((norm_dirichletDerivative_le w).trans hw) (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left ((norm_dirichletValue_le w).trans hw) (norm_nonneg _))

set_option maxHeartbeats 600000 in
/-- Uniform Lipschitz estimate for the source term on bounded profile balls. -/
theorem norm_dirichletNonlinearity_sub_le (k : ℂ) {R : ℝ} {w v : DirichletProfile}
    (hw : ‖w‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖dirichletNonlinearity k w - dirichletNonlinearity k v‖ ≤
      (‖k - 1‖ + 2 * (R / ‖k‖) + ‖k‖) * ‖w - v‖ := by
  let a (u : DirichletProfile) := k - 1 - dirichletBoundaryDerivative u / k
  have hR : 0 ≤ R := (norm_nonneg _).trans hw
  have ha : ‖a w‖ ≤ ‖k - 1‖ + R / ‖k‖ := by
    refine (norm_sub_le (k - 1) (dirichletBoundaryDerivative w / k)).trans ?_
    rw [norm_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right ((norm_dirichletBoundaryDerivative_le w).trans hw)
      (norm_nonneg k))
  have haDiff : ‖a w - a v‖ ≤ ‖w - v‖ / ‖k‖ := by
    have heq : a w - a v = -dirichletBoundaryDerivative (w - v) / k := by
      simp only [a, map_sub]
      ring
    rw [heq, norm_div, norm_neg]
    exact div_le_div_of_nonneg_right (norm_dirichletBoundaryDerivative_le _) (norm_nonneg _)
  have heq : dirichletNonlinearity k w - dirichletNonlinearity k v =
      a w • dirichletDerivative (w - v) + (a w - a v) • dirichletDerivative v -
      k • dirichletValue (w - v) := by
    simp only [dirichletNonlinearity, a, map_sub, smul_sub, sub_smul]
    abel
  rw [heq]
  calc
    _ ≤ ‖a w • dirichletDerivative (w - v)‖ + ‖(a w - a v) • dirichletDerivative v‖ +
        ‖k • dirichletValue (w - v)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖k - 1‖ + R / ‖k‖) * ‖w - v‖ + (‖w - v‖ / ‖k‖) * R + ‖k‖ * ‖w - v‖ := by
      simp only [norm_smul]
      have h₁ := mul_le_mul ha (norm_dirichletDerivative_le (w - v)) (norm_nonneg _) (by positivity)
      have h₂ := mul_le_mul haDiff ((norm_dirichletDerivative_le v).trans hv) (norm_nonneg _) (by positivity)
      have h₃ := mul_le_mul_of_nonneg_left (norm_dirichletValue_le (w - v)) (norm_nonneg k)
      exact add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

end AmericanPut.Analysis
