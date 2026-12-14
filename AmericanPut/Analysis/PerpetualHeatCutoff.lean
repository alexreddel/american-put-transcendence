import AmericanPut.Analysis.PerpetualHeat
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Removing spatial cutoffs from the adjoint heat balance

The transformed price excess is dominated by a spatially integrable initial
profile. Exponentially weighted compact tests therefore approximate the full
adjoint exponentials, and the spatial derivative terms of the cutoff vanish.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Topology ContDiff

/-- Integrated weak heat identity against the product of an adjoint
exponential and a smooth compactly supported spatial test. -/
def SatisfiesCompactHeatBalance (p : Parameters) (b : ℝ → ℝ) (V : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ z ≥ 0, ∀ T ≥ 0,
    (Real.exp (-(z ^ 2) * T) * ∫ X : ℝ, φ X * (Real.exp (z * X) * V T X)) +
      (1 - rho p ^ 2) * (∫ t in (0 : ℝ)..T, Real.exp ((1 - z ^ 2) * t) *
        (∫ X in logBoundary p b t..mu p, φ X * Real.exp ((rho p + z) * X))) =
      (∫ X : ℝ, φ X * (Real.exp (z * X) * initialHeatDensity p X)) +
        ∫ t in (0 : ℝ)..T, Real.exp (-(z ^ 2) * t) *
          (∫ X : ℝ, (deriv (deriv φ) X + 2 * z * deriv φ X) * (Real.exp (z * X) * V t X))

private noncomputable def heatBump : ContDiffBump (0 : ℝ) := default

private noncomputable def heatCutoff (R X : ℝ) : ℝ := heatBump (R⁻¹ * X)

private theorem heatCutoff_contDiff (R : ℝ) : ContDiff ℝ ∞ (heatCutoff R) := by
  exact heatBump.contDiff.comp (contDiff_const.mul contDiff_id)

private theorem heatCutoff_eq_one {R X : ℝ} (hR : 0 < R) (hX : |X| ≤ R) :
    heatCutoff R X = 1 := by
  apply heatBump.one_of_mem_closedBall
  change dist (R⁻¹ * X) 0 ≤ 1
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hR)]
  exact (inv_mul_le_one₀ hR).2 hX

private theorem tendsto_heatCutoff_integral {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun R : ℝ ↦ ∫ X : ℝ, heatCutoff R X * f X) atTop (𝓝 (∫ X : ℝ, f X)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun X ↦ ‖f X‖)
  · exact Eventually.of_forall fun R ↦
      (heatCutoff_contDiff R).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · exact Eventually.of_forall fun R ↦ Eventually.of_forall fun X ↦ by
      rw [norm_mul, heatCutoff, Real.norm_of_nonneg (heatBump.nonneg' _)]
      exact mul_le_of_le_one_left (norm_nonneg _) heatBump.le_one
  · exact hf.norm
  · apply Eventually.of_forall
    intro X
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max 1 |X|)] with R hR
    rw [heatCutoff_eq_one (zero_lt_one.trans_le ((le_max_left _ _).trans hR))
      ((le_max_right _ _).trans hR), one_mul]

private theorem heatCutoff_derivative_bound (z : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ R ≥ 1, ∀ X : ℝ,
      ‖deriv (deriv (heatCutoff R)) X + 2 * z * deriv (heatCutoff R) X‖ ≤ A * R⁻¹ := by
  have hc₁ : ContDiff ℝ ∞ (deriv heatBump) :=
    (contDiff_infty_iff_deriv.mp heatBump.contDiff).2
  obtain ⟨A₁, hA₁⟩ := heatBump.hasCompactSupport.deriv.exists_bound_of_continuous hc₁.continuous
  obtain ⟨A₂, hA₂⟩ := heatBump.hasCompactSupport.deriv.deriv.exists_bound_of_continuous
    (hc₁.continuous_deriv (by simp))
  have hA₁' := (norm_nonneg _).trans (hA₁ 0)
  have hA₂' := (norm_nonneg _).trans (hA₂ 0)
  refine ⟨A₂ + 2 * ‖z‖ * A₁, by positivity, ?_⟩
  intro R hR X
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hRi : 0 ≤ R⁻¹ := (inv_pos.mpr hR').le
  have hRi₁ : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hD : deriv (heatCutoff R) = fun X ↦ R⁻¹ * deriv heatBump (R⁻¹ * X) := by
    funext X
    exact deriv_comp_mul_left R⁻¹ heatBump X
  have hD₂ : deriv (deriv (heatCutoff R)) X = R⁻¹ * (R⁻¹ * deriv (deriv heatBump) (R⁻¹ * X)) := by
    rw [hD, deriv_const_mul_field, deriv_comp_mul_left]
    rfl
  rw [hD₂, hD]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (R⁻¹), norm_mul (R⁻¹), norm_mul (2 * z), norm_mul (2 : ℝ), norm_mul (R⁻¹),
    Real.norm_of_nonneg hRi, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    _ ≤ R⁻¹ * ((1 : ℝ) * A₂) + 2 * ‖z‖ * (R⁻¹ * A₁) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hRi₁ (hA₂ _) (norm_nonneg _) zero_le_one) hRi)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA₁ _) hRi) (by positivity))
    _ = _ := by ring

private theorem tendsto_heatCutoff_error {D : ℝ → ℝ} {V : ℝ → ℝ → ℝ}
    (hnonneg : ∀ t ≥ 0, ∀ X, 0 ≤ V t X)
    (hdom : ∀ t ≥ 0, ∀ X, V t X ≤ Real.exp t * D X)
    {z T : ℝ} (hI₀ : Integrable (fun X ↦ Real.exp (z * X) * D X)) (hT : 0 ≤ T) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..T, Real.exp (-(z ^ 2) * t) *
      (∫ X : ℝ, (deriv (deriv (heatCutoff R)) X + 2 * z * deriv (heatCutoff R) X) *
          (Real.exp (z * X) * V t X))) atTop (𝓝 0) := by
  obtain ⟨A, hA, hderiv⟩ := heatCutoff_derivative_bound z
  let f₀ := fun X : ℝ ↦ Real.exp (z * X) * D X
  let C := ∫ X, ‖f₀ X‖
  let B := Real.exp (|1 - z ^ 2| * T)
  have hC : 0 ≤ C := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hinv := (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0))
  have hbound := hinv.const_mul (B * A * C * T)
  simp only [mul_zero] at hbound
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_const_nhds.squeeze' hbound (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  let d := fun X ↦ deriv (deriv (heatCutoff R)) X + 2 * z * deriv (heatCutoff R) X
  let c := A * R⁻¹
  have hc : 0 ≤ c := mul_nonneg hA (inv_nonneg.mpr (zero_le_one.trans hR))
  have hspace (t : ℝ) (ht : 0 ≤ t) :
      ‖∫ X : ℝ, d X * (Real.exp (z * X) * V t X)‖ ≤ c * Real.exp t * C := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hI₀.norm.const_mul _)
    apply Eventually.of_forall
    intro X
    have hx : Real.exp (z * X) * V t X ≤ Real.exp t * ‖f₀ X‖ := by
      calc
        _ ≤ Real.exp (z * X) * (Real.exp t * D X) :=
          mul_le_mul_of_nonneg_left (hdom t ht X) (Real.exp_pos _).le
        _ = Real.exp t * f₀ X := by dsimp [f₀]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hnonneg t ht X))]
    exact (mul_le_mul (hderiv R hR X) hx
      (mul_nonneg (Real.exp_pos _).le (hnonneg t ht X)) hc).trans_eq (mul_assoc _ _ _).symm
  have htime (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) T) :
      ‖Real.exp (-(z ^ 2) * t) * (∫ X : ℝ, d X * (Real.exp (z * X) * V t X))‖ ≤ B * c * C := by
    rw [uIoc_of_le hT] at ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ Real.exp (-(z ^ 2) * t) * (c * Real.exp t * C) :=
        mul_le_mul_of_nonneg_left (hspace t ht.1.le) (Real.exp_pos _).le
      _ = Real.exp ((1 - z ^ 2) * t) * c * C := by
        rw [← show -(z ^ 2) * t + t = (1 - z ^ 2) * t by ring, Real.exp_add]
        ring
      _ ≤ B * c * C := by
        apply mul_le_mul_of_nonneg_right ?_ hC
        apply mul_le_mul_of_nonneg_right ?_ hc
        apply Real.exp_le_exp.mpr
        exact mul_le_mul (le_abs_self _) ht.2 ht.1.le (abs_nonneg _)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const htime).trans_eq ?_
  rw [sub_zero, abs_of_nonneg hT]
  dsimp [c]
  ring

set_option maxHeartbeats 800000 in
/-- The compact weak heat equation implies the finite-time adjoint mass
balances. The source term is unchanged once the cutoff contains the strip. -/
theorem weightedHeatBalance_of_compactHeatBalance {p : Parameters} {b : ℝ → ℝ} {D : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {V : ℝ → ℝ → ℝ}
    (hD : ∀ z ≥ 0, Integrable (fun X ↦ Real.exp (z * X) * D X))
    (hmeas : ∀ T ≥ 0, AEStronglyMeasurable (V T) volume)
    (hnonneg : ∀ T ≥ 0, ∀ X, 0 ≤ V T X)
    (hdom : ∀ T ≥ 0, ∀ X, V T X ≤ Real.exp T * D X)
    (hweak : SatisfiesCompactHeatBalance p b V) (z : ℝ) (hz : 0 ≤ z) (T : ℝ) (hT : 0 ≤ T) :
    weightedHeatMoment V z T + (1 - rho p ^ 2) * (∫ t in (0 : ℝ)..T, weightedHeatStrip p b z t) =
      ∫ X : ℝ, Real.exp (z * X) * initialHeatDensity p X := by
  let f₀ := fun X : ℝ ↦ Real.exp (z * X) * initialHeatDensity p X
  let fT := fun X : ℝ ↦ Real.exp (z * X) * V T X
  have hI₀ : Integrable f₀ := weightedInitialHeat_integrable (by linarith)
  have hIT : Integrable fT := by
    have hcont : Continuous (fun X : ℝ ↦ Real.exp (z * X)) := by fun_prop
    apply ((hD z hz).const_mul (Real.exp T)).mono'
      (hcont.aestronglyMeasurable.mul (hmeas T hT))
    apply Eventually.of_forall
    intro X
    simp only [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hnonneg T hT X))]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hdom T hT X) (Real.exp_pos _).le
  have hleft := ((tendsto_heatCutoff_integral hIT).const_mul (Real.exp (-(z ^ 2) * T))).add_const
    ((1 - rho p ^ 2) * (∫ t in (0 : ℝ)..T, weightedHeatStrip p b z t))
  have hright := (tendsto_heatCutoff_integral hI₀).add
    (tendsto_heatCutoff_error hnonneg hdom (hD z hz) hT)
  have heq : ∀ᶠ R : ℝ in atTop,
      (Real.exp (-(z ^ 2) * T) * ∫ X : ℝ, heatCutoff R X * fT X) +
        (1 - rho p ^ 2) * (∫ t in (0 : ℝ)..T, weightedHeatStrip p b z t) =
      (∫ X : ℝ, heatCutoff R X * f₀ X) +
        ∫ t in (0 : ℝ)..T, Real.exp (-(z ^ 2) * t) *
          (∫ X : ℝ, (deriv (deriv (heatCutoff R)) X + 2 * z * deriv (heatCutoff R) X) *
            (Real.exp (z * X) * V t X)) := by
    filter_upwards [eventually_ge_atTop (max 1 (mu p))] with R hR
    have hR' : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
    have hcomp : HasCompactSupport (heatCutoff R) := by
      change HasCompactSupport (fun X : ℝ ↦ heatBump (R⁻¹ • X))
      exact heatBump.hasCompactSupport.comp_smul (inv_ne_zero hR'.ne')
    have hh := hweak (heatCutoff R) (heatCutoff_contDiff R) hcomp z hz T hT
    have hsource :
        (∫ t in (0 : ℝ)..T, Real.exp ((1 - z ^ 2) * t) *
          (∫ X in logBoundary p b t..mu p, heatCutoff R X * Real.exp ((rho p + z) * X))) =
        ∫ t in (0 : ℝ)..T, weightedHeatStrip p b z t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hT] at ht
      have hg := boundaryGap_mem_Icc hb ht.1
      have hφ₀ : 0 ≤ logBoundary p b t := by
        have h := hg.2
        unfold boundaryGap at h
        linarith
      have hφμ : logBoundary p b t ≤ mu p := sub_nonneg.mp hg.1
      unfold weightedHeatStrip
      apply congrArg (fun A : ℝ ↦ Real.exp ((1 - z ^ 2) * t) * A)
      apply intervalIntegral.integral_congr
      intro X hX
      rw [uIcc_of_le hφμ] at hX
      have hXR : |X| ≤ R := by
        rw [abs_of_nonneg (hφ₀.trans hX.1)]
        exact hX.2.trans ((le_max_right _ _).trans hR)
      simp only [heatCutoff_eq_one hR' hXR, one_mul]
    rw [hsource] at hh
    exact hh
  have h := tendsto_nhds_unique (hleft.congr' heq) hright
  simpa only [weightedHeatMoment, fT, f₀, add_zero] using h

/-- The cutoff version of the weak heat identity suffices for both normalized
Laplace inputs. -/
theorem gap_inputs_of_compactHeatBalance {p : Parameters} {b : ℝ → ℝ} {D : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (V : ℝ → ℝ → ℝ)
    (hD : ∀ z ≥ 0, Integrable (fun X ↦ Real.exp (z * X) * D X))
    (hmeas : ∀ T ≥ 0, AEStronglyMeasurable (V T) volume)
    (hnonneg : ∀ T ≥ 0, ∀ X, 0 ≤ V T X)
    (hdom : ∀ T ≥ 0, ∀ X, V T X ≤ Real.exp T * D X)
    (hweak : SatisfiesCompactHeatBalance p b V) :
    IntegrableOn (rescaledGap p b) (Ioi 0) ∧ SatisfiesGapEquation p (boundaryGap p b) :=
  gap_inputs_of_perpetualHeatBalance hb V hD hmeas hnonneg hdom
    (weightedHeatBalance_of_compactHeatBalance hb hD hmeas hnonneg hdom hweak)

end AmericanPut
