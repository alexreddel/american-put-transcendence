import AmericanPut.Analysis.PerpetualHeat
import AmericanPut.Analysis.SpatialCutoff

/-!
# Removing spatial cutoffs from the adjoint heat balance

The transformed price excess is dominated by a spatially integrable initial
profile. Exponentially weighted compact tests therefore approximate the full
adjoint exponentials, and the spatial derivative terms of the cutoff vanish.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open Analysis (spatialCutoff spatialCutoff_contDiff spatialCutoff_eq_one
  spatialCutoff_hasCompactSupport exists_spatialCutoff_deriv_bounds tendsto_spatialCutoff_integral)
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

private theorem heatCutoff_derivative_bound (z : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ R ≥ 1, ∀ X : ℝ,
      ‖deriv (deriv (spatialCutoff R)) X + 2 * z * deriv (spatialCutoff R) X‖ ≤ A * R⁻¹ := by
  obtain ⟨C, hC, hderiv⟩ := exists_spatialCutoff_deriv_bounds
  refine ⟨C + 2 * ‖z‖ * C, by positivity, ?_⟩
  intro R hR X
  obtain ⟨h₁, h₂⟩ := hderiv R hR X
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul (2 : ℝ), Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    _ ≤ C * R⁻¹ + 2 * ‖z‖ * (C * R⁻¹) :=
      add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ (by positivity))
    _ = _ := by ring

private theorem tendsto_heatCutoff_error {D : ℝ → ℝ} {V : ℝ → ℝ → ℝ}
    (hnonneg : ∀ t ≥ 0, ∀ X, 0 ≤ V t X)
    (hdom : ∀ t ≥ 0, ∀ X, V t X ≤ Real.exp t * D X)
    {z T : ℝ} (hI₀ : Integrable (fun X ↦ Real.exp (z * X) * D X)) (hT : 0 ≤ T) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..T, Real.exp (-(z ^ 2) * t) *
      (∫ X : ℝ, (deriv (deriv (spatialCutoff R)) X + 2 * z * deriv (spatialCutoff R) X) *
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
  let d := fun X ↦ deriv (deriv (spatialCutoff R)) X + 2 * z * deriv (spatialCutoff R) X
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
  have hleft := ((tendsto_spatialCutoff_integral hIT).const_mul (Real.exp (-(z ^ 2) * T))).add_const
    ((1 - rho p ^ 2) * (∫ t in (0 : ℝ)..T, weightedHeatStrip p b z t))
  have hright := (tendsto_spatialCutoff_integral hI₀).add
    (tendsto_heatCutoff_error hnonneg hdom (hD z hz) hT)
  have heq : ∀ᶠ R : ℝ in atTop,
      (Real.exp (-(z ^ 2) * T) * ∫ X : ℝ, spatialCutoff R X * fT X) +
        (1 - rho p ^ 2) * (∫ t in (0 : ℝ)..T, weightedHeatStrip p b z t) =
      (∫ X : ℝ, spatialCutoff R X * f₀ X) +
        ∫ t in (0 : ℝ)..T, Real.exp (-(z ^ 2) * t) *
          (∫ X : ℝ, (deriv (deriv (spatialCutoff R)) X + 2 * z * deriv (spatialCutoff R) X) *
            (Real.exp (z * X) * V t X)) := by
    filter_upwards [eventually_ge_atTop (max 1 (mu p))] with R hR
    have hR' : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
    have hcomp := spatialCutoff_hasCompactSupport hR'
    have hh := hweak (spatialCutoff R) (spatialCutoff_contDiff R) hcomp z hz T hT
    have hsource :
        (∫ t in (0 : ℝ)..T, Real.exp ((1 - z ^ 2) * t) *
          (∫ X in logBoundary p b t..mu p, spatialCutoff R X * Real.exp ((rho p + z) * X))) =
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
      simp only [spatialCutoff_eq_one hR' hXR, one_mul]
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
