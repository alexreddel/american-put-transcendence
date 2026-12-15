import AmericanPut.Analysis.SpatialCutoff
import AmericanPut.Stochastic.GaussianAdjoint
import Mathlib.MeasureTheory.Integral.Prod

/-! # Vanishing error of the spatial cutoff in an adjoint Gaussian test -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory Set
open AmericanPut.Analysis
open scoped Topology Interval ContDiff

noncomputable def adjointCutoffResidual (k x T R y t : ℝ) : ℝ :=
  (deriv (deriv (spatialCutoff R)) y - (k - 1) * deriv (spatialCutoff R) y) *
      adjointPutKernel k x T y t +
    2 * deriv (spatialCutoff R) y * deriv (fun u ↦ adjointPutKernel k x T u t) y

noncomputable def adjointCutoffError (P : ℝ → ℝ → ℝ) (k x T R t : ℝ) : ℝ :=
  ∫ y : ℝ, P y t * adjointCutoffResidual k x T R y t

theorem adjointCutoffResidual_eq_zero {k x T R y t : ℝ}
    (hR : 0 < R) (hy : 2 * R ≤ |y|) : adjointCutoffResidual k x T R y t = 0 := by
  simp [adjointCutoffResidual, deriv_spatialCutoff_eq_zero hR hy,
    deriv2_spatialCutoff_eq_zero hR hy]

private theorem adjointCutoffError_measurable {P : ℝ → ℝ → ℝ}
    (hP : Measurable (fun z : ℝ × ℝ ↦ P z.1 z.2)) (k x T R : ℝ) :
    Measurable (adjointCutoffError P k x T R) := by
  have h₁ := (contDiff_infty_iff_deriv.mp (spatialCutoff_contDiff R)).2
  have hχ₁ : Measurable (deriv (spatialCutoff R)) := h₁.continuous.measurable
  have hχ₂ : Measurable (deriv (deriv (spatialCutoff R))) :=
    (h₁.continuous_deriv (by simp)).measurable
  have hprice : Measurable (fun z : ℝ × ℝ ↦ P z.2 z.1) := hP.comp measurable_swap
  have hH : Measurable (fun z : ℝ × ℝ ↦ adjointPutKernel k x T z.2 z.1) := by
    unfold adjointPutKernel heatGaussian
    fun_prop
  have hHd : Measurable (fun z : ℝ × ℝ ↦ deriv (fun y ↦ adjointPutKernel k x T y z.1) z.2) := by
    simp_rw [adjointPutKernel_deriv_space]
    have hcoef : Measurable (fun z : ℝ × ℝ ↦
        -((z.2 - (x + (k - 1) * (T - z.1))) / (2 * (T - z.1)))) := by fun_prop
    exact hcoef.mul hH
  have hres : Measurable (fun z : ℝ × ℝ ↦ adjointCutoffResidual k x T R z.2 z.1) := by
    exact (((hχ₂.comp measurable_snd).sub ((hχ₁.comp measurable_snd).const_mul (k - 1))).mul hH).add
      (((hχ₁.comp measurable_snd).const_mul 2).mul hHd)
  exact (hprice.mul hres).stronglyMeasurable.integral_prod_right'.measurable

/-- For a fixed positive cutoff radius the spatial error integrand has compact support. -/
theorem adjointCutoffError_spatialIntegrable {P : ℝ → ℝ → ℝ} {k x T R t : ℝ}
    (hP : Measurable (fun z : ℝ × ℝ ↦ P z.1 z.2)) (hbound : ∀ y t, ‖P y t‖ ≤ 1)
    (hR : 1 ≤ R) :
    Integrable (fun y ↦ P y t * adjointCutoffResidual k x T R y t) := by
  have h₁ := (contDiff_infty_iff_deriv.mp (spatialCutoff_contDiff R)).2
  have hχ₁ : Continuous (deriv (spatialCutoff R)) := h₁.continuous
  have hχ₂ : Continuous (deriv (deriv (spatialCutoff R))) := h₁.continuous_deriv (by simp)
  have hres : Continuous (fun y ↦ adjointCutoffResidual k x T R y t) := by
    simp_rw [adjointCutoffResidual, adjointPutKernel_deriv_space]
    unfold adjointPutKernel heatGaussian
    fun_prop
  have hresInt : Integrable (fun y ↦ adjointCutoffResidual k x T R y t) := by
    apply hres.integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-2 * R) (2 * R)) isCompact_Icc ?_
    intro y hy
    have hRpos : 0 < R := zero_lt_one.trans_le hR
    have hlt : |y| < 2 * R := by
      by_contra! h
      exact hy (adjointCutoffResidual_eq_zero hRpos h)
    obtain ⟨hl, hr⟩ := abs_lt.mp hlt
    exact ⟨by linarith, hr.le⟩
  have hslice : Measurable (fun y : ℝ ↦ P y t) := hP.comp (measurable_id.prodMk measurable_const)
  refine hresInt.mono (hslice.aestronglyMeasurable.mul hresInt.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hbound y t)

private theorem integral_adjointPutKernel_le_one {k x T t : ℝ} (hk : 0 ≤ k) (ht : t < T) :
    (∫ y : ℝ, adjointPutKernel k x T y t) ≤ 1 := by
  rw [adjointPutKernel_mass k x T ht]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk)
    (sub_nonneg.mpr ht.le))

theorem integrable_deriv_adjointPutKernel (k x T : ℝ) {t : ℝ} (ht : t < T) :
    Integrable (deriv (fun y ↦ adjointPutKernel k x T y t)) := by
  let s := T - t
  let m := x + (k - 1) * s
  let A := (Real.sqrt (4 * Real.pi * s))⁻¹
  have hs : 0 < s := sub_pos.mpr ht
  have hb : 0 < (1 : ℝ) / (4 * s) := by positivity
  have hi := ((integrable_mul_exp_neg_mul_sq hb).comp_sub_right m).const_mul
    (-(Real.exp (-k * s) * A / (2 * s)))
  refine hi.congr (Eventually.of_forall fun y ↦ ?_)
  rw [adjointPutKernel_deriv_space]
  change -(Real.exp (-k * s) * A / (2 * s)) *
    ((y - m) * Real.exp (-(1 / (4 * s)) * ((y - m) ^ 2))) =
      -((y - m) / (2 * s)) * (Real.exp (-k * s) * (A * Real.exp (-((y - m)^2) / (4 * s))))
  rw [show -(1 / (4 * s)) * (y - m) ^ 2 = -((y - m) ^ 2) / (4 * s) by ring]
  ring

private theorem integral_norm_adjointPutKernel_deriv_le {k x T t b : ℝ}
    (hk : 0 ≤ k) (ht : t ≤ b) (hb : b < T) :
    (∫ y : ℝ, ‖deriv (fun u ↦ adjointPutKernel k x T u t) y‖) ≤
      (2 * Real.sqrt (T - b))⁻¹ * ∫ z : ℝ, |z| * heatGaussian 1 z := by
  let s := T - t
  let m := x + (k - 1) * s
  have hs : 0 < s := sub_pos.mpr (ht.trans_lt hb)
  have hS : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hcoef : Real.sqrt s / (2 * s) = (2 * Real.sqrt s)⁻¹ := by
    field_simp [hs.ne', hS.ne']
    nlinarith [Real.sq_sqrt hs.le]
  have hnormal (y : ℝ) : ‖deriv (fun u ↦ adjointPutKernel k x T u t) y‖ =
      (|y - m| / (2 * s)) * adjointPutKernel k x T y t := by
    rw [adjointPutKernel_deriv_space, norm_mul, norm_neg,
      Real.norm_of_nonneg (adjointPutKernel_nonneg k x T y t), norm_div,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) hs.le : 0 ≤ 2 * (T - t)), Real.norm_eq_abs]
  simp_rw [hnormal]
  rw [adjointPutKernel_integral k x T (ht.trans_lt hb) (fun y ↦ |y - m| / (2 * s))]
  have hscale : (∫ z : ℝ, (|m + Real.sqrt s * z - m| / (2 * s)) * heatGaussian 1 z) =
      (2 * Real.sqrt s)⁻¹ * ∫ z : ℝ, |z| * heatGaussian 1 z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change (|m + Real.sqrt s * z - m| / (2 * s)) * heatGaussian 1 z =
      (2 * Real.sqrt s)⁻¹ * (|z| * heatGaussian 1 z)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hS, ← hcoef]
    ring
  change Real.exp (-k * s) * (∫ z : ℝ, (|m + Real.sqrt s * z - m| / (2 * s)) *
    heatGaussian 1 z) ≤ _
  rw [hscale]
  have hd : Real.exp (-k * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hs.le)
  have hmoment : 0 ≤ ∫ z : ℝ, |z| * heatGaussian 1 z :=
    integral_nonneg fun z ↦ mul_nonneg (abs_nonneg _) (heatGaussian_nonneg _ _)
  calc
    _ ≤ (2 * Real.sqrt s)⁻¹ * ∫ z : ℝ, |z| * heatGaussian 1 z :=
      mul_le_of_le_one_left (by positivity) hd
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hmoment
      apply inv_anti₀ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.sqrt_le_sqrt
      dsimp [s]
      linarith

/-- The spatial integral of the adjoint cutoff terms is uniformly
bounded by a constant times the inverse cutoff radius. -/
theorem exists_adjointCutoffError_bound {P : ℝ → ℝ → ℝ} {k x T b : ℝ}
    (hbound : ∀ y t, ‖P y t‖ ≤ 1) (hk : 0 ≤ k) (hb : b < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R ≥ 1, ∀ t ≤ b, ‖adjointCutoffError P k x T R t‖ ≤ C * R⁻¹ := by
  obtain ⟨L, hL, hcut⟩ := exists_spatialCutoff_deriv_bounds
  let D := (2 * Real.sqrt (T - b))⁻¹ * ∫ z : ℝ, |z| * heatGaussian 1 z
  have hD : 0 ≤ D := mul_nonneg (by positivity)
    (integral_nonneg fun z ↦ mul_nonneg (abs_nonneg _) (heatGaussian_nonneg _ _))
  let C := L * (1 + ‖k - 1‖) + 2 * L * D
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro R hR t ht
  have hspace : ‖adjointCutoffError P k x T R t‖ ≤ C * R⁻¹ := by
    let H := fun y ↦ adjointPutKernel k x T y t
    let d1 := L * (1 + ‖k - 1‖) * R⁻¹
    let d2 := 2 * L * R⁻¹
    have hd1 : 0 ≤ d1 := by dsimp [d1]; positivity
    have hd2 : 0 ≤ d2 := by dsimp [d2]; positivity
    unfold adjointCutoffError
    calc
      _ ≤ ∫ y : ℝ, d1 * H y + d2 * ‖deriv H y‖ := by
        apply norm_integral_le_of_norm_le
          (((adjointPutKernel_integrable k x T (ht.trans_lt hb)).const_mul d1).add
            ((integrable_deriv_adjointPutKernel k x T (ht.trans_lt hb)).norm.const_mul d2))
        apply Eventually.of_forall
        intro y
        rw [norm_mul]
        apply (mul_le_of_le_one_left (norm_nonneg _) (hbound y t)).trans
        unfold adjointCutoffResidual
        apply (norm_add_le _ _).trans
        rw [norm_mul, Real.norm_of_nonneg (adjointPutKernel_nonneg k x T y t), norm_mul,
          norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        apply add_le_add
        · apply mul_le_mul_of_nonneg_right _ (adjointPutKernel_nonneg k x T y t)
          calc
            _ ≤ ‖deriv (deriv (spatialCutoff R)) y‖ +
                ‖(k - 1) * deriv (spatialCutoff R) y‖ := norm_sub_le _ _
            _ ≤ L * R⁻¹ + ‖k - 1‖ * (L * R⁻¹) := by
              rw [norm_mul]
              exact add_le_add (hcut R hR y).2
                (mul_le_mul_of_nonneg_left (hcut R hR y).1 (norm_nonneg _))
            _ = d1 := by dsimp [d1]; ring
        · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact (mul_le_mul_of_nonneg_left (hcut R hR y).1 (by norm_num)).trans_eq (by
            dsimp [d2]; ring)
      _ = d1 * (∫ y : ℝ, H y) + d2 * (∫ y : ℝ, ‖deriv H y‖) := by
        rw [integral_add ((adjointPutKernel_integrable k x T (ht.trans_lt hb)).const_mul d1)
          ((integrable_deriv_adjointPutKernel k x T (ht.trans_lt hb)).norm.const_mul d2),
          integral_const_mul, integral_const_mul]
      _ ≤ d1 * 1 + d2 * D := add_le_add
        (mul_le_mul_of_nonneg_left (integral_adjointPutKernel_le_one hk (ht.trans_lt hb)) hd1)
        (mul_le_mul_of_nonneg_left (integral_norm_adjointPutKernel_deriv_le hk ht hb) hd2)
      _ = C * R⁻¹ := by dsimp [d1, d2, C]; ring
  exact hspace

/-- The time slice of the spatial cutoff error is integrable on any interval
ending strictly before the terminal time of the adjoint kernel. -/
theorem adjointCutoffError_intervalIntegrable {P : ℝ → ℝ → ℝ} {k x T R a b : ℝ}
    (hP : Measurable (fun z : ℝ × ℝ ↦ P z.1 z.2)) (hbound : ∀ y t, ‖P y t‖ ≤ 1) (hk : 0 ≤ k) (hR : 1 ≤ R) (hab : a ≤ b) (hb : b < T) :
    IntervalIntegrable (adjointCutoffError P k x T R) volume a b := by
  obtain ⟨C, _, hC⟩ := exists_adjointCutoffError_bound (x := x) hbound hk hb
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  let : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  exact (integrable_const (C * R⁻¹)).mono' (adjointCutoffError_measurable hP k x T R).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hC R hR t ht.2)

/-- The adjoint terms involving derivatives of the spatial cutoff have total
integral tending to zero as the support expands. -/
theorem tendsto_cutoff_error {P : ℝ → ℝ → ℝ} {k x T a b : ℝ}
    (hbound : ∀ y t, ‖P y t‖ ≤ 1) (hk : 0 ≤ k) (hab : a ≤ b) (hb : b < T) :
    Tendsto (fun R : ℝ ↦ ∫ t in a..b, adjointCutoffError P k x T R t) atTop (𝓝 0) := by
  obtain ⟨C, _, hspace⟩ := exists_adjointCutoffError_bound (x := x) hbound hk hb
  have hl := (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0)).const_mul
    (C * |b - a|)
  rw [mul_zero] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_const_nhds.squeeze' hl (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hintervalBound : ∀ t ∈ uIoc a b, ‖adjointCutoffError P k x T R t‖ ≤ C * R⁻¹ := by
    rw [uIoc_of_le hab]
    exact fun t ht ↦ hspace R hR t ht.2
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hintervalBound).trans_eq (by ring)

end AmericanPut.Stochastic
