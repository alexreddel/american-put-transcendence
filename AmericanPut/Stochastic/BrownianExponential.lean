import AmericanPut.Stochastic.Bridge
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Martingale.Basic

/-! # Exponential martingales for the Brownian stock model -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

/-- The exponential with the Gaussian cumulant removed. -/
noncomputable def brownianExponential (W : ℝ≥0 → Ω → ℝ) (c : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (c * W t ω - c ^ 2 / 2 * (t : ℝ))

private theorem gaussianExp (c : ℝ) (t : ℝ≥0) {Y : Ω → ℝ}
    (hY : HasLaw Y (gaussianReal 0 t) μ) :
    Integrable (fun ω ↦ Real.exp (c * Y ω - c ^ 2 / 2 * (t : ℝ))) μ ∧
    (∫ ω, Real.exp (c * Y ω - c ^ 2 / 2 * (t : ℝ)) ∂μ) = 1 := by
  have hf (ω : Ω) : Real.exp (c * Y ω - c ^ 2 / 2 * (t : ℝ)) =
      Real.exp (-(c ^ 2 / 2 * (t : ℝ))) * Real.exp (c * Y ω) := by
    rw [sub_eq_add_neg, Real.exp_add, mul_comm]
  simp_rw [hf]
  refine ⟨(hY.integrable_comp (integrable_exp_mul_gaussianReal c)).const_mul _, ?_⟩
  rw [integral_const_mul]
  change Real.exp (-(c ^ 2 / 2 * (t : ℝ))) * mgf Y μ c = 1
  rw [mgf_gaussianReal hY, zero_mul, zero_add, ← Real.exp_add, ← Real.exp_zero]
  congr 1
  ring

/-- A Brownian increment over a deterministic interval is independent of the natural past. -/
theorem indep_increment_natural (hW : IsPreBrownianReal W μ)
    (hm : ∀ t, StronglyMeasurable (W t)) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance)
      (Filtration.natural W hm s) μ := by
  rw [Filtration.natural_eq_comap]
  have ht : s + (t - s) = t := by rw [add_comm, tsub_add_cancel_of_le hst]
  have hi := (hW.indepFun_shift s).comp
    (measurable_pi_apply (t - s)) (measurable_id (α := Set.Iic s → ℝ))
  simpa only [Function.comp_def, Function.id_def, ht, IndepFun, Kernel.IndepFun, Indep] using hi

/-- Independent future Brownian increments make the Gaussian exponential a martingale. -/
theorem martingale_brownianExponential [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ)
    (ha : StronglyAdapted F W) (hind : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) μ)
    (c : ℝ) :
    Martingale (brownianExponential W c) F μ := by
  have hmeas (s : ℝ≥0) : StronglyMeasurable[F s] (brownianExponential W c s) :=
    (Real.measurable_exp.comp ((measurable_const.mul (ha s).measurable).sub
      measurable_const)).stronglyMeasurable
  refine ⟨hmeas, fun s t hst ↦ ?_⟩
  let Y (ω : Ω) := W t ω - W s ω
  let G (ω : Ω) := Real.exp (c * Y ω - c ^ 2 / 2 * ((t - s : ℝ≥0) : ℝ))
  have ht : s + (t - s) = t := by rw [add_comm, tsub_add_cancel_of_le hst]
  have hY : HasLaw Y (gaussianReal 0 (t - s)) μ := by
    simpa only [Y, ht] using (hW.shift s).hasLaw_eval (t - s)
  obtain ⟨hGi, hGmean⟩ := gaussianExp c (t - s) hY
  have hf : brownianExponential W c t = brownianExponential W c s * G := by
    ext ω
    rw [Pi.mul_apply, brownianExponential, brownianExponential]
    simp only [G, Y, ← Real.exp_add, NNReal.coe_sub hst]
    congr 1
    ring
  have hMi : Integrable (brownianExponential W c s * G) μ := by
    rw [← hf]
    exact (gaussianExp c t (hW.hasLaw_eval t)).1
  have hGY : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] G :=
    (Real.measurable_exp.comp ((measurable_const.mul (comap_measurable Y)).sub
      measurable_const)).stronglyMeasurable
  have hy : Measurable Y := ((ha t).measurable.mono (F.le t) le_rfl).sub
    ((ha s).measurable.mono (F.le s) le_rfl)
  have hi := condExp_indep_eq hy.comap_le (F.le s) hGY (hind s t hst)
  rw [hf]
  refine (condExp_mul_of_stronglyMeasurable_left (hmeas s) hMi hGi).trans ?_
  filter_upwards [hi] with ω hω
  change (∫ x, G x ∂μ) = 1 at hGmean
  simp only [Pi.mul_apply, hω, hGmean, mul_one]

/-- The exponential martingale in the natural Brownian filtration. -/
theorem martingale_brownianExponential_natural [IsProbabilityMeasure μ]
    (hW : IsPreBrownianReal W μ) (hm : ∀ t, StronglyMeasurable (W t)) (c : ℝ) :
    Martingale (brownianExponential W c) (Filtration.natural W hm) μ :=
  martingale_brownianExponential hW (Filtration.stronglyAdapted_natural hm)
    (fun _ _ hst ↦ indep_increment_natural hW hm hst) c

end AmericanPut.Stochastic
