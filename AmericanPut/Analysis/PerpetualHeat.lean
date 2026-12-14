import AmericanPut.Analysis.Normalization
import AmericanPut.Analysis.InitialContinuation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Heat mass of the perpetual price minus the finite-maturity price

After the heat change of variables, the price difference has a signed source
on the strip between the finite and perpetual exercise boundaries. The results
below take the finite-time mass balance as a hypothesis and derive exponential
gap estimates from it.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Topology

/-- The spatial integral of the magnitude of the strip source before the
constant factor `1 - ρ²`. The parameter `z` is the spatial exponent in the
adjoint test function `exp (z * X - z² * t)`. -/
noncomputable def weightedHeatStrip (p : Parameters) (b : ℝ → ℝ) (z t : ℝ) : ℝ :=
  Real.exp ((1 - z ^ 2) * t) *
    (∫ X in logBoundary p b t..mu p, Real.exp ((rho p + z) * X))

/-- At nonnegative maturities, the transformed boundary lies between its expiry
and perpetual levels. -/
theorem one_sub_rho_sq_pos (p : Parameters) : 0 < 1 - rho p ^ 2 := by
  nlinarith only [mul_pos (one_sub_rho_pos p) (one_add_rho_pos p)]

theorem logBoundary_mem_Icc {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 ≤ t) :
    logBoundary p b t ∈ Icc 0 (mu p) := by
  obtain ⟨h₀, h₁⟩ := boundaryGap_mem_Icc hb ht
  unfold boundaryGap at h₀ h₁
  exact ⟨by linarith, by linarith⟩

theorem continuousOn_weightedHeatStrip {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (z : ℝ) :
    ContinuousOn (weightedHeatStrip p b z) (Ici 0) := by
  have hg : ContinuousOn (logBoundary p b) (Ici 0) := by
    have hh := (continuousOn_const (c := mu p)).sub (continuousOn_boundaryGap hb)
    change ContinuousOn (fun x ↦ mu p - boundaryGap p b x) (Ici 0) at hh
    simpa only [boundaryGap, sub_sub_cancel] using hh
  have hf : Continuous (fun X : ℝ ↦ Real.exp ((rho p + z) * X)) := by fun_prop
  have hF : Continuous (fun B : ℝ ↦ ∫ X in B..mu p, Real.exp ((rho p + z) * X)) := by
    have he : (fun B : ℝ ↦ ∫ X in B..mu p, Real.exp ((rho p + z) * X)) =
        fun B : ℝ ↦ -(∫ X in mu p..B, Real.exp ((rho p + z) * X)) := by
      funext B
      exact intervalIntegral.integral_symm (mu p) B
    rw [he]
    exact (intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) (mu p)).neg
  have hweight : Continuous (fun t : ℝ ↦ Real.exp ((1 - z ^ 2) * t)) := by fun_prop
  exact hweight.continuousOn.mul (hF.comp_continuousOn hg)

private theorem rescaledGap_le_heatStrip {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-|rho p| * mu p) * rescaledGap p b t ≤ weightedHeatStrip p b 0 t := by
  have hφ := logBoundary_mem_Icc hb ht
  have hcont : Continuous (fun X : ℝ ↦ Real.exp (rho p * X)) := by fun_prop
  have h := intervalIntegral.integral_mono_on (f := fun _ : ℝ ↦ Real.exp (-|rho p| * mu p))
    (g := fun X : ℝ ↦ Real.exp (rho p * X)) (μ := volume) hφ.2
    (continuous_const.intervalIntegrable _ _) (hcont.intervalIntegrable _ _) (fun X hX ↦ by
      apply Real.exp_le_exp.mpr
      have hx0 := hφ.1.trans hX.1
      calc
        -|rho p| * mu p ≤ -|rho p| * X :=
          mul_le_mul_of_nonpos_left hX.2 (neg_nonpos.mpr (abs_nonneg _))
        _ ≤ rho p * X := mul_le_mul_of_nonneg_right (neg_abs_le _) hx0)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  simp only [weightedHeatStrip, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, one_mul,
    add_zero, rescaledGap]
  rw [mul_left_comm, mul_comm (Real.exp (-|rho p| * mu p)), boundaryGap]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- Nonnegative remaining heat mass at each finite time bounds the total
strip source and gives absolute integrability of the rescaled gap. -/
theorem integrable_rescaledGap_of_heatMassBalance {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (mass : ℝ → ℝ) (initialMass : ℝ)
    (hmass : ∀ T ≥ 0, 0 ≤ mass T)
    (hbalance : ∀ T ≥ 0, mass T + (1 - rho p ^ 2) *
        (∫ t in (0 : ℝ)..T, weightedHeatStrip p b 0 t) = initialMass) :
    IntegrableOn (rescaledGap p b) (Ioi 0) := by
  let c := Real.exp (-|rho p| * mu p)
  have hc : 0 < c := Real.exp_pos _
  have hρ := one_sub_rho_sq_pos p
  have hcont : ContinuousOn (rescaledGap p b) (Ici 0) :=
    Real.continuous_exp.continuousOn.mul (continuousOn_boundaryGap hb)
  have hloc (T : ℝ) : IntegrableOn (rescaledGap p b) (Ioc 0 T) := by
    have hcont' : ContinuousOn (rescaledGap p b) (Icc 0 T) := hcont.mono (fun _ hx ↦ hx.1)
    exact hcont'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (initialMass / (1 - rho p ^ 2) / c)
    0 hloc tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hI : IntervalIntegrable (rescaledGap p b) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (hloc T)
  rw [intervalIntegral.integral_congr (g := rescaledGap p b) (fun t ht ↦ by
    rw [uIcc_of_le hT] at ht
    exact Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (boundaryGap_mem_Icc hb ht.1).1))]
  apply (le_div_iff₀ hc).2
  have hstrip : IntervalIntegrable (weightedHeatStrip p b 0) volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
    have hh : ContinuousOn (weightedHeatStrip p b 0) (Icc 0 T) :=
      (continuousOn_weightedHeatStrip hb 0).mono (fun _ hx ↦ hx.1)
    exact hh.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hcmp := intervalIntegral.integral_mono_on hT (hI.const_mul c) hstrip
    (fun t ht ↦ rescaledGap_le_heatStrip hb ht.1)
  rw [intervalIntegral.integral_const_mul] at hcmp
  rw [mul_comm _ c]
  apply hcmp.trans
  apply (le_div_iff₀ hρ).2
  linarith [hbalance T hT, hmass T hT]

private theorem integral_exp_mul_real (a b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    (∫ X in a..b, Real.exp (c * X)) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div]
  exact integral_exp_mul_complex (by exact_mod_cast hc)

private theorem weightedHeatStrip_eq {p : Parameters} {b : ℝ → ℝ} {z : ℝ}
    (ha : rho p + z ≠ 0) (t : ℝ) :
    weightedHeatStrip p b z t =
      (Real.exp ((rho p + z) * mu p) / (rho p + z)) *
        (Real.exp ((1 - z ^ 2) * t) * (1 - Real.exp (-(rho p + z) * boundaryGap p b t))) := by
  unfold weightedHeatStrip
  rw [integral_exp_mul_real _ _ ha]
  have he : Real.exp ((rho p + z) * logBoundary p b t) =
      Real.exp ((rho p + z) * mu p) * Real.exp (-(rho p + z) * boundaryGap p b t) := by
    rw [← Real.exp_add, boundaryGap]
    congr 1
    ring
  rw [he]
  ring

/-- The weighted perpetual price on the spatial region `X ≤ μ`. -/
noncomputable def perpetualHeatEnvelope (p : Parameters) (X : ℝ) : ℝ :=
  (Iic (mu p)).indicator
    (fun x ↦ (1 + rho p) / 2 * Real.exp (-(1 - rho p) * mu p) * Real.exp x) X

theorem perpetualHeatEnvelope_integrable {p : Parameters} {z : ℝ} (hz : -1 < z) :
    Integrable (fun X ↦ Real.exp (z * X) * perpetualHeatEnvelope p X) := by
  have h₀ : IntegrableOn (fun X ↦ (1 + rho p) / 2 * Real.exp (-(1 - rho p) * mu p) *
      Real.exp ((z + 1) * X)) (Iic (mu p)) :=
    (integrableOn_exp_mul_Iic (by linarith : 0 < z + 1) (mu p)).const_mul _
  apply (h₀.integrable_indicator measurableSet_Iic).congr
  apply Eventually.of_forall
  intro X
  change (Iic (mu p)).indicator (fun x ↦ (1 + rho p) / 2 * Real.exp (-(1 - rho p) * mu p) *
    Real.exp ((z + 1) * x)) X = Real.exp (z * X) * perpetualHeatEnvelope p X
  by_cases hc : X ∈ Iic (mu p)
  · simp only [perpetualHeatEnvelope, indicator_of_mem hc]
    rw [mul_left_comm (Real.exp (z * X)), ← Real.exp_add]
    congr 2
    ring
  · simp [perpetualHeatEnvelope, hc]

/-- The transformed perpetual value minus the expiry payoff at time zero.
The perpetual continuation value contributes the left exponential, and the
expiry payoff contributes the two exponentials on `0 < X ≤ μ`. -/
noncomputable def initialHeatDensity (p : Parameters) (X : ℝ) : ℝ :=
  perpetualHeatEnvelope p X -
    (Ioc 0 (mu p)).indicator (fun x ↦ Real.exp (rho p * x)) X +
    (Ioc 0 (mu p)).indicator (fun x ↦ Real.exp (-x)) X

private theorem initialHeatDensity_weighted (p : Parameters) (z X : ℝ) :
    Real.exp (z * X) * initialHeatDensity p X =
      (Iic (mu p)).indicator (fun x ↦ (1 + rho p) / 2 * Real.exp (-(1 - rho p) * mu p) *
        Real.exp ((z + 1) * x)) X -
      (Ioc 0 (mu p)).indicator (fun x ↦ Real.exp ((rho p + z) * x)) X +
      (Ioc 0 (mu p)).indicator (fun x ↦ Real.exp ((z - 1) * x)) X := by
  have he₁ : Real.exp (z * X) * Real.exp X = Real.exp ((z + 1) * X) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he₂ : Real.exp (z * X) * Real.exp (rho p * X) = Real.exp ((rho p + z) * X) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he₃ : Real.exp (z * X) * Real.exp (-X) = Real.exp ((z - 1) * X) := by
    rw [← Real.exp_add]
    congr 1
    ring
  by_cases hc : X ∈ Iic (mu p) <;> by_cases hs : X ∈ Ioc 0 (mu p) <;>
    simp [initialHeatDensity, perpetualHeatEnvelope, hc, hs, mul_add, mul_sub,
      mul_left_comm (Real.exp (z * X)),
      he₁, he₂, he₃]

private theorem weightedInitialHeat_parts {p : Parameters} {z : ℝ} (hz : -1 < z) :
    Integrable ((Iic (mu p)).indicator (fun x ↦
      (1 + rho p) / 2 * Real.exp (-(1 - rho p) * mu p) * Real.exp ((z + 1) * x))) ∧
      Integrable ((Ioc 0 (mu p)).indicator (fun x ↦ Real.exp ((rho p + z) * x))) ∧
      Integrable ((Ioc 0 (mu p)).indicator (fun x ↦ Real.exp ((z - 1) * x))) := by
  have h₀ : IntegrableOn (fun X ↦ Real.exp ((z + 1) * X)) (Iic (mu p)) :=
    integrableOn_exp_mul_Iic (by linarith) _
  have h₀' : IntegrableOn (fun X ↦ (1 + rho p) / 2 * Real.exp (-(1 - rho p) * mu p) *
      Real.exp ((z + 1) * X)) (Iic (mu p)) := h₀.const_mul _
  have h₁ (a : ℝ) : IntegrableOn (fun X ↦ Real.exp (a * X)) (Ioc 0 (mu p)) := by
    have h : Continuous (fun X : ℝ ↦ Real.exp (a * X)) := by fun_prop
    exact h.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact ⟨h₀'.integrable_indicator measurableSet_Iic,
    (h₁ (rho p + z)).integrable_indicator measurableSet_Ioc,
    (h₁ (z - 1)).integrable_indicator measurableSet_Ioc⟩

theorem weightedInitialHeat_integrable {p : Parameters} {z : ℝ} (hz : -1 < z) :
    Integrable (fun X ↦ Real.exp (z * X) * initialHeatDensity p X) := by
  simp_rw [initialHeatDensity_weighted]
  obtain ⟨h₀, h₁, h₂⟩ := weightedInitialHeat_parts (p := p) hz
  exact (h₀.sub h₁).add h₂

/-- The explicit weighted mass of the transformed initial excess value. -/
theorem weightedInitialHeat_integral {p : Parameters} {z : ℝ} (hz : 1 < z) :
    (∫ X : ℝ, Real.exp (z * X) * initialHeatDensity p X) =
      (z - rho p) * Real.exp ((rho p + z) * mu p) / (z ^ 2 - 1) -
        (Real.exp ((rho p + z) * mu p) - 1) / (rho p + z) - 1 / (z - 1) := by
  obtain ⟨hin₀, hin₁, hin₂⟩ := weightedInitialHeat_parts (p := p) (show -1 < z by linarith)
  simp_rw [initialHeatDensity_weighted]
  have hsum := integral_add (hin₀.sub hin₁) hin₂
  simp only [Pi.sub_apply] at hsum
  rw [hsum, integral_sub hin₀ hin₁,
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc, integral_const_mul,
    integral_exp_mul_Iic (by linarith : 0 < z + 1)]
  simp only [← intervalIntegral.integral_of_le (mu_pos p).le]
  have ha : 0 < rho p + z := by linarith [(rho_mem_Ioo p).1]
  have hm : 0 < z - 1 := sub_pos.mpr hz
  rw [integral_exp_mul_real _ _ ha.ne', integral_exp_mul_real _ _ hm.ne']
  simp only [mul_zero, Real.exp_zero]
  have he : Real.exp (-(1 - rho p) * mu p) * Real.exp ((z + 1) * mu p) =
      Real.exp ((rho p + z) * mu p) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he' : Real.exp ((z - 1) * mu p) =
      Real.exp ((rho p + z) * mu p) * ((1 - rho p) / 2) := by
    rw [← exp_log_scale, ← Real.exp_add]
    congr 1
    ring
  have hz' : z + 1 ≠ 0 := by linarith
  have hq : z ^ 2 - 1 ≠ 0 := by nlinarith
  rw [he']
  rw [show (1 + rho p) / 2 * Real.exp (-(1 - rho p) * mu p) *
        (Real.exp ((z + 1) * mu p) / (z + 1)) =
      (1 + rho p) / 2 * Real.exp ((rho p + z) * mu p) / (z + 1) by
    rw [← he]
    ring]
  field_simp [hz', ha.ne', hm.ne', hq]
  ring

/-- The finite-time weighted mass balance, with outgoing weighted mass tending
to zero, implies the normalized nonlinear Laplace equation. -/
theorem satisfiesGapEquation_of_weightedHeatMassBalance {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (mass : ℝ → ℝ → ℝ)
    (hlim : ∀ z > 1, Tendsto (mass z) atTop (𝓝 0))
    (hbalance : ∀ z > 1, ∀ T ≥ 0, mass z T + (1 - rho p ^ 2) *
        (∫ t in (0 : ℝ)..T, weightedHeatStrip p b z t) =
          ∫ X : ℝ, Real.exp (z * X) * initialHeatDensity p X) :
    SatisfiesGapEquation p (boundaryGap p b) := by
  intro z hz
  let a := rho p + z
  let q := z ^ 2 - 1
  let E := Real.exp (a * mu p)
  let w := fun t : ℝ ↦ Real.exp (-q * t)
  let f := fun t : ℝ ↦ w t * Real.exp (-a * boundaryGap p b t)
  have ha : 0 < a := by dsimp [a]; linarith [(rho_mem_Ioo p).1]
  have hq : 0 < q := by dsimp [q]; nlinarith
  have hE : 0 < E := Real.exp_pos _
  have hm : 0 < z - 1 := sub_pos.mpr hz
  have hρ := one_sub_rho_sq_pos p
  have hw : IntegrableOn w (Ioi (0 : ℝ)) := integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0
  have hIw : (∫ t in Ioi (0 : ℝ), w t) = 1 / q := by
    simpa [w] using integral_exp_mul_Ioi (neg_neg_of_pos hq) 0
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := by
    have hcw : Continuous w := by dsimp [w]; fun_prop
    have hcf : ContinuousOn f (Ici 0) :=
      hcw.continuousOn.mul (((continuousOn_const (c := -a)).mul
        (continuousOn_boundaryGap hb)).rexp)
    refine hw.mono' ((hcf.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpos := (boundaryGap_mem_Icc hb (show 0 < t from ht).le).1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hpos))
  have hstrip (t : ℝ) : weightedHeatStrip p b z t = (E / a) * (w t - f t) := by
    rw [weightedHeatStrip_eq ha.ne']
    simp only [w, f, q, E, a, neg_sub]
    ring
  have hi : IntegrableOn (weightedHeatStrip p b z) (Ioi 0) := by
    have h : IntegrableOn (fun t ↦ (E / a) * (w t - f t)) (Ioi 0) := (hw.sub hf).const_mul _
    exact Integrable.congr h (Filter.Eventually.of_forall (fun t ↦ (hstrip t).symm))
  have hI := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have hId := (hlim z hz).add (hI.const_mul (1 - rho p ^ 2))
  have hh : ∀ᶠ T : ℝ in atTop,
      mass z T + (1 - rho p ^ 2) * (∫ t in (0 : ℝ)..T, weightedHeatStrip p b z t) =
        ∫ X : ℝ, Real.exp (z * X) * initialHeatDensity p X := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact hbalance z hz T hT
  have hmoment := tendsto_nhds_unique (hId.congr' hh) tendsto_const_nhds
  simp only [zero_add, hstrip, integral_const_mul, integral_sub hw hf, hIw,
    weightedInitialHeat_integral hz] at hmoment
  change (1 - rho p ^ 2) * (E / a * (1 / q - ∫ t in Ioi (0 : ℝ), f t)) =
    (z - rho p) * E / q - (E - 1) / a - 1 / (z - 1) at hmoment
  have hreal : (∫ t in Ioi (0 : ℝ), f t) = (1 + z) * E⁻¹ / ((1 - rho p) * q) := by
    have hco : (1 - rho p ^ 2) * (E / a) ≠ 0 := by positivity
    apply (mul_right_inj' hco).mp
    rw [show (1 - rho p ^ 2) * (E / a) * (∫ t in Ioi (0 : ℝ), f t) =
      (1 - rho p ^ 2) * (E / a) * (1 / q) -
        ((z - rho p) * E / q - (E - 1) / a - 1 / (z - 1)) by
      rw [← hmoment]
      ring]
    field_simp [ha.ne', hq.ne', hm.ne', hE.ne', (one_sub_rho_pos p).ne']
    dsimp [a, q]
    ring
  have hcast := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
  have hexp : ((E⁻¹ : ℝ) : ℂ) = Complex.exp (-((rho p : ℂ) + z) * mu p) := by
    rw [show E⁻¹ = Real.exp (-(a * mu p)) from (Real.exp_neg _).symm]
    simp only [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, a, Complex.ofReal_add]
    congr 1
    ring
  rw [Complex.ofReal_div, Complex.ofReal_mul, hexp] at hcast
  simpa [f, w, q, a, laplaceWeight, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_exp,
    ← integral_complex_ofReal] using hcast

/-- The weighted mass of a transformed price difference at finite time. -/
noncomputable def weightedHeatMoment (V : ℝ → ℝ → ℝ) (z T : ℝ) : ℝ :=
  Real.exp (-(z ^ 2) * T) * ∫ X : ℝ, Real.exp (z * X) * V T X

private theorem weightedHeatMoment_nonneg {V : ℝ → ℝ → ℝ} {z T : ℝ}
    (hnonneg : ∀ X, 0 ≤ V T X) : 0 ≤ weightedHeatMoment V z T :=
  mul_nonneg (Real.exp_pos _).le
    (integral_nonneg fun X ↦ mul_nonneg (Real.exp_pos _).le (hnonneg X))

/-- A price difference bounded by its initial profile times `exp T` has
vanishing outgoing heat moments for every adjoint exponent greater than one. -/
theorem tendsto_weightedHeatMoment_zero {D : ℝ → ℝ} {V : ℝ → ℝ → ℝ}
    (hmeas : ∀ T ≥ 0, AEStronglyMeasurable (V T) volume)
    (hnonneg : ∀ T ≥ 0, ∀ X, 0 ≤ V T X)
    (hdom : ∀ T ≥ 0, ∀ X, V T X ≤ Real.exp T * D X)
    {z : ℝ} (hz : 1 < z) (hI₀ : Integrable (fun X ↦ Real.exp (z * X) * D X)) :
    Tendsto (weightedHeatMoment V z) atTop (𝓝 0) := by
  let mass₀ := ∫ X : ℝ, Real.exp (z * X) * D X
  have hneg : 1 - z ^ 2 < 0 := by nlinarith
  have hlim := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)).mul_const
    mass₀
  simp only [Function.comp_def, zero_mul] at hlim
  refine tendsto_const_nhds.squeeze' hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact weightedHeatMoment_nonneg (hnonneg T hT)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hIc (X : ℝ) : Real.exp (z * X) * V T X ≤
        Real.exp T * (Real.exp (z * X) * D X) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hdom T hT X) (Real.exp_pos _).le
    have hf : Integrable (fun X : ℝ ↦ Real.exp (z * X) * V T X) := by
      have hcont : Continuous (fun X : ℝ ↦ Real.exp (z * X)) := by fun_prop
      apply (hI₀.const_mul (Real.exp T)).mono' (hcont.aestronglyMeasurable.mul (hmeas T hT))
      apply Filter.Eventually.of_forall
      intro X
      simp only [Pi.mul_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hnonneg T hT X))]
      exact hIc X
    have hcmp := integral_mono hf (hI₀.const_mul (Real.exp T)) hIc
    rw [integral_const_mul] at hcmp
    unfold weightedHeatMoment
    calc
      _ ≤ Real.exp (-(z ^ 2) * T) * (Real.exp T * mass₀) :=
        mul_le_mul_of_nonneg_left hcmp (Real.exp_pos _).le
      _ = Real.exp ((1 - z ^ 2) * T) * mass₀ := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- A single family of finite-time heat balances gives both the exponential
gap mass and the Laplace identity. The balances are the weak heat equation
tested against the adjoint exponentials. -/
theorem gap_inputs_of_perpetualHeatBalance {p : Parameters} {b : ℝ → ℝ} {D : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (V : ℝ → ℝ → ℝ)
    (hD : ∀ z ≥ 0, Integrable (fun X ↦ Real.exp (z * X) * D X))
    (hmeas : ∀ T ≥ 0, AEStronglyMeasurable (V T) volume)
    (hnonneg : ∀ T ≥ 0, ∀ X, 0 ≤ V T X)
    (hdom : ∀ T ≥ 0, ∀ X, V T X ≤ Real.exp T * D X)
    (hbalance : ∀ z ≥ 0, ∀ T ≥ 0, weightedHeatMoment V z T + (1 - rho p ^ 2) *
        (∫ t in (0 : ℝ)..T, weightedHeatStrip p b z t) =
          ∫ X : ℝ, Real.exp (z * X) * initialHeatDensity p X) :
    IntegrableOn (rescaledGap p b) (Ioi 0) ∧ SatisfiesGapEquation p (boundaryGap p b) := by
  constructor
  · exact integrable_rescaledGap_of_heatMassBalance hb (weightedHeatMoment V 0) _
      (fun T hT ↦ weightedHeatMoment_nonneg (hnonneg T hT)) (hbalance 0 le_rfl)
  · exact satisfiesGapEquation_of_weightedHeatMassBalance hb (weightedHeatMoment V)
      (fun z hz ↦ tendsto_weightedHeatMoment_zero hmeas hnonneg hdom hz (hD z (by linarith)))
      (fun z hz ↦ hbalance z (by linarith))

end AmericanPut
