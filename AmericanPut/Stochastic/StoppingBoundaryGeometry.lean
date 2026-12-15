import AmericanPut.Dividends.ModelRegularity
import AmericanPut.Stochastic.ExerciseRate
import AmericanPut.Stochastic.MaturityContinuity
import AmericanPut.Stochastic.PerpetualComparison
import AmericanPut.Dividends.HeatPremium
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Exercise-boundary geometry of the Brownian stopping put
-/

namespace AmericanPut.Stochastic

open Dividends Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The excess of the stopping value over the affine put payoff in log stock. -/
noncomputable def stoppingLogGap (p : Dividends.Parameters) (μ : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ) (x t : ℝ) : ℝ :=
  optimalStoppingPut p μ F W (Real.exp x) t.toNNReal - (p.strike - Real.exp x)

/-- The exercise threshold in heat coordinates, including the strike at expiry. -/
noncomputable def stoppingHeatCutoff (p : Dividends.Parameters) (μ : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ) (t : ℝ) : ℝ :=
  heatSpot p (brownianExerciseBoundary p μ F W ((heatTimeScale p)⁻¹ * t))

/-- The intrinsic excess in discounted heat coordinates. -/
noncomputable def stoppingHeatGap (p : Dividends.Parameters) (μ : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ) (x t : ℝ) : ℝ :=
  heatPriceFactor p (stockAtHeatCoordinate p x) *
    (optimalStoppingPut p μ F W (stockAtHeatCoordinate p x) ((heatTimeScale p)⁻¹ * t).toNNReal -
      (p.strike - stockAtHeatCoordinate p x))

variable (p : Dividends.Parameters) (μ : Measure Ω) [IsProbabilityMeasure μ]
  (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ)

/-- Immediate exercise gives the nonnegative gap used in the continuation equation. -/
theorem stoppingLogGap_nonneg (hW : IsBrownianReal W μ) (x t : ℝ) :
    0 ≤ stoppingLogGap p μ F W x t :=
  sub_nonneg.mpr ((le_max_left _ _).trans
    (payoff_le_optimalStoppingPut p μ F W hW (Real.exp_pos x).le t.toNNReal))

/-- The continuation gap is nondecreasing in maturity. -/
theorem stoppingLogGap_monotone (x : ℝ) : Monotone (stoppingLogGap p μ F W x) := by
  intro s t hst
  exact sub_le_sub_right (optimalStoppingPut_mono p μ F W (Real.exp_pos x).le
    (Real.toNNReal_mono hst)) _

/-- The strict continuation gap characterizes the continuation region. -/
theorem stoppingLogGap_pos_iff (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ)
    {x t : ℝ} :
    0 < stoppingLogGap p μ F W x t ↔ brownianExerciseBoundary p μ F W t < Real.exp x := by
  constructor
  · intro h
    by_contra! hx
    have he := optimalStoppingPut_eq_exercisePayoff p μ F W hWm hW (Real.exp_pos x).le hx
    exact h.ne' (sub_eq_zero.mpr he)
  · intro hx
    by_cases hK : Real.exp x ≤ p.strike
    · refine lt_of_le_of_ne (stoppingLogGap_nonneg p μ F W hW x t) fun he ↦ hx.not_ge ?_
      unfold brownianExerciseBoundary optimalStoppingBoundary
      exact le_csSup ⟨p.strike, fun _ h ↦ h.1.2⟩
        ⟨⟨(Real.exp_pos x).le, hK⟩, sub_eq_zero.mp he.symm⟩
    · have h := stoppingLogGap_nonneg p μ F W hW x t
      have hV := payoff_le_optimalStoppingPut p μ F W hW (Real.exp_pos x).le t.toNNReal
      simp only [stoppingLogGap]
      linarith only [le_max_right (p.strike - Real.exp x) (0 : ℝ), hV, lt_of_not_ge hK]

private theorem expiryBoundaryLimit_le_strike : expiryBoundaryLimit p ≤ p.strike := by
  unfold expiryBoundaryLimit
  split
  · rfl
  · rename_i h
    have hqr := lt_of_not_ge h
    exact (div_le_iff₀ (p.rate_pos.trans hqr)).mpr
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hqr.le p.strike_pos.le)

private theorem exerciseCarry_pos_of_lt_expiryBoundaryLimit {stock : ℝ} (hs : stock < expiryBoundaryLimit p) :
    0 < p.rate * p.strike - p.dividend * stock := by
  by_cases hq₀ : p.dividend = 0
  · rw [hq₀, zero_mul, sub_zero]
    exact mul_pos p.rate_pos p.strike_pos
  have hq : 0 < p.dividend := lt_of_le_of_ne p.dividend_nonneg (Ne.symm hq₀)
  have hcap : p.dividend * expiryBoundaryLimit p ≤ p.rate * p.strike := by
    unfold expiryBoundaryLimit
    split
    · rename_i h
      exact mul_le_mul_of_nonneg_right h p.strike_pos.le
    · exact le_of_eq (by field_simp [hq.ne'])
  exact sub_pos.mpr ((mul_lt_mul_of_pos_left hs hq).trans_le hcap)

set_option maxHeartbeats 1100000 in
/-- The stopping lemmas and the continuation-slice inequality imply all the
classical geometry, including the right limit at expiry for large dividends. -/
theorem brownianExerciseBoundary_isExerciseBoundary_of_logForcing
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ) (hWa : StronglyAdapted F W)
    (hpaths : ∀ ω, Continuous (W · ω))
    (hM : Martingale (brownianExponential W (-perpetualExponent p * p.volatility)) F μ)
    (hDiff : ∀ {x t}, 0 < t → brownianExerciseBoundary p μ F W t < Real.exp x →
      DifferentiableAt ℝ (fun y ↦ stoppingLogGap p μ F W y t) x)
    (hDiff₂ : ∀ {x t}, 0 < t → brownianExerciseBoundary p μ F W t < Real.exp x →
      DifferentiableAt ℝ (deriv (fun y ↦ stoppingLogGap p μ F W y t)) x)
    (hforce : ∀ {x t}, 0 < t → brownianExerciseBoundary p μ F W t < Real.exp x →
      (p.rate * p.strike - p.dividend * Real.exp x) / Dividends.diffusionTimeScale p ≤
        deriv (deriv (fun y ↦ stoppingLogGap p μ F W y t)) x +
          (Dividends.drift p / Dividends.diffusionTimeScale p) * deriv (fun y ↦ stoppingLogGap p μ F W y t) x) :
    Dividends.IsExerciseBoundary p (brownianExerciseBoundary p μ F W) := by
  let b := brownianExerciseBoundary p μ F W
  let B (t : ℝ) := Real.log (b t)
  let g := stoppingLogGap p μ F W
  let carry (x : ℝ) := (p.rate * p.strike - p.dividend * Real.exp x) / Dividends.diffusionTimeScale p
  let α := Dividends.drift p / Dividends.diffusionTimeScale p
  have hLower t : Dividends.perpetualBoundary p ≤ b t :=
    perpetualBoundary_le_optimalStoppingBoundary p μ F W hWm hW hM t.toNNReal
  have hPos t : 0 < b t := (Dividends.perpetualBoundary_pos p).trans_le (hLower t)
  have hCap t (ht : 0 < t) : b t ≤ expiryBoundaryLimit p :=
    optimalStoppingBoundary_le_expiryBoundaryLimit p μ F W hW (Real.toNNReal_pos.mpr ht)
  have hAtExpiry : b 0 = p.strike := by
    simpa only [b, brownianExerciseBoundary, Real.toNNReal_zero] using
      optimalStoppingBoundary_at_expiry p μ F W hW
  have hAnti : Antitone b := fun _ _ h ↦
    optimalStoppingBoundary_antitone p μ F W hW (Real.toNNReal_mono h)
  have hAntiLog : Antitone B := fun s t h ↦ Real.log_le_log (hPos t) (hAnti h)
  have hAbove {t x : ℝ} (h : B t < x) : b t < Real.exp x :=
    (Real.log_lt_iff_lt_exp (hPos t)).mp h
  have hData : ClassicalExerciseSlices B g carry α := by
    refine ⟨hAntiLog, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold carry
      fun_prop
    · intro x
      exact ((continuous_optimalStoppingPut p μ F W hWm hW (Real.exp_pos x).le).comp
        continuous_real_toNNReal).sub continuous_const
    · intro t _
      have hp := continuousOn_optimalStoppingPut p μ F W hWm hW t.toNNReal
      exact (hp.comp_continuous Real.continuous_exp (fun x ↦ (Real.exp_pos x).le)).sub
        (continuous_const.sub Real.continuous_exp)
    · intro x t _ hx
      exact sub_eq_zero.mpr (optimalStoppingPut_eq_exercisePayoff p μ F W hWm hW
        (Real.exp_pos x).le ((Real.le_log_iff_exp_le (hPos t)).mp hx))
    · exact fun _ hx ↦ (stoppingLogGap_pos_iff p μ F W hWm hW).mpr (hAbove hx)
    · exact fun ht hx ↦ hDiff ht (hAbove hx)
    · exact fun ht hx ↦ hDiff₂ ht (hAbove hx)
    · exact fun ht hx ↦ hforce ht (hAbove hx)
  have hCarry {x : ℝ} (hx : x < Real.log (expiryBoundaryLimit p)) : 0 < carry x :=
    div_pos (exerciseCarry_pos_of_lt_expiryBoundaryLimit p
      ((Real.lt_log_iff_exp_lt (expiryBoundaryLimit_pos p)).mp hx)) (Dividends.diffusionTimeScale_pos p)
  have hBcap t (ht : 0 < t) : B t ≤ Real.log (expiryBoundaryLimit p) :=
    Real.log_le_log (hPos t) (hCap t ht)
  have hcontinuous t (ht : 0 < t) : ContinuousAt b t := by
    have hlog := hData.continuousAt_boundary ht (fun x hx ↦ hCarry (hx.trans_le (hBcap t ht)))
    apply (Real.continuous_exp.continuousAt.comp hlog).congr
    exact Eventually.of_forall fun v ↦ Real.exp_log (hPos v)
  have hlogLimit : Tendsto B (𝓝[>] 0) (𝓝 (Real.log (expiryBoundaryLimit p))) :=
    hData.tendsto_expiry_boundary
      (by rw [show B 0 = Real.log p.strike from congrArg Real.log hAtExpiry]
          exact Real.log_le_log (expiryBoundaryLimit_pos p) (expiryBoundaryLimit_le_strike p))
      hBcap (fun _ hx ↦ hCarry hx)
  have hlimit : Tendsto b (𝓝[>] 0) (𝓝 (expiryBoundaryLimit p)) := by
    have hExp := (Real.continuous_exp.continuousAt.tendsto).comp hlogLimit
    rw [Real.exp_log (expiryBoundaryLimit_pos p)] at hExp
    exact (hExp.congr' (Eventually.of_forall fun v ↦ Real.exp_log (hPos v)))
  exact ⟨hAnti.antitoneOn _, hcontinuous, hAtExpiry, hlimit,
    (fun t ht ↦ ⟨hPos t, optimalStoppingBoundary_lt_strike p μ F W hW (Real.toNNReal_pos.mpr ht)⟩),
    (tendsto_optimalStoppingBoundary_atTop p μ F W hWm hW hWa hpaths hM).comp
      Real.tendsto_toNNReal_atTop⟩

set_option maxHeartbeats 750000 in
/-- The continuation PDE for the stopping gap gives all the exercise-boundary
geometry used by the dividend transcendence results. -/
theorem brownianExerciseBoundary_isExerciseBoundary_of_logPDE
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ) (hWa : StronglyAdapted F W)
    (hpaths : ∀ ω, Continuous (W · ω))
    (hM : Martingale (brownianExponential W (-perpetualExponent p * p.volatility)) F μ)
    (hDiff : ∀ {x t}, 0 < t → brownianExerciseBoundary p μ F W t < Real.exp x →
      DifferentiableAt ℝ (fun y ↦ stoppingLogGap p μ F W y t) x)
    (hDiff₂ : ∀ {x t}, 0 < t → brownianExerciseBoundary p μ F W t < Real.exp x →
      DifferentiableAt ℝ (deriv (fun y ↦ stoppingLogGap p μ F W y t)) x)
    (hPDE : ∀ {x t}, 0 < t → brownianExerciseBoundary p μ F W t < Real.exp x →
      deriv (stoppingLogGap p μ F W x) t =
        Dividends.diffusionTimeScale p * deriv (deriv (fun y ↦ stoppingLogGap p μ F W y t)) x +
          Dividends.drift p * deriv (fun y ↦ stoppingLogGap p μ F W y t) x -
          p.rate * stoppingLogGap p μ F W x t - (p.rate * p.strike - p.dividend * Real.exp x)) :
    Dividends.IsExerciseBoundary p (brownianExerciseBoundary p μ F W) := by
  refine brownianExerciseBoundary_isExerciseBoundary_of_logForcing p μ F W hWm hW hWa hpaths hM
    hDiff hDiff₂ ?_
  intro x t ht hx
  have hTime : 0 ≤ deriv (stoppingLogGap p μ F W x) t :=
    (stoppingLogGap_monotone p μ F W x).deriv_nonneg
  have hValue := stoppingLogGap_nonneg p μ F W hW x t
  have hScale := Dividends.diffusionTimeScale_pos p
  have he := hPDE ht hx
  apply (div_le_iff₀ hScale).mpr
  calc
    _ ≤ Dividends.diffusionTimeScale p * deriv (deriv (fun y ↦ stoppingLogGap p μ F W y t)) x +
        Dividends.drift p * deriv (fun y ↦ stoppingLogGap p μ F W y t) x :=
      by linarith only [he, hTime, mul_nonneg p.rate_pos.le hValue]
    _ = _ := by field_simp [hScale.ne']

private theorem heatSpot_strictMonoOn (p : Dividends.Parameters) : StrictMonoOn (heatSpot p) (Ioi 0) := by
  intro s hs t ht hst
  unfold heatSpot
  exact div_lt_div_of_pos_right
    ((Real.log_lt_log_iff (div_pos hs (Dividends.perpetualBoundary_pos p))
      (div_pos ht (Dividends.perpetualBoundary_pos p))).mpr
      (div_lt_div_of_pos_right hst (Dividends.perpetualBoundary_pos p))) (heatLengthScale_pos p)

private theorem heatPriceFactor_pos (p : Dividends.Parameters) (S : ℝ) :
    0 < heatPriceFactor p S :=
  div_pos (Real.exp_pos _) (div_pos (perpetualExerciseSource_pos p) (heatTimeScale_pos p))

/-- Immediate exercise makes the discounted heat gap nonnegative. -/
theorem stoppingHeatGap_nonneg (hW : IsBrownianReal W μ) (x t : ℝ) :
    0 ≤ stoppingHeatGap p μ F W x t := by
  unfold stoppingHeatGap
  exact mul_nonneg (heatPriceFactor_pos p _).le (sub_nonneg.mpr
    ((le_max_left _ _).trans (payoff_le_optimalStoppingPut p μ F W hW
      (stockAtHeatCoordinate_pos p x).le _)))

/-- The discounted heat gap inherits monotonicity in time to maturity. -/
theorem stoppingHeatGap_monotone (x : ℝ) : Monotone (stoppingHeatGap p μ F W x) := by
  intro s t hst
  have hScale := (inv_pos.mpr (heatTimeScale_pos p)).le
  unfold stoppingHeatGap
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (optimalStoppingPut_mono p μ F W (stockAtHeatCoordinate_pos p x).le
      (Real.toNNReal_mono (mul_le_mul_of_nonneg_left hst hScale))) _) (heatPriceFactor_pos p _).le

/-- Continuation persists at a fixed heat coordinate on a time neighborhood.
Left continuity and antitonicity of the stopping threshold suffice. -/
theorem eventually_stoppingHeatCutoff_lt (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ)
    (hM : Martingale (brownianExponential W (-perpetualExponent p * p.volatility)) F μ)
    {x t : ℝ} (ht : 0 < t) (hx : stoppingHeatCutoff p μ F W t < x) :
    ∀ᶠ v in 𝓝 t, stoppingHeatCutoff p μ F W v < x := by
  let u := fun v : ℝ ↦ ((heatTimeScale p)⁻¹ * v).toNNReal
  let b := optimalStoppingBoundary p μ F W
  let S := stockAtHeatCoordinate p x
  have hu : Continuous u :=
    continuous_real_toNNReal.comp (continuous_const.mul continuous_id)
  have hmono : Monotone u := fun _ _ h ↦ Real.toNNReal_mono
    (mul_le_mul_of_nonneg_left h (inv_pos.mpr (heatTimeScale_pos p)).le)
  have hut : 0 < u t := Real.toNNReal_pos.mpr (mul_pos (inv_pos.mpr (heatTimeScale_pos p)) ht)
  have hLeft : ContinuousWithinAt (fun v ↦ b (u v)) (Iic t) t :=
    (continuousWithinAt_optimalStoppingBoundary_left p μ F W hWm hW hut).comp
      hu.continuousWithinAt (fun _ hv ↦ hmono hv)
  have hpos v : 0 < b (u v) := (Dividends.perpetualBoundary_pos p).trans_le
    (perpetualBoundary_le_optimalStoppingBoundary p μ F W hWm hW hM (u v))
  have hS : 0 < S := stockAtHeatCoordinate_pos p x
  have hSlog : heatSpot p S = x := heatSpot_stockAtHeatCoordinate p x
  have hCut : heatSpot p (b (u t)) < heatSpot p S := by
    rw [hSlog]
    exact hx
  have hB : b (u t) < S := ((heatSpot_strictMonoOn p).lt_iff_lt (hpos t) hS).mp hCut
  have hLeft' : ∀ᶠ v in 𝓝[Iic t] t, b (u v) < S := hLeft (Iio_mem_nhds hB)
  rw [eventually_nhdsWithin_iff] at hLeft'
  filter_upwards [hLeft'] with v hv
  have hV : b (u v) < S := by
    by_cases hv' : v ≤ t
    · exact hv hv'
    · exact (optimalStoppingBoundary_antitone p μ F W hW (hmono (le_of_not_ge hv'))).trans_lt hB
  change heatSpot p (b (u v)) < x
  rw [← hSlog]
  exact heatSpot_strictMonoOn p (hpos v) hS hV

/-- When continuation heat slices are strictly convex with the exercise
forcing, the Brownian threshold has the classical boundary geometry. -/
theorem brownianExerciseBoundary_isExerciseBoundary_of_heatForcing
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ) (hWa : StronglyAdapted F W)
    (hpaths : ∀ ω, Continuous (W · ω))
    (hM : Martingale (brownianExponential W (-perpetualExponent p * p.volatility)) F μ)
    (hDiff : ∀ {x t}, 0 < t → stoppingHeatCutoff p μ F W t < x →
      DifferentiableAt ℝ (fun y ↦ stoppingHeatGap p μ F W y t) x)
    (hDiff₂ : ∀ {x t}, 0 < t → stoppingHeatCutoff p μ F W t < x →
      DifferentiableAt ℝ (deriv (fun y ↦ stoppingHeatGap p μ F W y t)) x)
    (hforce : ∀ {x t}, 0 < t → stoppingHeatCutoff p μ F W t < x →
      heatSourceWeight p x ≤ deriv (deriv (fun y ↦ stoppingHeatGap p μ F W y t)) x) :
    Dividends.IsExerciseBoundary p (brownianExerciseBoundary p μ F W) := by
  let b := brownianExerciseBoundary p μ F W
  let B := stoppingHeatCutoff p μ F W
  let g := stoppingHeatGap p μ F W
  let scale := heatTimeScale p
  let S := stockAtHeatCoordinate p
  let cap := heatSpot p (expiryBoundaryLimit p)
  have hScalePos : 0 < scale := heatTimeScale_pos p
  have hScale t (ht : 0 < t) : 0 < scale⁻¹ * t := mul_pos (inv_pos.mpr hScalePos) ht
  have hS : Continuous S := by
    unfold S stockAtHeatCoordinate
    fun_prop
  have hSpos x : 0 < S x := stockAtHeatCoordinate_pos p x
  have hLower t : Dividends.perpetualBoundary p ≤ b t :=
    perpetualBoundary_le_optimalStoppingBoundary p μ F W hWm hW hM t.toNNReal
  have hPos t : 0 < b t := (Dividends.perpetualBoundary_pos p).trans_le (hLower t)
  have hAtExpiry : b 0 = p.strike := by
    simpa only [b, brownianExerciseBoundary, Real.toNNReal_zero] using
      optimalStoppingBoundary_at_expiry p μ F W hW
  have hAnti : Antitone b := fun _ _ h ↦
    optimalStoppingBoundary_antitone p μ F W hW (Real.toNNReal_mono h)
  have hAntiHeat : Antitone B := fun s t h ↦ (heatSpot_strictMonoOn p).monotoneOn
    (hPos _) (hPos _) (hAnti (mul_le_mul_of_nonneg_left h (inv_pos.mpr hScalePos).le))
  have hContactAux {x t : ℝ} (h : x ≤ B t) : S x ≤ b (scale⁻¹ * t) := by
    have hs : heatSpot p (S x) = x := heatSpot_stockAtHeatCoordinate p x
    exact (heatSpot_strictMonoOn p).le_iff_le (hSpos x) (hPos _)
      |>.mp (hs.symm ▸ h)
  have hContinueAux {x t : ℝ} (h : B t < x) : b (scale⁻¹ * t) < S x := by
    have hs : heatSpot p (S x) = x := heatSpot_stockAtHeatCoordinate p x
    exact (heatSpot_strictMonoOn p).lt_iff_lt (hPos _) (hSpos x)
      |>.mp (hs.symm ▸ h)
  have hCarry {x : ℝ} (hx : x < cap) : 0 < heatSourceWeight p x := by
    have hs : heatSpot p (S x) = x := heatSpot_stockAtHeatCoordinate p x
    have hstock : S x < expiryBoundaryLimit p :=
      (heatSpot_strictMonoOn p).lt_iff_lt (hSpos x) (expiryBoundaryLimit_pos p)
        |>.mp (hs.symm ▸ hx)
    unfold heatSourceWeight
    exact div_pos (mul_pos (Real.exp_pos _) (exerciseCarry_pos_of_lt_expiryBoundaryLimit p hstock))
      (perpetualExerciseSource_pos p)
  have hCap t (ht : 0 < t) : B t ≤ cap :=
    (heatSpot_strictMonoOn p).monotoneOn (hPos _) (expiryBoundaryLimit_pos p)
      (optimalStoppingBoundary_le_expiryBoundaryLimit p μ F W hW (Real.toNNReal_pos.mpr (hScale t ht)))
  have hData : ClassicalExerciseSlices B g (heatSourceWeight p) 0 := by
    refine ⟨hAntiHeat, ?_, ?_, ?_, ?_, ?_, hDiff, hDiff₂, ?_⟩
    · rw [show heatSourceWeight p = fun x ↦
        cashSourceAmplitude p * Real.exp (-heatDrift p * x) -
          stockSourceAmplitude p * Real.exp (-(heatDrift p - heatLengthScale p) * x) from
          funext (heatSourceWeight_eq_exponentials p)]
      fun_prop
    · intro x
      have htime : Continuous (fun t : ℝ ↦ (scale⁻¹ * t).toNNReal) :=
        continuous_real_toNNReal.comp (continuous_const.mul continuous_id)
      exact (((continuous_optimalStoppingPut p μ F W hWm hW (hSpos x).le).comp htime).sub
        continuous_const).const_mul _
    · intro t _
      have hvalue := continuousOn_optimalStoppingPut p μ F W hWm hW (scale⁻¹ * t).toNNReal
      have hv := hvalue.comp_continuous hS (fun x ↦ (hSpos x).le)
      have hf : Continuous (fun x ↦ heatPriceFactor p (S x)) := by
        simp only [heatPriceFactor, S, heatSpot_stockAtHeatCoordinate]
        fun_prop
      exact hf.mul (hv.sub (continuous_const.sub hS))
    · intro x t _ hx
      have he := optimalStoppingPut_eq_exercisePayoff p μ F W hWm hW (hSpos x).le (hContactAux hx)
      change heatPriceFactor p (S x) *
        (optimalStoppingPut p μ F W (S x) (scale⁻¹ * t).toNNReal - (p.strike - S x)) = 0
      rw [he, sub_self, mul_zero]
    · intro x t _ hx
      have he := hContinueAux hx
      have hs : Real.exp (Real.log (S x)) = S x := Real.exp_log (hSpos x)
      have hgap := (stoppingLogGap_pos_iff p μ F W hWm hW (x := Real.log (S x))).mpr (by
        simpa only [hs] using he)
      change 0 < heatPriceFactor p (S x) *
        (optimalStoppingPut p μ F W (S x) (scale⁻¹ * t).toNNReal - (p.strike - S x))
      exact mul_pos (heatPriceFactor_pos p _) (by simpa only [stoppingLogGap, hs] using hgap)
    · intro x t ht hx
      simpa only [zero_mul, add_zero] using hforce ht hx
  have hRecover t : S (B (scale * t)) = b t := by
    change S (heatSpot p (b (scale⁻¹ * (scale * t)))) = b t
    rw [← mul_assoc, inv_mul_cancel₀ hScalePos.ne', one_mul]
    exact stockAtHeatCoordinate_heatSpot p (hPos t)
  have hcontinuous t (ht : 0 < t) : ContinuousAt b t := by
    have htt := mul_pos hScalePos ht
    have hu := hData.continuousAt_boundary htt (fun _ hx ↦ hCarry (hx.trans_le (hCap _ htt)))
    have htime : Continuous (fun v : ℝ ↦ scale * v) := continuous_const.mul continuous_id
    have hob : ContinuousAt (fun v ↦ B (scale * v)) t := hu.comp htime.continuousAt
    exact ((hS.continuousAt.comp hob).congr (Eventually.of_forall hRecover))
  have hExpiryCap : cap ≤ B 0 := by
    change cap ≤ heatSpot p (b (scale⁻¹ * 0))
    rw [mul_zero, hAtExpiry]
    exact (heatSpot_strictMonoOn p).monotoneOn (expiryBoundaryLimit_pos p) p.strike_pos
      (expiryBoundaryLimit_le_strike p)
  have hlim := hData.tendsto_expiry_boundary hExpiryCap hCap (fun _ hx ↦ hCarry hx)
  have htime : Tendsto (fun v : ℝ ↦ scale * v) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hC : Continuous (fun v : ℝ ↦ scale * v) := continuous_const.mul continuous_id
      simpa only [mul_zero] using (hC.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with v hv
      exact mul_pos hScalePos hv
  have hlimit : Tendsto b (𝓝[>] 0) (𝓝 (expiryBoundaryLimit p)) := by
    have h := hS.continuousAt.tendsto.comp (hlim.comp htime)
    rw [show S cap = expiryBoundaryLimit p from stockAtHeatCoordinate_heatSpot p (expiryBoundaryLimit_pos p)] at h
    exact h.congr' (Eventually.of_forall hRecover)
  exact ⟨hAnti.antitoneOn _, hcontinuous, hAtExpiry, hlimit,
    (fun t ht ↦ ⟨hPos t, optimalStoppingBoundary_lt_strike p μ F W hW (Real.toNNReal_pos.mpr ht)⟩),
    (tendsto_optimalStoppingBoundary_atTop p μ F W hWm hW hWa hpaths hM).comp
      Real.tendsto_toNNReal_atTop⟩

end AmericanPut.Stochastic
