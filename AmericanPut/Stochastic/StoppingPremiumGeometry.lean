import AmericanPut.Stochastic.PremiumIdentification
import AmericanPut.Stochastic.StoppingBoundaryGeometry

/-! # Exercise boundary geometry from the premium identity -/

namespace AmericanPut.Stochastic

open Dividends Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem stoppingHeatGap_curvature_of_premium_representation
    (p : Dividends.Parameters) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ)
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ)
    (hM : Martingale (brownianExponential W (-perpetualExponent p * p.volatility)) F μ)
    (hrep : ∀ stock > 0, ∀ t > 0,
      Dividends.premiumPut p (brownianExerciseBoundary p μ F W) stock t =
        optimalStoppingPut p μ F W stock t.toNNReal)
    {t x : ℝ} (ht : 0 < t) (hx : stoppingHeatCutoff p μ F W t < x) :
    DifferentiableAt ℝ (fun y ↦ stoppingHeatGap p μ F W y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ stoppingHeatGap p μ F W y t)) x ∧
      heatSourceWeight p x ≤ deriv (deriv (fun y ↦ stoppingHeatGap p μ F W y t)) x := by
  let b := brownianExerciseBoundary p μ F W
  let u := normalizedBoundaryGap p b
  let a := (heatTimeScale p)⁻¹
  have ha : 0 < a := inv_pos.mpr (heatTimeScale_pos p)
  have hblow (s : ℝ) : Dividends.perpetualBoundary p ≤ b s :=
    perpetualBoundary_le_optimalStoppingBoundary p μ F W hWm hW hM s.toNNReal
  have hbpos (s : ℝ) : 0 < b s := (Dividends.perpetualBoundary_pos p).trans_le (hblow s)
  have hbhigh (s : ℝ) : b s ≤ p.strike :=
    (optimalStoppingBoundary_mem_contact p μ F W hWm hW s.toNNReal).1.2
  have hba : Antitone b :=
    fun _ _ h ↦ optimalStoppingBoundary_antitone p μ F W hW (Real.toNNReal_mono h)
  have huM : Measurable u := by
    have hbm := hba.measurable
    have hleft : Measurable (fun s ↦ heatSpot p (b (a * s))) := by
      unfold heatSpot
      fun_prop
    change Measurable ((Ioi (0 : ℝ)).piecewise
      (fun s ↦ heatSpot p (b (a * s))) (fun _ ↦ heatSpot p (expiryBoundaryLimit p)))
    exact Measurable.piecewise measurableSet_Ioi hleft measurable_const
  have hBu : ∀ T ≥ 0, ∃ C, ∀ s ∈ Icc 0 T, |u s| ≤ C := by
    intro T _
    refine ⟨max |heatSpot p (expiryBoundaryLimit p)| (heatSpot p p.strike), fun s hs ↦ ?_⟩
    rcases hs.1.eq_or_lt with he | hs₀
    · subst s
      simp only [u, normalizedBoundaryGap, lt_irrefl, ite_false]
      exact le_max_left _ _
    · have hzero : heatSpot p (Dividends.perpetualBoundary p) = 0 := by
        simp [heatSpot, (Dividends.perpetualBoundary_pos p).ne']
      have hlow : 0 ≤ heatSpot p (b (a * s)) := by
        rw [← hzero]
        exact heatSpot_le p (Dividends.perpetualBoundary_pos p) (hblow _)
      change |normalizedBoundaryGap p b s| ≤ _
      rw [normalizedBoundaryGap, ite_eq_left hs₀, abs_of_nonneg hlow]
      exact (heatSpot_le p (hbpos _) (hbhigh _)).trans (le_max_right _ _)
  obtain ⟨y, hy, hyx⟩ := exists_between hx
  have hsep : ∃ d > 0, ∀ᶠ s in 𝓝 t, u s + d ≤ x := by
    refine ⟨x - y, sub_pos.mpr hyx, ?_⟩
    filter_upwards [eventually_stoppingHeatCutoff_lt p μ F W hWm hW hM ht hy, Ioi_mem_nhds ht]
      with s hs hs'
    change heatSpot p (b (a * s)) < y at hs
    change normalizedBoundaryGap p b s + (x - y) ≤ x
    rw [normalizedBoundaryGap, ite_eq_left (mem_Ioi.mp hs')]
    linarith only [hs]
  have hlocal := normalizedPremiumPrice_localHeat_of_separated p (fun s _ ↦ hbpos s) huM hBu ht hsep
  obtain ⟨_, hmono⟩ := premium_contact_and_monotone_of_stopping p μ F W hWm hW (fun s _ ↦ hbpos s) hrep
  have hcurv := discountedHeatExcess_curvature_ge_of_localHeat p hmono ht hlocal
  have he : (fun x ↦ discountedHeatExcess p b t x) = fun x ↦ stoppingHeatGap p μ F W x t := by
    funext y
    rw [discountedHeatExcess_eq_financial, stoppingHeatGap,
      hrep _ (stockAtHeatCoordinate_pos p y) _ (mul_pos ha ht)]
  change DifferentiableAt ℝ (fun y ↦ discountedHeatExcess p b t y) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ discountedHeatExcess p b t y)) x ∧
    heatSourceWeight p x ≤ deriv (deriv (fun y ↦ discountedHeatExcess p b t y)) x at hcurv
  rw [← he]
  exact hcurv

/-- The early-exercise premium representation implies the classical
exercise-boundary conditions for the Brownian stopping model. -/
theorem brownianExerciseBoundary_isExerciseBoundary_of_premium_representation
    (p : Dividends.Parameters) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ)
    (hWm : Measurable W.uncurry) (hW : IsBrownianReal W μ)
    (hWa : StronglyAdapted F W) (hpaths : ∀ ω, Continuous (W · ω))
    (hM : Martingale (brownianExponential W (-perpetualExponent p * p.volatility)) F μ)
    (hrep : ∀ stock > 0, ∀ t > 0,
      Dividends.premiumPut p (brownianExerciseBoundary p μ F W) stock t =
        optimalStoppingPut p μ F W stock t.toNNReal) :
    Dividends.IsExerciseBoundary p (brownianExerciseBoundary p μ F W) := by
  have hc (t x : ℝ) (ht : 0 < t) (hx : stoppingHeatCutoff p μ F W t < x) :=
    stoppingHeatGap_curvature_of_premium_representation p μ F W hWm hW hM hrep ht hx
  exact brownianExerciseBoundary_isExerciseBoundary_of_heatForcing p μ F W hWm hW hWa hpaths hM
    (fun {x t} ht hx ↦ (hc t x ht hx).1) (fun {x t} ht hx ↦ (hc t x ht hx).2.1)
    (fun {x t} ht hx ↦ (hc t x ht hx).2.2)

end AmericanPut.Stochastic
