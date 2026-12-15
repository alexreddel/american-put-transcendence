import AmericanPut.Stochastic.BrownianExponential
import Mathlib.Probability.Kernel.CondDistrib

/-! # The deterministic-time Markov transition of the Black–Scholes stock -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ}

/-- A stock price after a Brownian increment of the given duration. -/
noncomputable def stockTransition (p : Dividends.Parameters) (u : ℝ≥0) (x z : ℝ) : ℝ :=
  x * Real.exp (Dividends.drift p * (u : ℝ) + p.volatility * z)

/-- The lognormal one-step transition operator, before discounting. -/
noncomputable def gaussianStockStep (p : Dividends.Parameters) (u : ℝ≥0)
    (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, g (stockTransition p u x z) ∂gaussianReal 0 u

theorem measurable_gaussianStockStep (p : Dividends.Parameters) (u : ℝ≥0)
    {g : ℝ → ℝ} (hg : Measurable g) : Measurable (gaussianStockStep p u g) := by
  have hh : Measurable (fun q : ℝ × ℝ ↦ g (stockTransition p u q.1 q.2)) := by
    unfold stockTransition
    fun_prop
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

private theorem stockProcess_transition (p : Dividends.Parameters) (stock : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    stockTransition p (t - s) (stockProcess p W stock s ω) (W t ω - W s ω) =
      stockProcess p W stock t ω := by
  rw [stockTransition, stockProcess, stockProcess, mul_assoc, ← Real.exp_add]
  rw [NNReal.coe_sub hst]
  congr 1
  ring

/-- Conditional expectations of bounded stock observables are given by the
Gaussian transition from the current stock in the natural Brownian filtration. -/
theorem condExp_stockProcess_natural [IsProbabilityMeasure μ] (p : Dividends.Parameters)
    (hW : IsPreBrownianReal W μ) (hm : ∀ t, StronglyMeasurable (W t))
    {s t : ℝ≥0} (hst : s ≤ t) (stock : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) {K : ℝ} (hbound : ∀ x, ‖g x‖ ≤ K) :
    μ[(fun ω ↦ g (stockProcess p W stock t ω)) | Filtration.natural W hm s] =ᵐ[μ]
      (fun ω ↦ gaussianStockStep p (t - s) g (stockProcess p W stock s ω)) := by
  let X (ω : Ω) (r : Iic s) := W r ω
  let Y (ω : Ω) := W t ω - W s ω
  let a (x : Iic s → ℝ) := stock * Real.exp
    (Dividends.drift p * (s : ℝ) + p.volatility * x ⟨s, mem_Iic.mpr le_rfl⟩)
  let Ψ (q : (Iic s → ℝ) × ℝ) := g (stockTransition p (t - s) (a q.1) q.2)
  have hX : Measurable X := Measurable.of_eval fun r : Iic s ↦ (hm r).measurable
  have hY : Measurable Y := (hm t).measurable.sub (hm s).measurable
  have ht : s + (t - s) = t := by rw [add_comm, tsub_add_cancel_of_le hst]
  have hYlaw : HasLaw Y (gaussianReal 0 (t - s)) μ := by
    simpa only [Y, ht] using (hW.shift s).hasLaw_eval (t - s)
  have hXY : IndepFun X Y μ := by
    have hh := (indep_increment_natural hW hm hst).symm
    rw [Filtration.natural_eq_comap] at hh
    exact hh
  have hkernel : condDistrib Y X μ =ᵐ[μ.map X] Kernel.const (Iic s → ℝ) (gaussianReal 0 (t - s)) :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX hY (by
      rw [Measure.compProd_const, hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
        hYlaw.map_eq])
  have ha : Measurable a := by unfold a; fun_prop
  have hΨ : Measurable Ψ := by
    unfold Ψ stockTransition
    fun_prop
  have hΨi : Integrable (fun ω ↦ Ψ (X ω, Y ω)) μ :=
    (integrable_const K).mono' (hΨ.comp (hX.prodMk hY)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ hbound _)
  rw [Filtration.natural_eq_comap]
  have hstart : (fun ω ↦ g (stockProcess p W stock t ω)) = fun ω ↦ Ψ (X ω, Y ω) :=
    funext fun ω ↦ congrArg g (stockProcess_transition p stock hst ω).symm
  rw [hstart]
  refine (condExp_prod_ae_eq_integral_condDistrib hX hY.aemeasurable hΨ.stronglyMeasurable hΨi).trans ?_
  filter_upwards [ae_of_ae_map hX.aemeasurable hkernel] with ω hω
  change (∫ z, Ψ (X ω, z) ∂condDistrib Y X μ (X ω)) =
    ∫ z, Ψ (X ω, z) ∂gaussianReal 0 (t - s)
  rw [hω, Kernel.const_apply]

end AmericanPut.Stochastic
