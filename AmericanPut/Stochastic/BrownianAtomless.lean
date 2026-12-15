import AmericanPut.Stochastic.Bridge
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The Brownian stock does not charge a single level at positive time -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Positive volatility and positive time give an atomless stock price at positive spot. -/
theorem stockProcess_ae_ne (p : Dividends.Parameters) (hW : IsPreBrownianReal W μ)
    {stock : ℝ} (hs : 0 < stock) {t : ℝ≥0} (ht : 0 < t) (level : ℝ) :
    ∀ᵐ ω ∂μ, stockProcess p W stock t ω ≠ level := by
  rcases le_or_gt level 0 with hl | hl
  · exact Eventually.of_forall fun ω ↦ (hl.trans_lt (mul_pos hs (Real.exp_pos _))).ne'
  · let z := (Real.log (level / stock) - Dividends.drift p * (t : ℝ)) / p.volatility
    have hWne : ∀ᵐ ω ∂μ, W t ω ≠ z := by
      have hLaw := hW.hasLaw_eval t
      rw [ae_iff]
      simp only [not_ne_iff]
      change μ ((W t) ⁻¹' {z}) = 0
      rw [← Measure.map_apply_of_aemeasurable hLaw.aemeasurable (measurableSet_singleton _), hLaw.map_eq]
      exact gaussianReal_absolutelyContinuous 0 ht.ne' (by simp)
    filter_upwards [hWne] with ω hω hcontact
    apply hω
    have he : Real.exp (Dividends.drift p * (t : ℝ) + p.volatility * W t ω) =
        Real.exp (Real.log (level / stock)) := by
      rw [Real.exp_log (div_pos hl hs)]
      exact (eq_div_iff hs.ne').mpr (by simpa only [stockProcess, mul_comm] using hcontact)
    have hh := Real.exp_injective he
    change W t ω = (Real.log (level / stock) - Dividends.drift p * (t : ℝ)) / p.volatility
    apply (eq_div_iff p.volatility_pos.ne').mpr
    linarith [show W t ω * p.volatility = p.volatility * W t ω from mul_comm _ _]

end AmericanPut.Stochastic
