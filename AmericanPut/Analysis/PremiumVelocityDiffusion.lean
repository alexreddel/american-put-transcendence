import AmericanPut.Analysis.PremiumVelocity
import AmericanPut.Analysis.LogStockGapTransfer
import AmericanPut.Analysis.StefanGaussian

/-!
# Gaussian time derivative in diffusion coordinates

This coordinates conversion identifies the time derivative of the exact
premium price with the kernel representation used in the Stefan estimates.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Topology

noncomputable def diffusionDiscountRate (p : Parameters) : ℝ :=
  p.rate / diffusionTimeScale p

theorem normalizedToDiffusionTime_eq_sq (p : Parameters) :
    normalizedToDiffusionTime p = (1 + rho p) ^ 2 := by
  have hvol : p.volatility ≠ 0 := p.volatility_pos.ne'
  have hr : 0 < p.volatility ^ 2 + 2 * p.rate := by
    have := p.rate_pos
    positivity
  unfold normalizedToDiffusionTime diffusionTimeScale timeScale rho
  field_simp [hvol, hr.ne']; ring

theorem diffusionDiscountRate_eq_rho (p : Parameters) :
    diffusionDiscountRate p = (1 - rho p) / (1 + rho p) := by
  have hvol : p.volatility ≠ 0 := p.volatility_pos.ne'
  have hr : 0 < p.volatility ^ 2 + 2 * p.rate := by
    have := p.rate_pos
    positivity
  have hρ := (one_add_rho_pos p).ne'
  have hr' : p.rate * 2 + p.volatility ^ 2 ≠ 0 := by linarith
  unfold diffusionDiscountRate diffusionTimeScale
  rw [eq_div_iff hρ]
  unfold rho
  field_simp [hvol, hr.ne', hr']
  ring
  field_simp [hr']
  ring

/-- The diffusion-time transition kernel is the scaled and tilted
normalized heat kernel. -/
theorem stefanGaussian_eq_normalized {p : Parameters} {t : ℝ} (ht : 0 < t) (x : ℝ) :
    stefanGaussian (diffusionDiscountRate p) (normalizedToDiffusionTime p * t) x =
      (1 + rho p)⁻¹ * Real.exp (-t + rho p * (x / (1 + rho p))) *
        heatGaussian t (-(x / (1 + rho p))) := by
  let g := 1 + rho p
  let k := diffusionDiscountRate p
  have hg : 0 < g := one_add_rho_pos p
  have hk : k = (1 - rho p) / g := diffusionDiscountRate_eq_rho p
  have he₁ : Real.sqrt (4 * Real.pi * (g ^ 2 * t)) = g * Real.sqrt (4 * Real.pi * t) := by
    rw [show 4 * Real.pi * (g ^ 2 * t) = g ^ 2 * (4 * Real.pi * t) by ring,
      Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg.le]
  have he₂ :
      -k * (g ^ 2 * t) + -((x + (k - 1) * (g ^ 2 * t)) ^ 2) / (4 * (g ^ 2 * t)) =
        -t + rho p * (x / g) + -((-(x / g)) ^ 2) / (4 * t) := by
    rw [hk]
    have h := hg.ne'
    dsimp [g] at h ⊢
    field_simp [h, ht.ne']
    ring
  rw [stefanGaussian, normalizedToDiffusionTime_eq_sq]
  change Real.exp (-k * (g ^ 2 * t)) * heatGaussian (g ^ 2 * t) (x + (k - 1) * (g ^ 2 * t)) = _
  simp only [heatGaussian, he₁, mul_inv]
  change Real.exp (-k * (g ^ 2 * t)) * ((g⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹) *
      Real.exp (-((x + (k - 1) * (g ^ 2 * t)) ^ 2) / (4 * (g ^ 2 * t)))) =
    g⁻¹ * Real.exp (-t + rho p * (x / g)) *
      ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-((-(x / g)) ^ 2) / (4 * t)))
  calc
    _ = (g⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹) *
        Real.exp (-k * (g ^ 2 * t) + -((x + (k - 1) * (g ^ 2 * t)) ^ 2) /
          (4 * (g ^ 2 * t))) := by rw [Real.exp_add]; ring
    _ = _ := by rw [he₂, Real.exp_add]; ring

theorem extendedLogBoundary_eq_logStockBoundary {p : Parameters} {b : ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) :
    extendedLogBoundary p b t =
      -(logStockBoundary p b (normalizedToDiffusionTime p * t) / (1 + rho p)) := by
  rw [extendedLogBoundary_eq p b ht, logStockBoundary_normalizedToDiffusionTime]
  field_simp [(one_add_rho_pos p).ne']

theorem hasDerivAt_extendedLogBoundary_of_logStockBoundary {p : Parameters} {b : ℝ → ℝ}
    {t : ℝ} (ht : 0 < t)
    (ha : DifferentiableAt ℝ (logStockBoundary p b) (normalizedToDiffusionTime p * t)) :
    HasDerivAt (extendedLogBoundary p b)
      (-(normalizedToDiffusionTime p * deriv (logStockBoundary p b) (normalizedToDiffusionTime p * t)) /
        (1 + rho p)) t := by
  have htime : HasDerivAt (fun r : ℝ ↦ normalizedToDiffusionTime p * r)
      (normalizedToDiffusionTime p) t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (normalizedToDiffusionTime p)
  have h := ((ha.hasDerivAt.comp t htime).div_const (1 + rho p)).neg
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    exact extendedLogBoundary_eq_logStockBoundary (show 0 < s from hs).le
  · simp only [neg_div]
    ring

end AmericanPut
