import AmericanPut.Analysis.HeatGaussianTail
import AmericanPut.Analysis.MildHeatBalance
import AmericanPut.Analysis.PerpetualPayoff

/-!
# Gaussian evolution of the perpetual put profile

The perpetual transformed value is exponential on the continuation side and
equals the transformed payoff on the stopping side. The derivative formulas
for tilted Gaussian tails show how the value reappears from its heat initial
value and its fixed exercise-side source.
-/

namespace AmericanPut

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

private noncomputable def perpetualHeatCoeff (p : Parameters) : ℝ :=
  (1 + rho p) / 2 * Real.exp (-(1 - rho p) * mu p)

/-- The time-zero heat profile of the perpetual put, including its payoff on
the stopping side. -/
noncomputable def perpetualHeatProfile (p : Parameters) (X : ℝ) : ℝ :=
  perpetualHeatEnvelope p X + (Ioi (mu p)).indicator (heatPayoff p 0) X

/-- The normalized perpetual price in the transformed heat variables. -/
noncomputable def heatPerpetualPut (p : Parameters) (t X : ℝ) : ℝ :=
  Real.exp t * perpetualHeatProfile p X

theorem perpetualHeatProfile_sub_payoff (p : Parameters) (X : ℝ) :
    perpetualHeatProfile p X - heatPayoff p 0 X = initialHeatDensity p X := by
  by_cases hX : X ≤ mu p
  · have hs : X ∉ Ioi (mu p) := not_lt_of_ge hX
    rw [perpetualHeatProfile, initialHeatDensity, indicator_of_notMem hs, add_zero]
    by_cases hX₀ : 0 < X
    · have hmem : X ∈ Ioc 0 (mu p) := ⟨hX₀, hX⟩
      rw [indicator_of_mem hmem, indicator_of_mem hmem, heatPayoff_eq_of_nonneg hX₀.le,
        zero_add, zero_sub]
      ring
    · have hmem : X ∉ Ioc 0 (mu p) := fun h ↦ hX₀ h.1
      rw [indicator_of_notMem hmem, indicator_of_notMem hmem, heatPayoff_zero_of_nonpos (le_of_not_gt hX₀),
        add_zero]
  · have hlt : mu p < X := lt_of_not_ge hX
    have hs : X ∈ Ioi (mu p) := hlt
    have hmem : X ∉ Ioc 0 (mu p) := fun h ↦ hX h.2
    simp [perpetualHeatProfile, initialHeatDensity, hs, hmem]

theorem heatPerpetualPut_sub_payoff (p : Parameters) (t X : ℝ) :
    heatPerpetualPut p t X - heatPayoff p t X = Real.exp t * initialHeatDensity p X := by
  have he : heatPayoff p t X = Real.exp t * heatPayoff p 0 X := by
    simp only [heatPayoff, zero_add, Real.exp_add, mul_assoc]
  rw [heatPerpetualPut, he, ← mul_sub, perpetualHeatProfile_sub_payoff]

private theorem perpetualHeatCoeff_fit (p : Parameters) :
    perpetualHeatCoeff p * Real.exp (mu p) = (1 + rho p) / 2 * Real.exp (rho p * mu p) := by
  rw [perpetualHeatCoeff, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem perpetualHeatCoeff_payoff_fit (p : Parameters) :
    Real.exp (-mu p) = (1 - rho p) / 2 * Real.exp (rho p * mu p) := by
  rw [← exp_log_scale, ← Real.exp_add]
  congr 1
  ring

/-- The initial excess over payoff vanishes on the perpetual exercise side. -/
theorem initialHeatDensity_eq_zero_on_perpetual_side (p : Parameters) {X : ℝ}
    (hX : mu p ≤ X) : initialHeatDensity p X = 0 := by
  rcases hX.eq_or_lt with rfl | hX
  · have hs : mu p ∈ Ioc 0 (mu p) := ⟨mu_pos p, le_rfl⟩
    have hc : mu p ∈ Iic (mu p) := self_mem_Ici
    simp only [initialHeatDensity, perpetualHeatEnvelope, indicator_of_mem hs, indicator_of_mem hc]
    change perpetualHeatCoeff p * Real.exp (mu p) - Real.exp (rho p * mu p) +
      Real.exp (-mu p) = 0
    rw [perpetualHeatCoeff_fit, perpetualHeatCoeff_payoff_fit]
    ring
  · have hc : X ∉ Iic (mu p) := hX.not_ge
    have hs : X ∉ Ioc 0 (mu p) := fun h ↦ hc h.2
    simp [initialHeatDensity, perpetualHeatEnvelope, hc, hs]

private noncomputable def perpetualTailFormula (p : Parameters) (t X : ℝ) : ℝ :=
  perpetualHeatCoeff p * (Real.exp (X + t) - heatGaussianTail 1 (mu p) t X) +
    heatGaussianTail (rho p) (mu p) t X - heatGaussianTail (-1) (mu p) t X

private theorem heatFlow_perpetualProfile_eq_tail {p : Parameters} {t : ℝ} (ht : 0 < t) (X : ℝ) :
    heatFlow t (perpetualHeatProfile p) X = perpetualTailFormula p t X := by
  let F := fun z Y : ℝ ↦ Real.exp (z * Y) * heatGaussian t (Y - X)
  have hI (z : ℝ) : Integrable (F z) := integrable_exp_mul_heatGaussian ht z X
  have hupper (z : ℝ) : (∫ Y in Ioi (mu p), F z Y) = heatGaussianTail z (mu p) t X := by
    rw [← integral_Ici_eq_integral_Ioi, heatGaussianTail,
      ← integral_exp_mul_heatGaussian_Ici ht z X (mu p)]
  have hlower : (∫ Y in Iic (mu p), F 1 Y) =
      Real.exp (X + t) - heatGaussianTail 1 (mu p) t X := by
    have h := intervalIntegral.integral_Iic_add_Ioi (b := mu p) (hI 1).integrableOn (hI 1).integrableOn
    rw [hupper] at h
    change _ = ∫ Y, Real.exp (1 * Y) * heatGaussian t (Y - X) at h
    rw [integral_exp_mul_heatGaussian ht] at h
    simp only [one_mul, one_pow] at h
    linarith
  have he (Y : ℝ) : heatGaussian t (X - Y) * perpetualHeatProfile p Y =
      (Iic (mu p)).indicator (fun Y ↦ perpetualHeatCoeff p * F 1 Y) Y +
        (Ioi (mu p)).indicator (F (rho p)) Y - (Ioi (mu p)).indicator (F (-1)) Y := by
    have hneg : heatGaussian t (X - Y) = heatGaussian t (Y - X) := by
      rw [← neg_sub, heatGaussian_neg]
    rw [hneg]
    by_cases hY : Y ∈ Iic (mu p)
    · have ho : Y ∉ Ioi (mu p) := not_lt_of_ge (show Y ≤ mu p from hY)
      simp only [perpetualHeatProfile, perpetualHeatEnvelope, perpetualHeatCoeff, indicator_of_mem hY,
        indicator_of_notMem ho, F, one_mul, add_zero, sub_zero]
      ring
    · have ho : Y ∈ Ioi (mu p) := lt_of_not_ge (show ¬ Y ≤ mu p from hY)
      simp only [perpetualHeatProfile, perpetualHeatEnvelope, indicator_of_notMem hY,
        indicator_of_mem ho, F, zero_add, neg_one_mul]
      rw [heatPayoff_eq_of_nonneg ((mu_pos p).le.trans ho.le), zero_add, zero_sub]
      ring
  have hA : IntegrableOn (fun Y ↦ perpetualHeatCoeff p * F 1 Y) (Iic (mu p)) :=
    ((hI 1).const_mul _).integrableOn
  have hB (z : ℝ) : Integrable ((Ioi (mu p)).indicator (F z)) := (hI z).indicator measurableSet_Ioi
  have hAB := integral_sub ((hA.integrable_indicator measurableSet_Iic).add (hB (rho p))) (hB (-1))
  simp only [Pi.add_apply] at hAB
  simp_rw [heatFlow, he]
  rw [hAB, integral_add (hA.integrable_indicator measurableSet_Iic) (hB (rho p)),
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Ioi, integral_const_mul, hlower, hupper, hupper, perpetualTailFormula]

private theorem hasDerivAt_perpetualTailFormula {p : Parameters} {t : ℝ} (ht : 0 < t) (X : ℝ) :
    HasDerivAt (fun t ↦ perpetualTailFormula p t X)
      (perpetualTailFormula p t X - (1 - rho p ^ 2) * heatGaussianTail (rho p) (mu p) t X) t := by
  have hE : HasDerivAt (fun t : ℝ ↦ Real.exp (X + t)) (Real.exp (X + t)) t := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_add X).exp)
  have h₁ := hasDerivAt_heatGaussianTail_time ht 1 (mu p) X
  have hρ := hasDerivAt_heatGaussianTail_time ht (rho p) (mu p) X
  have hn := hasDerivAt_heatGaussianTail_time ht (-1) (mu p) X
  have h := (((hE.sub h₁).const_mul (perpetualHeatCoeff p)).add hρ).sub hn
  convert h using 1
  · rfl
  · simp only [perpetualTailFormula, one_pow, one_mul, neg_one_mul]
    have he : perpetualHeatCoeff p * ((1 - (X - mu p) / (2 * t)) *
        (Real.exp (mu p) * heatGaussian t (X - mu p))) =
      (1 - (X - mu p) / (2 * t)) * (((1 + rho p) / 2 * Real.exp (rho p * mu p)) *
        heatGaussian t (X - mu p)) := by
        rw [← perpetualHeatCoeff_fit]
        ring
    simp only [sub_add_eq_sub_sub, mul_sub]
    rw [he, perpetualHeatCoeff_payoff_fit]
    ring

private theorem perpetualTailFormula_limit (p : Parameters) (X : ℝ) :
    Tendsto (fun t ↦ perpetualTailFormula p t X) (𝓝[>] 0) (𝓝 (perpetualHeatProfile p X)) := by
  have hEcont : Continuous (fun t : ℝ ↦ Real.exp (X + t)) := by fun_prop
  have hE : Tendsto (fun t : ℝ ↦ Real.exp (X + t)) (𝓝[>] 0) (𝓝 (Real.exp X)) := by
    have h := hEcont.continuousAt (x := (0 : ℝ))
    simpa only [add_zero] using h.continuousWithinAt.tendsto (s := Ioi 0)
  rcases lt_trichotomy X (mu p) with hX | rfl | hX
  · have h₁ := tendsto_heatGaussianTail_of_lt 1 hX
    have hρ := tendsto_heatGaussianTail_of_lt (rho p) hX
    have hn := tendsto_heatGaussianTail_of_lt (-1) hX
    have h := (((hE.sub h₁).const_mul (perpetualHeatCoeff p)).add hρ).sub hn
    have hs : X ∉ Ioi (mu p) := not_lt_of_ge hX.le
    have hm : X ∈ Iic (mu p) := hX.le
    simpa only [perpetualTailFormula, perpetualHeatProfile, perpetualHeatEnvelope,
      perpetualHeatCoeff, indicator_of_mem hm, indicator_of_notMem hs, sub_zero, add_zero] using h
  · have h₁ := tendsto_heatGaussianTail_at_cut 1 (mu p)
    have hρ := tendsto_heatGaussianTail_at_cut (rho p) (mu p)
    have hn := tendsto_heatGaussianTail_at_cut (-1) (mu p)
    have h := (((hE.sub h₁).const_mul (perpetualHeatCoeff p)).add hρ).sub hn
    have hs : mu p ∉ Ioi (mu p) := by simp
    have hm : mu p ∈ Iic (mu p) := self_mem_Iic
    have hmatch : perpetualHeatCoeff p * Real.exp (mu p) =
        Real.exp (rho p * mu p) - Real.exp (-mu p) := by
      rw [perpetualHeatCoeff_fit, perpetualHeatCoeff_payoff_fit]
      ring
    have he : perpetualHeatCoeff p * (Real.exp (mu p) - Real.exp (1 * mu p) * normalCDF 0) +
        Real.exp (rho p * mu p) * normalCDF 0 - Real.exp (-1 * mu p) * normalCDF 0 =
        perpetualHeatProfile p (mu p) := by
      simp only [one_mul, neg_one_mul, perpetualHeatProfile, perpetualHeatEnvelope,
        indicator_of_mem hm, indicator_of_notMem hs, add_zero]
      change perpetualHeatCoeff p * (Real.exp (mu p) - Real.exp (mu p) * normalCDF 0) +
        Real.exp (rho p * mu p) * normalCDF 0 - Real.exp (-mu p) * normalCDF 0 =
        perpetualHeatCoeff p * Real.exp (mu p)
      linear_combination -(normalCDF 0) * hmatch
    simpa only [perpetualTailFormula, he] using h
  · have h₁ := tendsto_heatGaussianTail_of_gt 1 hX
    have hρ := tendsto_heatGaussianTail_of_gt (rho p) hX
    have hn := tendsto_heatGaussianTail_of_gt (-1) hX
    have h := (((hE.sub h₁).const_mul (perpetualHeatCoeff p)).add hρ).sub hn
    have hs : X ∈ Ioi (mu p) := hX
    have hm : X ∉ Iic (mu p) := not_le_of_gt hX
    rw [perpetualHeatProfile, perpetualHeatEnvelope, indicator_of_mem hs, indicator_of_notMem hm,
      zero_add, heatPayoff_eq_of_nonneg ((mu_pos p).le.trans hX.le), zero_add, zero_sub]
    simpa only [perpetualTailFormula, one_mul, neg_one_mul, sub_self, mul_zero, zero_add] using h

/-- The perpetual price is the Gaussian evolution of its initial profile
plus the premium source supported on the perpetual exercise side. -/
theorem heatPerpetualPut_eq_heatPotential (p : Parameters) {t : ℝ} (ht : 0 < t) (X : ℝ) :
    heatPerpetualPut p t X = heatFlow t (perpetualHeatProfile p) X +
      (1 - rho p ^ 2) * (∫ s in (0 : ℝ)..t, Real.exp (t - s) *
        heatGaussianTail (rho p) (mu p) s X) := by
  let k := 1 - rho p ^ 2
  let G := fun s ↦ Real.exp (-s) * perpetualTailFormula p s X
  let g := fun s ↦ -(k * (Real.exp (-s) * heatGaussianTail (rho p) (mu p) s X))
  have hG (s : ℝ) (hs : 0 < s) : HasDerivAt G (g s) s := by
    have h := ((hasDerivAt_id s).neg.exp).mul (hasDerivAt_perpetualTailFormula (p := p) hs X)
    convert h using 1
    · rfl
    · simp only [g, k, Pi.neg_apply, id_eq]
      ring
  have hk : 0 ≤ k := (one_sub_rho_sq_pos p).le
  have hNorm (s : ℝ) (hs : 0 ≤ s) : ‖g s‖ ≤ k * Real.exp (rho p * X) := by
    have hCDFpos := cdf_nonneg (gaussianReal 0 1) ((X + 2 * rho p * s - mu p) / Real.sqrt (2 * s))
    have hCDFle := cdf_le_one (gaussianReal 0 1) ((X + 2 * rho p * s - mu p) / Real.sqrt (2 * s))
    dsimp only [g, heatGaussianTail, normalCDF]
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg hk (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le hCDFpos)))]
    apply mul_le_mul_of_nonneg_left ?_ hk
    rw [← mul_assoc, ← Real.exp_add]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le hCDFle).trans ?_
    apply Real.exp_le_exp.mpr
    have haux := mul_nonneg hk hs
    dsimp [k] at haux
    linarith only [haux]
  have hgmeas : Measurable g := by
    have hΦ : Continuous normalCDF := continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_normalCDF x).continuousAt
    dsimp only [g, heatGaussianTail]
    fun_prop
  have hI : IntervalIntegrable g volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2
    have hconst : IntegrableOn (fun _ : ℝ ↦ k * Real.exp (rho p * X)) (Ioc 0 t) :=
      integrableOn_const (ne_of_lt (measure_Ioc_lt_top : volume (Ioc 0 t) < ⊤))
    apply hconst.mono' (hgmeas.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    exact hNorm s hs.1.le
  have h₀ : Tendsto G (𝓝[>] 0) (𝓝 (perpetualHeatProfile p X)) := by
    have hE : Continuous (fun s : ℝ ↦ Real.exp (-s)) := by fun_prop
    simpa only [G, neg_zero, Real.exp_zero, one_mul] using
      (hE.continuousAt.continuousWithinAt.tendsto (s := Ioi 0) (x := (0 : ℝ))).mul
        (perpetualTailFormula_limit p X)
  have hT := (hG t ht).continuousAt.continuousWithinAt.tendsto (s := Iio t)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (fun s hs ↦ hG s hs.1) hI h₀ hT
  simp only [g, G, ← neg_mul] at hFTC
  rw [intervalIntegral.integral_const_mul] at hFTC
  have hpot : (∫ s in (0 : ℝ)..t, Real.exp (t - s) * heatGaussianTail (rho p) (mu p) s X) =
      Real.exp t * ∫ s in (0 : ℝ)..t, Real.exp (-s) * heatGaussianTail (rho p) (mu p) s X := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [← mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  have hcancel : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  rw [heatPerpetualPut, heatFlow_perpetualProfile_eq_tail ht, hpot]
  have hf := congrArg (fun y : ℝ ↦ Real.exp t * y) hFTC
  simp only [mul_sub, ← mul_assoc, hcancel, one_mul] at hf
  dsimp [k] at hf
  linear_combination hf

end AmericanPut
