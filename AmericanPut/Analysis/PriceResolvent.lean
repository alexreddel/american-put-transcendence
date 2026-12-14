import AmericanPut.Analysis.HeatSourceLaplace
import AmericanPut.Analysis.PremiumDifference
import AmericanPut.Analysis.PremiumStopping
import AmericanPut.Analysis.PriceTransform

/-! # The real Laplace transform of the put price difference -/

namespace AmericanPut

open MeasureTheory Set

private theorem measurable_priceInitialDensity (p : Parameters) :
    Measurable (initialHeatDensity p) := by
  unfold initialHeatDensity perpetualHeatEnvelope
  have h₀ : Measurable (fun X : ℝ ↦ (1 + rho p) / 2 *
      Real.exp (-(1 - rho p) * mu p) * Real.exp X) := by fun_prop
  have h₁ : Measurable (fun X : ℝ ↦ Real.exp (rho p * X)) := by fun_prop
  have h₂ : Measurable (fun X : ℝ ↦ Real.exp (-X)) := by fun_prop
  exact ((h₀.indicator measurableSet_Iic).sub (h₁.indicator measurableSet_Ioc)).add
    (h₂.indicator measurableSet_Ioc)

private theorem priceStripSource_bound {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (t Y : ℝ) :
    heatStripSource p b t Y ≤ (Icc 0 (mu p)).indicator
      (fun _ ↦ Real.exp (t + |rho p| * mu p)) Y := by
  unfold heatStripSource
  rcases em (Y ∈ Ioc (mu p - extendedBoundaryGap p b t) (mu p)) with hY | hY
  · have hpos : 0 ≤ Y := (sub_nonneg.mpr (extendedBoundaryGap_mem_Icc hb t).2).trans hY.1.le
    rw [indicator_of_mem hY, indicator_of_mem (show Y ∈ Icc 0 (mu p) from ⟨hpos, hY.2⟩)]
    apply Real.exp_le_exp.mpr
    exact add_le_add_right (calc
      rho p * Y ≤ |rho p| * Y := mul_le_mul_of_nonneg_right (le_abs_self _) hpos
      _ ≤ |rho p| * mu p := mul_le_mul_of_nonneg_left hY.2 (abs_nonneg _)) _
  · rw [indicator_of_notMem hY]
    exact indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) Y

private theorem priceStripSource_nonneg (p : Parameters) (b : ℝ → ℝ) (t Y : ℝ) :
    0 ≤ heatStripSource p b t Y := indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) Y

private theorem measurable_priceStripSource_slice (p : Parameters) (b : ℝ → ℝ) (t : ℝ) :
    Measurable (heatStripSource p b t) := by
  unfold heatStripSource
  exact (show Measurable (fun Y : ℝ ↦ Real.exp (t + rho p * Y)) by fun_prop).indicator measurableSet_Ioc

private theorem priceStripSource_integrable {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (t : ℝ) : Integrable (heatStripSource p b t) := by
  have hi : IntegrableOn (fun _ : ℝ ↦ Real.exp (t + |rho p| * mu p)) (Icc 0 (mu p)) :=
    integrableOn_const (ne_of_lt measure_Icc_lt_top)
  apply (hi.integrable_indicator measurableSet_Icc).mono'
  · exact (measurable_priceStripSource_slice p b t).aestronglyMeasurable
  · filter_upwards with Y
    rw [Real.norm_of_nonneg (priceStripSource_nonneg p b t Y)]
    exact priceStripSource_bound hb t Y

private theorem priceStripSource_weightedMass {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * ∫ Y, heatStripSource p b t Y) (Ioi 0) := by
  let C := mu p * Real.exp (|rho p| * mu p)
  have hC : 0 ≤ C := by dsimp [C]; positivity [(mu_pos p).le]
  have hi := (integrableOn_exp_mul_Ioi (show 1 - s < 0 by linarith) 0).const_mul C
  apply hi.mono'
  · exact ((by fun_prop : Measurable (fun t : ℝ ↦ Real.exp (-s * t))).mul
      ((measurable_heatStripSource hb).stronglyMeasurable.integral_prod_right'.measurable)
      ).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have hi' : IntegrableOn (fun _ : ℝ ↦ Real.exp (t + |rho p| * mu p)) (Icc 0 (mu p)) :=
      integrableOn_const (ne_of_lt measure_Icc_lt_top)
    have h := integral_mono (priceStripSource_integrable hb t)
      (hi'.integrable_indicator measurableSet_Icc) (priceStripSource_bound hb t)
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (mu_pos p).le, sub_zero, smul_eq_mul] at h
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
      (integral_nonneg (priceStripSource_nonneg p b t)))]
    calc
      _ ≤ Real.exp (-s * t) * (mu p * Real.exp (t + |rho p| * mu p)) :=
        mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
      _ = _ := by
        change _ = C * Real.exp ((1 - s) * t)
        rw [show (1 - s) * t = -s * t + t by ring]
        simp only [C, Real.exp_add]
        ring

/-- The normalized price difference on the original Laplace half-line.
The two terms are the resolvents of the expiry data and the moving strip. -/
theorem laplace_heatPremiumDifference {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 1 < s) (X : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * heatPremiumDifference p b t X) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * heatPremiumDifference p b t X) =
      (∫ Y : ℝ, (Real.exp (-(Real.sqrt s * |X - Y|)) / (2 * Real.sqrt s)) *
        initialHeatDensity p Y) -
      (1 - rho p ^ 2) * (∫ v in Ioi (0 : ℝ), Real.exp (-s * v) * ∫ Y : ℝ,
        (Real.exp (-(Real.sqrt s * |X - Y|)) / (2 * Real.sqrt s)) * heatStripSource p b v Y) := by
  let A (t : ℝ) := Real.exp (-s * t) * heatFlow t (initialHeatDensity p) X
  let B (t : ℝ) := Real.exp (-s * t) *
    ∫ v in Ioo (0 : ℝ) t, heatFlow (t - v) (heatStripSource p b v) X
  have hs' : 0 < s := zero_lt_one.trans hs
  have hinit : Integrable (initialHeatDensity p) := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      (weightedInitialHeat_integrable (p := p) (z := 0) (by norm_num))
  obtain ⟨hAi, hA⟩ := laplace_heatFlow hs' (measurable_priceInitialDensity p) hinit X
  obtain ⟨hBi, hB⟩ := laplace_heatFlow_timeIntegral hs' (measurable_heatStripSource hb)
    (priceStripSource_nonneg p b) (fun v _ ↦ priceStripSource_integrable hb v)
    (priceStripSource_weightedMass hb hs) X
  have hpoint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      Real.exp (-s * t) * heatPremiumDifference p b t X = A t - (1 - rho p ^ 2) * B t := by
    rw [(heatPremiumDifference_satisfiesMildHeatBalance hb).2 t ht X]
    unfold A B
    ring
  have he : (fun t ↦ Real.exp (-s * t) * heatPremiumDifference p b t X) =ᵐ[volume.restrict (Ioi 0)]
      (fun t ↦ A t - (1 - rho p ^ 2) * B t) :=
    ae_restrict_of_forall_mem measurableSet_Ioi hpoint
  have hAi' : IntegrableOn A (Ioi 0) := hAi
  have hBi' : IntegrableOn B (Ioi 0) := hBi
  constructor
  · exact (hAi'.sub (hBi'.const_mul _)).congr he.symm
  · calc
      _ = ∫ t in Ioi (0 : ℝ), A t - (1 - rho p ^ 2) * B t := integral_congr_ae he
      _ = _ := by
        change (∫ t in Ioi (0 : ℝ), A t) = _ at hA
        change (∫ t in Ioi (0 : ℝ), B t) = _ at hB
        rw [integral_sub hAi' (hBi'.const_mul _), integral_const_mul, hA, hB]

/-- The perpetual exercise region lies in the finite-maturity exercise region. -/
theorem heatPremiumDifference_eq_zero_on_perpetual_side {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t X : ℝ} (ht : 0 < t) (hX : mu p ≤ X) :
    heatPremiumDifference p b t X = 0 := by
  have hbnd : logBoundary p b t ≤ mu p := (logBoundary_mem_Icc hb ht.le).2
  exact heatPremiumDifference_zero_on_perpetual_side ht hX
    (heatPremiumPut_eq_payoff_of_logBoundary_le hb ht (hbnd.trans hX))

private theorem priceStripSource_eq_zero_above_perpetual (p : Parameters) (b : ℝ → ℝ) (t : ℝ)
    {Y : ℝ} (hY : mu p < Y) : heatStripSource p b t Y = 0 := by
  apply indicator_of_notMem
  exact fun h ↦ hY.not_ge h.2

private theorem integrable_mul_bounded_priceKernel {g k : ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable g) (hk : Measurable k) {M : ℝ} (hb : ∀ y, ‖k y‖ ≤ M) :
    Integrable (fun y ↦ k y * g y) := by
  apply (hi.norm.const_mul M).mono' (hk.mul hg).aestronglyMeasurable
  filter_upwards with y
  change ‖k y * g y‖ ≤ M * ‖g y‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)

private theorem integrableOn_priceStripSource_withKernel {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 1 < s) {k : ℝ → ℝ}
    (hk : Measurable k) {M : ℝ} (hkb : ∀ y, ‖k y‖ ≤ M) :
    IntegrableOn (fun v ↦ Real.exp (-s * v) * ∫ Y, k Y * heatStripSource p b v Y) (Ioi 0) := by
  apply ((priceStripSource_weightedMass hb hs).const_mul M).mono'
  · have hf : Measurable (fun z : ℝ × ℝ ↦ k z.2 * heatStripSource p b z.1 z.2) :=
      (hk.comp measurable_snd).mul (measurable_heatStripSource hb)
    exact ((by fun_prop : Measurable (fun v : ℝ ↦ Real.exp (-s * v))).mul
      hf.stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with v hv
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_left_comm M, ← integral_const_mul M]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    apply norm_integral_le_of_norm_le ((priceStripSource_integrable hb v).const_mul M)
    filter_upwards with y
    rw [norm_mul, Real.norm_of_nonneg (priceStripSource_nonneg p b v y)]
    exact mul_le_mul_of_nonneg_right (hkb y) (priceStripSource_nonneg p b v y)

set_option maxHeartbeats 750000 in
/-- The reflected observation lies in the perpetual exercise region.
Subtracting its zero value gives the real Dirichlet resolvent formula. -/
theorem laplace_heatPremiumDifference_dirichlet {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s X : ℝ} (hs : 1 < s) (hX : X < mu p) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * heatPremiumDifference p b t X) =
      (∫ Y : ℝ, (priceDirichletGreen (mu p - X) (mu p - Y) (Real.sqrt s : ℂ)).re *
        initialHeatDensity p Y) -
      (1 - rho p ^ 2) * (∫ v in Ioi (0 : ℝ), Real.exp (-s * v) * ∫ Y : ℝ,
        (priceDirichletGreen (mu p - X) (mu p - Y) (Real.sqrt s : ℂ)).re * heatStripSource p b v Y) := by
  let W := 2 * mu p - X
  let K (Z Y : ℝ) := Real.exp (-(Real.sqrt s * |Z - Y|)) / (2 * Real.sqrt s)
  let G (Y : ℝ) := (priceDirichletGreen (mu p - X) (mu p - Y) (Real.sqrt s : ℂ)).re
  let l := (2 * Real.sqrt s)⁻¹
  have hW : mu p < W := by dsimp [W]; linarith
  have hz : 0 < Real.sqrt s := Real.sqrt_pos.mpr (zero_lt_one.trans hs)
  have hmeas (Z : ℝ) : Measurable (K Z) := by unfold K; fun_prop
  have hbound (Z Y : ℝ) : ‖K Z Y‖ ≤ l := by
    rw [Real.norm_of_nonneg (by unfold K; positivity)]
    change _ ≤ (2 * Real.sqrt s)⁻¹
    rw [← one_div]
    exact (div_le_div_iff_of_pos_right (by positivity)).mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hK (Y : ℝ) (hY : Y ≤ mu p) : G Y = K X Y - K W Y := by
    have hs₀ : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
    have hWY : 0 ≤ W - Y := sub_nonneg.mpr (hY.trans hW.le)
    have hAbs : |mu p - X - (mu p - Y)| = |X - Y| := by
      rw [show mu p - X - (mu p - Y) = -(X - Y) by ring, abs_neg]
    have hSum : mu p - X + (mu p - Y) = W - Y := by dsimp [W]; ring
    dsimp only [G]
    rw [priceDirichletGreen_eq _ _ hs₀, hAbs, hSum]
    simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      ← Complex.ofReal_sub, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
    dsimp only [K]
    simp only [abs_of_nonneg hWY, sub_div, neg_mul]
  let A (Z : ℝ) := ∫ Y, K Z Y * initialHeatDensity p Y
  let B (Z : ℝ) := ∫ v in Ioi (0 : ℝ), Real.exp (-s * v) * ∫ Y, K Z Y * heatStripSource p b v Y
  have hl (Z : ℝ) : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * heatPremiumDifference p b t Z) =
      A Z - (1 - rho p ^ 2) * B Z := (laplace_heatPremiumDifference hb hs Z).2
  have hzero : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * heatPremiumDifference p b t W) = 0 := by
    calc
      _ = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change Real.exp (-s * t) * heatPremiumDifference p b t W = 0
        rw [heatPremiumDifference_eq_zero_on_perpetual_side hb ht hW.le, mul_zero]
      _ = _ := integral_zero _ _
  have hinit : Integrable (initialHeatDensity p) := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      (weightedInitialHeat_integrable (p := p) (z := 0) (by norm_num))
  have hAi (Z : ℝ) : Integrable (fun Y ↦ K Z Y * initialHeatDensity p Y) :=
    integrable_mul_bounded_priceKernel (measurable_priceInitialDensity p) hinit (hmeas Z) (hbound Z)
  have hBi (Z : ℝ) : IntegrableOn (fun v ↦ Real.exp (-s * v) *
      ∫ Y, K Z Y * heatStripSource p b v Y) (Ioi 0) :=
    integrableOn_priceStripSource_withKernel hb hs (hmeas Z) (hbound Z)
  have hA : (∫ Y : ℝ, G Y * initialHeatDensity p Y) = A X - A W := by
    dsimp only [A]
    rw [← integral_sub (hAi X) (hAi W)]
    apply integral_congr_ae
    filter_upwards with Y
    change G Y * initialHeatDensity p Y = K X Y * initialHeatDensity p Y - K W Y * initialHeatDensity p Y
    by_cases hY : Y ≤ mu p
    · rw [hK Y hY, sub_mul]
    · simp [initialHeatDensity_eq_zero_on_perpetual_side p (le_of_not_ge hY)]
  have hinner (v : ℝ) : (∫ Y : ℝ, G Y * heatStripSource p b v Y) =
      (∫ Y : ℝ, K X Y * heatStripSource p b v Y) -
        (∫ Y : ℝ, K W Y * heatStripSource p b v Y) := by
    have hI (Z : ℝ) : Integrable (fun Y ↦ K Z Y * heatStripSource p b v Y) :=
      integrable_mul_bounded_priceKernel (g := heatStripSource p b v) (k := K Z)
        (measurable_priceStripSource_slice p b v)
        (priceStripSource_integrable hb v) (hmeas Z) (hbound Z)
    rw [← integral_sub (hI X) (hI W)]
    apply integral_congr_ae
    filter_upwards with Y
    change G Y * heatStripSource p b v Y = K X Y * heatStripSource p b v Y -
      K W Y * heatStripSource p b v Y
    by_cases hY : Y ≤ mu p
    · rw [hK Y hY, sub_mul]
    · simp [priceStripSource_eq_zero_above_perpetual p b v (lt_of_not_ge hY)]
  have hB : (∫ v in Ioi (0 : ℝ), Real.exp (-s * v) * ∫ Y : ℝ,
      G Y * heatStripSource p b v Y) = B X - B W := by
    dsimp only [B]
    rw [← integral_sub (hBi X) (hBi W)]
    simp_rw [hinner, mul_sub]
  have he := hzero.symm.trans (hl W)
  change _ = (∫ Y : ℝ, G Y * initialHeatDensity p Y) -
    (1 - rho p ^ 2) * (∫ v in Ioi (0 : ℝ), Real.exp (-s * v) * ∫ Y : ℝ,
      G Y * heatStripSource p b v Y)
  rw [hl X, hA, hB]
  linarith

end AmericanPut
