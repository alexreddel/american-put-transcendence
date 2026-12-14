import AmericanPut.Analysis.PremiumDifference
import AmericanPut.Analysis.PremiumStopping

/-!
# Normalized long-maturity gap inputs from stopping-side value matching

The value on the perpetual exercise side controls the outgoing weighted
moments. At the edge of that side the vanishing excess value also gives a
bound on the integrated moving strip source.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Topology

private noncomputable def premiumGapEnvelope (p : Parameters) (X : ℝ) : ℝ :=
  perpetualHeatEnvelope p X + (Iic (mu p)).indicator (fun X ↦ Real.exp (rho p * X)) X

private theorem integrable_weightedPremiumGapEnvelope {p : Parameters} {z : ℝ} (hz : 1 < z) :
    Integrable (fun X ↦ Real.exp (z * X) * premiumGapEnvelope p X) := by
  have hρ : 0 < z + rho p := by linarith [(rho_mem_Ioo p).1]
  have hE := integrableOn_exp_mul_Iic hρ (mu p)
  have he (X : ℝ) : Real.exp (z * X) * (Iic (mu p)).indicator (fun X ↦ Real.exp (rho p * X)) X =
      (Iic (mu p)).indicator (fun X ↦ Real.exp ((z + rho p) * X)) X := by
    by_cases hx : X ∈ Iic (mu p)
    · rw [indicator_of_mem hx, indicator_of_mem hx, ← Real.exp_add]
      congr 1
      ring
    · simp [hx]
  simp only [premiumGapEnvelope, mul_add, he]
  exact (perpetualHeatEnvelope_integrable (by linarith : -1 < z)).add
    (hE.integrable_indicator measurableSet_Iic)

private theorem abs_heatPremiumDifference_le {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hstop : ∀ t > 0, ∀ X ≥ mu p, heatPremiumPut p b t X = heatPayoff p t X)
    {t : ℝ} (ht : 0 < t) (X : ℝ) :
    |heatPremiumDifference p b t X| ≤ Real.exp t * premiumGapEnvelope p X := by
  by_cases hx : X ≤ mu p
  · have hperp : heatPerpetualPut p t X = Real.exp t * perpetualHeatEnvelope p X := by
      have hX : X ∉ Ioi (mu p) := not_lt_of_ge hx
      simp [heatPerpetualPut, perpetualHeatProfile, hX]
    have hpnonneg : 0 ≤ heatPerpetualPut p t X := by
      have h := heatPerpetualPut_sub_payoff p t X
      linarith [mul_nonneg (Real.exp_pos t).le (initialHeatDensity_nonneg p X), heatPayoff_nonneg p t X]
    have hfinite := heatPremiumPut_le_exp (p := p) b ht.le X
    have hfinite₀ := heatPremiumPut_nonneg hb ht X
    rw [heatPremiumDifference_of_pos ht, premiumGapEnvelope, indicator_of_mem hx,
      mul_add, ← Real.exp_add]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hX := lt_of_not_ge hx
    have hc : X ∉ Iic (mu p) := hx
    simp [heatPremiumDifference_zero_on_perpetual_side ht hX.le (hstop t ht X hX.le), premiumGapEnvelope,
      perpetualHeatEnvelope, hc]

private theorem weightedMoment_premiumDifference_limit {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hstop : ∀ t > 0, ∀ X ≥ mu p, heatPremiumPut p b t X = heatPayoff p t X)
    {z : ℝ} (hz : 1 < z) :
    Tendsto (weightedHeatMoment (heatPremiumDifference p b) z) atTop (𝓝 0) := by
  let M := ∫ X : ℝ, Real.exp (z * X) * premiumGapEnvelope p X
  have hneg : 1 - z ^ 2 < 0 := by nlinarith
  have hlim := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)).mul_const M
  simp only [Function.comp_def, id_eq, zero_mul] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [Real.norm_eq_abs]
  refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hI := integrable_weightedHeatMoment_of_mildHeatBalance hb
    (heatPremiumDifference_satisfiesMildHeatBalance hb) (show 0 ≤ z by linarith) ht.le
  have hD := (integrable_weightedPremiumGapEnvelope (p := p) hz).const_mul (Real.exp t)
  have hcmp : (∫ X : ℝ, |Real.exp (z * X) * heatPremiumDifference p b t X|) ≤ Real.exp t * M := by
    rw [← integral_const_mul]
    apply integral_mono hI.abs hD
    intro X
    simp only [abs_mul, abs_of_pos (Real.exp_pos (z * X))]
    rw [mul_left_comm (Real.exp t)]
    exact mul_le_mul_of_nonneg_left (abs_heatPremiumDifference_le hb hstop ht X) (Real.exp_pos _).le
  rw [weightedHeatMoment, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-(z ^ 2) * t) * (Real.exp t * M) :=
      mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hcmp) (Real.exp_pos _).le
    _ = _ := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Value matching on the perpetual exercise side implies the exact
normalized nonlinear Laplace equation. -/
theorem satisfiesGapEquation_of_perpetual_side_valueMatching {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hstop : ∀ t > 0, ∀ X ≥ mu p, heatPremiumPut p b t X = heatPayoff p t X) :
    SatisfiesGapEquation p (extendedBoundaryGap p b) := by
  have h := satisfiesGapEquation_of_weightedHeatMassBalance hb
    (weightedHeatMoment (heatPremiumDifference p b))
    (fun z hz ↦ weightedMoment_premiumDifference_limit hb hstop hz)
    (fun z hz T hT ↦ weightedHeatBalance_of_mildHeatBalance hb
      (heatPremiumDifference_satisfiesMildHeatBalance hb) z (by linarith) T hT)
  intro z hz
  rw [← h z hz]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [extendedBoundaryGap_eq (show 0 < t from ht).le]

private theorem heatGaussian_lower_on_strip {p : Parameters} {T s Y : ℝ}
    (hs₀ : 0 ≤ s) (hs : s ≤ T) (hY : Y ∈ Icc 0 (mu p)) :
    (Real.sqrt (4 * Real.pi * (T + 1)))⁻¹ * Real.exp (-(mu p ^ 2) / 4) ≤
      heatGaussian (T + 1 - s) (mu p - Y) := by
  have hτ : 1 ≤ T + 1 - s := by linarith
  have hτ' : 0 < T + 1 - s := zero_lt_one.trans_le hτ
  have hdiff : (mu p - Y) ^ 2 ≤ mu p ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hY.2) (sub_le_self _ hY.1) _
  have hArg : (mu p - Y) ^ 2 / (4 * (T + 1 - s)) ≤ mu p ^ 2 / 4 := by
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num : 0 < (4 : ℝ)) ?_).trans
      (div_le_div_of_nonneg_right hdiff (by norm_num))
    linarith
  have hpi : 0 < 4 * Real.pi := by positivity [Real.pi_pos]
  have htime := mul_le_mul_of_nonneg_left (sub_le_self (T + 1) hs₀) hpi.le
  unfold heatGaussian
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le ?_
  · rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos hpi hτ'))
    exact Real.sqrt_le_sqrt htime
  · simpa only [neg_div] using neg_le_neg hArg
  · positivity

private theorem heatFlow_strip_lower {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {T s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ T) :
    ((Real.sqrt (4 * Real.pi * (T + 1)))⁻¹ * Real.exp (-(mu p ^ 2) / 4)) *
      weightedHeatStrip p b 0 s ≤ heatFlow (T + 1 - s) (heatStripSource p b s) (mu p) := by
  let c := (Real.sqrt (4 * Real.pi * (T + 1)))⁻¹ * Real.exp (-(mu p ^ 2) / 4)
  let a := logBoundary p b s
  let g := fun Y ↦ heatGaussian (T + 1 - s) (mu p - Y) * Real.exp (s + rho p * Y)
  let f := fun Y ↦ c * Real.exp (s + rho p * Y)
  have hgap := boundaryGap_mem_Icc hb hs₀
  have ha : a ≤ mu p := sub_nonneg.mp hgap.1
  have ha₀ : 0 ≤ a := by
    dsimp [a]
    unfold boundaryGap at hgap
    linarith [hgap.2]
  have hg : Continuous g := by unfold g heatGaussian; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : c * weightedHeatStrip p b 0 s = ∫ Y in Ioc a (mu p), f Y := by
    simp only [weightedHeatStrip, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, one_mul, add_zero]
    rw [intervalIntegral.integral_of_le ha, ← mul_assoc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun Y _ ↦ ?_
    dsimp [f]
    rw [Real.exp_add, mul_assoc]
  have h₁ : heatFlow (T + 1 - s) (heatStripSource p b s) (mu p) =
      ∫ Y in Ioc a (mu p), g Y := by
    rw [heatFlow, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    refine Eventually.of_forall fun Y ↦ ?_
    have he : mu p - extendedBoundaryGap p b s = a := by
      rw [extendedBoundaryGap_eq hs₀, boundaryGap, sub_sub_cancel]
    change heatGaussian (T + 1 - s) (mu p - Y) * heatStripSource p b s Y =
      (Ioc a (mu p)).indicator g Y
    rw [heatStripSource, he]
    by_cases hY : Y ∈ Ioc a (mu p)
    · rw [indicator_of_mem hY, indicator_of_mem hY]
    · rw [indicator_of_notMem hY, indicator_of_notMem hY, mul_zero]
  rw [h₀, h₁]
  refine setIntegral_mono_on (hf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hg.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun Y hY ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (heatGaussian_lower_on_strip (p := p) hs₀ hs ⟨ha₀.trans hY.1.le, hY.2⟩)
    (Real.exp_pos _).le

private theorem heatFlow_initialHeatDensity_upper {p : Parameters} {t : ℝ} (ht : 0 < t) :
    heatFlow t (initialHeatDensity p) (mu p) ≤
      (Real.sqrt (4 * Real.pi * t))⁻¹ * ∫ Y, initialHeatDensity p Y := by
  let c := (Real.sqrt (4 * Real.pi * t))⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hI : Integrable (initialHeatDensity p) := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      weightedInitialHeat_integrable (p := p) (z := 0) (by norm_num)
  have hmul (Y : ℝ) : heatGaussian t (mu p - Y) * initialHeatDensity p Y ≤
      c * initialHeatDensity p Y := by
    apply mul_le_mul_of_nonneg_right _ (initialHeatDensity_nonneg p Y)
    unfold heatGaussian
    apply mul_le_of_le_one_right hc
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hIg : Integrable (fun Y ↦ heatGaussian t (mu p - Y) * initialHeatDensity p Y) := by
    have hcont : Continuous (fun Y ↦ heatGaussian t (mu p - Y)) := by unfold heatGaussian; fun_prop
    refine (hI.const_mul c).mono' (hcont.aestronglyMeasurable.mul hI.aestronglyMeasurable)
      (Eventually.of_forall fun Y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (heatGaussian_nonneg _ _) (initialHeatDensity_nonneg p Y))]
    exact hmul Y
  simpa only [heatFlow, integral_const_mul, c] using integral_mono hIg (hI.const_mul c) hmul

private theorem weightedHeatStrip_mass_bound {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hzero : ∀ t > 0, heatPremiumDifference p b t (mu p) = 0)
    {T : ℝ} (hT : 0 ≤ T) :
    (1 - rho p ^ 2) * (∫ s in (0 : ℝ)..T, weightedHeatStrip p b 0 s) ≤
      (∫ Y, initialHeatDensity p Y) / Real.exp (-(mu p ^ 2) / 4) := by
  let k := 1 - rho p ^ 2
  let C := Real.exp (-(mu p ^ 2) / 4)
  let a := (Real.sqrt (4 * Real.pi * (T + 1)))⁻¹
  have hT' : 0 < T + 1 := by linarith
  have ha : 0 < a := by dsimp [a]; positivity [Real.pi_pos]
  have hC : 0 < C := Real.exp_pos _
  have hk : 0 ≤ k := by
    dsimp [k]
    nlinarith only [mul_pos (one_add_rho_pos p) (one_sub_rho_pos p)]
  let F := fun s ↦ heatFlow (T + 1 - s) (heatStripSource p b s) (mu p)
  have hI := integrableOn_heatFlow_heatStripSource hb (T + 1) (mu p)
  have hsub : Ioo 0 T ⊆ Ioo 0 (T + 1) := fun _ hs ↦ ⟨hs.1, by linarith [hs.2]⟩
  have hcmp : a * C * (∫ s in (0 : ℝ)..T, weightedHeatStrip p b 0 s) ≤
      ∫ s in Ioo 0 (T + 1), F s := by
    simp only [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    have hcont : ContinuousOn (weightedHeatStrip p b 0) (Icc 0 T) :=
      (continuousOn_weightedHeatStrip hb 0).mono (fun _ hs ↦ hs.1)
    have hI₀ : IntegrableOn (weightedHeatStrip p b 0) (Ioo 0 T) :=
      hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    exact (setIntegral_mono_on (hI₀.const_mul (a * C)) (hI.mono_set hsub) measurableSet_Ioo
      (fun s hs ↦ heatFlow_strip_lower hb hs.1.le hs.2.le)).trans
      (setIntegral_mono_set hI (Eventually.of_forall fun s ↦ heatFlow_heatStripSource_nonneg p b _ _ _)
        (Eventually.of_forall hsub))
  have hbal := (heatPremiumDifference_satisfiesMildHeatBalance hb).2 (T + 1) hT' (mu p)
  rw [hzero (T + 1) hT'] at hbal
  have hupper := heatFlow_initialHeatDensity_upper (p := p) hT'
  apply (le_div_iff₀ hC).mpr
  apply (mul_le_mul_iff_right₀ ha).mp
  calc
    a * (k * (∫ s in (0 : ℝ)..T, weightedHeatStrip p b 0 s) * C) =
        k * (a * C * (∫ s in (0 : ℝ)..T, weightedHeatStrip p b 0 s)) := by ring
    _ ≤ k * (∫ s in Ioo 0 (T + 1), F s) := mul_le_mul_of_nonneg_left hcmp hk
    _ = heatFlow (T + 1) (initialHeatDensity p) (mu p) := (sub_eq_zero.mp hbal.symm).symm
    _ ≤ a * (∫ Y, initialHeatDensity p Y) := hupper

/-- Vanishing of the price difference at the perpetual boundary alone
bounds the total moving strip source and gives exponential gap mass. -/
theorem integrable_rescaledGap_of_valueMatching_at_perpetual {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hstop : ∀ t > 0, heatPremiumPut p b t (mu p) = heatPayoff p t (mu p)) :
    IntegrableOn (rescaledGap p b) (Ioi 0) := by
  let M := (∫ Y, initialHeatDensity p Y) / Real.exp (-(mu p ^ 2) / 4)
  let source := fun T ↦ (1 - rho p ^ 2) * (∫ s in (0 : ℝ)..T, weightedHeatStrip p b 0 s)
  have hz (t : ℝ) (ht : 0 < t) : heatPremiumDifference p b t (mu p) = 0 :=
    heatPremiumDifference_zero_on_perpetual_side ht le_rfl (hstop t ht)
  exact integrable_rescaledGap_of_heatMassBalance hb (fun T ↦ M - source T) M
    (fun T hT ↦ sub_nonneg.mpr (weightedHeatStrip_mass_bound hb hz hT))
    (fun T _ ↦ sub_add_cancel _ _)

/-- The premium equation together with value matching throughout the
stopping region implies both normalized gap inputs. -/
theorem normalizedGapInputs_of_stoppingSide_valueMatching {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hstop : ∀ t > 0, ∀ X ≥ logBoundary p b t, heatPremiumPut p b t X = heatPayoff p t X) :
    IntegrableOn (rescaledGap p b) (Ioi 0) ∧ SatisfiesGapEquation p (extendedBoundaryGap p b) := by
  have hperp (t : ℝ) (ht : 0 < t) (X : ℝ) (hX : mu p ≤ X) :
      heatPremiumPut p b t X = heatPayoff p t X :=
    hstop t ht X ((sub_nonneg.mp (boundaryGap_mem_Icc hb ht.le).1).trans hX)
  exact ⟨integrable_rescaledGap_of_valueMatching_at_perpetual hb
    (fun t ht ↦ hperp t ht (mu p) le_rfl),
    satisfiesGapEquation_of_perpetual_side_valueMatching hb hperp⟩

/-- The premium equation implies finite exponential gap mass and the
normalized nonlinear Laplace identity. -/
theorem normalizedGapInputs_of_isExerciseBoundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) :
    IntegrableOn (rescaledGap p b) (Ioi 0) ∧ SatisfiesGapEquation p (extendedBoundaryGap p b) :=
  normalizedGapInputs_of_stoppingSide_valueMatching hb fun _ ht _ hx ↦
    heatPremiumPut_eq_payoff_of_logBoundary_le hb ht hx

end AmericanPut
