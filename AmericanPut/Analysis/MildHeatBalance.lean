import AmericanPut.Analysis.HeatGaussian
import AmericanPut.Analysis.PerpetualHeat
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Heat mass balance from the Gaussian source formula

The Gaussian convolution on the spatial line preserves exponential moments
up to the adjoint factor. Fubini then gives the weighted heat balances directly
for a mild heat solution with the moving-strip source.
-/

namespace AmericanPut

open MeasureTheory Set Function

/-- The heat kernel acting on a spatial density. -/
noncomputable def heatFlow (t : ℝ) (g : ℝ → ℝ) (X : ℝ) : ℝ :=
  ∫ Y : ℝ, heatGaussian t (X - Y) * g Y

private theorem measurable_heatGaussian_uncurry : Measurable (uncurry heatGaussian) := by
  unfold uncurry heatGaussian
  fun_prop

set_option maxHeartbeats 800000 in
/-- The heat flow transports an integrable exponential moment by the adjoint factor. -/
theorem integrable_weightedHeatFlow_and_moment {g : ℝ → ℝ} (hg : Measurable g)
    {t : ℝ} (ht : 0 < t) (z : ℝ) (hi : Integrable (fun Y ↦ Real.exp (z * Y) * g Y)) :
    Integrable (fun X ↦ Real.exp (z * X) * heatFlow t g X) ∧
      (∫ X : ℝ, Real.exp (z * X) * heatFlow t g X) =
        Real.exp (z ^ 2 * t) * (∫ Y : ℝ, Real.exp (z * Y) * g Y) := by
  let F := fun Y X : ℝ ↦ g Y * (Real.exp (z * X) * heatGaussian t (X - Y))
  have hF : Measurable (uncurry F) := by
    have hP : Measurable (fun u : ℝ × ℝ ↦ (t, u.2 - u.1)) := by fun_prop
    have hG := Measurable.comp (g := uncurry heatGaussian) measurable_heatGaussian_uncurry hP
    change Measurable (fun u : ℝ × ℝ ↦ heatGaussian t (u.2 - u.1)) at hG
    have hE : Measurable (fun u : ℝ × ℝ ↦ Real.exp (z * u.2)) := by fun_prop
    exact (hg.comp measurable_fst).mul (hE.mul hG)
  have hmoment (Y : ℝ) : (∫ X : ℝ, F Y X) =
      Real.exp (z ^ 2 * t) * (Real.exp (z * Y) * g Y) := by
    simp only [F, integral_const_mul, integral_exp_mul_heatGaussian ht, Real.exp_add]
    ring
  have hnorm (Y : ℝ) : (∫ X : ℝ, ‖F Y X‖) =
      Real.exp (z ^ 2 * t) * ‖Real.exp (z * Y) * g Y‖ := by
    have he (X : ℝ) : ‖F Y X‖ = ‖g Y‖ * (Real.exp (z * X) * heatGaussian t (X - Y)) := by
      dsimp [F]
      rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (heatGaussian_nonneg _ _))]
    simp_rw [he, integral_const_mul, integral_exp_mul_heatGaussian ht, Real.exp_add, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    ring
  have hprod : Integrable (uncurry F) (volume.prod volume) := by
    have hs (Y : ℝ) : Integrable (F Y) volume :=
      (integrable_exp_mul_heatGaussian ht z Y).const_mul (g Y)
    have hI : Integrable (fun Y ↦ ∫ X, ‖F Y X‖) volume := by
      simp_rw [hnorm]
      exact hi.norm.const_mul (Real.exp (z ^ 2 * t))
    exact (integrable_prod_iff (μ := volume) (ν := volume) hF.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall hs, hI⟩
  have he (X : ℝ) : (∫ Y : ℝ, F Y X) = Real.exp (z * X) * heatFlow t g X := by
    rw [heatFlow, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun Y ↦ by dsimp [F]; ring
  constructor
  · simpa only [uncurry, he] using hprod.integral_prod_right
  · rw [← integral_const_mul]
    simp_rw [← he, ← hmoment]
    exact (integral_integral_swap hprod).symm

theorem integral_weightedHeatFlow {g : ℝ → ℝ} (hg : Measurable g)
    {t : ℝ} (ht : 0 < t) (z : ℝ) (hi : Integrable (fun Y ↦ Real.exp (z * Y) * g Y)) :
    (∫ X : ℝ, Real.exp (z * X) * heatFlow t g X) =
      Real.exp (z ^ 2 * t) * (∫ Y : ℝ, Real.exp (z * Y) * g Y) :=
  (integrable_weightedHeatFlow_and_moment hg ht z hi).2

/-- The strip between the finite and perpetual exercise boundaries supplies
the source in the heat equation for the perpetual-minus-finite price. -/
noncomputable def heatStripSource (p : Parameters) (b : ℝ → ℝ) (t Y : ℝ) : ℝ :=
  (Ioc (mu p - extendedBoundaryGap p b t) (mu p)).indicator
    (fun Y ↦ Real.exp (t + rho p * Y)) Y

private theorem heatStripSource_nonneg (p : Parameters) (b : ℝ → ℝ) (t Y : ℝ) :
    0 ≤ heatStripSource p b t Y := indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) Y

/-- Nonnegative kernel transport preserves the sign of the strip source. -/
theorem heatFlow_heatStripSource_nonneg (p : Parameters) (b : ℝ → ℝ) (T s X : ℝ) :
    0 ≤ heatFlow (T - s) (heatStripSource p b s) X :=
  integral_nonneg fun _ ↦ mul_nonneg (heatGaussian_nonneg _ _) (heatStripSource_nonneg p b _ _)

theorem measurable_heatStripSource {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : Measurable (uncurry (heatStripSource p b)) := by
  let S : Set (ℝ × ℝ) := {u | mu p - extendedBoundaryGap p b u.1 < u.2 ∧ u.2 ≤ mu p}
  have hS : MeasurableSet S := by
    change MeasurableSet ({u : ℝ × ℝ | mu p - extendedBoundaryGap p b u.1 < u.2} ∩
      {u | u.2 ≤ mu p})
    apply MeasurableSet.inter
    · exact measurableSet_lt (measurable_const.sub ((continuous_extendedBoundaryGap hb).measurable.comp
        measurable_fst)) measurable_snd
    · exact measurableSet_le measurable_snd measurable_const
  have hm : Measurable (fun u : ℝ × ℝ ↦ Real.exp (u.1 + rho p * u.2)) := by fun_prop
  exact hm.indicator hS

/-- At each spatial point the strip source is integrable in elapsed time. -/
theorem integrableOn_heatFlow_heatStripSource {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (T X : ℝ) :
    IntegrableOn (fun s ↦ heatFlow (T - s) (heatStripSource p b s) X) (Ioo 0 T) := by
  have hmeas : Measurable (fun s ↦ heatFlow (T - s) (heatStripSource p b s) X) := by
    have hP : Measurable (fun u : ℝ × ℝ ↦ (T - u.1, X - u.2)) := by fun_prop
    have hG := Measurable.comp (g := uncurry heatGaussian) measurable_heatGaussian_uncurry hP
    have h := hG.mul (measurable_heatStripSource hb)
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hconst : IntegrableOn (fun _ : ℝ ↦ Real.exp (T + rho p * X)) (Ioo 0 T) :=
    integrableOn_const (ne_of_lt measure_Ioo_lt_top)
  refine hconst.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
  rw [Real.norm_of_nonneg (heatFlow_heatStripSource_nonneg p b T s X)]
  let F := fun Y ↦ Real.exp (rho p * Y) * heatGaussian (T - s) (X - Y)
  have hF : Integrable F := by
    simpa only [F, ← neg_sub X, heatGaussian_neg] using
      integrable_exp_mul_heatGaussian (sub_pos.mpr hs.2) (rho p) X
  have he (Y : ℝ) : heatGaussian (T - s) (X - Y) * heatStripSource p b s Y =
      (Ioc (mu p - extendedBoundaryGap p b s) (mu p)).indicator (fun Y ↦ Real.exp s * F Y) Y := by
    unfold heatStripSource
    by_cases hY : Y ∈ Ioc (mu p - extendedBoundaryGap p b s) (mu p)
    · rw [indicator_of_mem hY, indicator_of_mem hY, Real.exp_add]
      dsimp [F]
      ring
    · rw [indicator_of_notMem hY, indicator_of_notMem hY, mul_zero]
  let I := Ioc (mu p - extendedBoundaryGap p b s) (mu p)
  have hi : Integrable (I.indicator (fun Y ↦ Real.exp s * F Y)) :=
    (hF.const_mul (Real.exp s)).indicator measurableSet_Ioc
  have hle : I.indicator (fun Y ↦ Real.exp s * F Y) ≤ fun Y ↦ Real.exp s * F Y := by
    intro Y
    by_cases hY : Y ∈ I
    · rw [indicator_of_mem hY]
    · rw [indicator_of_notMem hY]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (heatGaussian_nonneg _ _))
  have hcmp := integral_mono hi (hF.const_mul (Real.exp s)) hle
  simp_rw [heatFlow, he]
  refine hcmp.trans ?_
  have hF' : (fun Y ↦ Real.exp s * F Y) =
      fun Y ↦ Real.exp s * (Real.exp (rho p * Y) * heatGaussian (T - s) (Y - X)) := by
    funext Y
    have hG : heatGaussian (T - s) (X - Y) = heatGaussian (T - s) (Y - X) := by
      simpa only [neg_sub] using heatGaussian_neg (T - s) (Y - X)
    dsimp [F]
    rw [hG]
  rw [hF', integral_const_mul, integral_exp_mul_heatGaussian (sub_pos.mpr hs.2), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hρ : 0 ≤ 1 - rho p ^ 2 := by
    nlinarith only [mul_pos (one_add_rho_pos p) (one_sub_rho_pos p)]
  linarith only [mul_nonneg hρ (sub_nonneg.mpr hs.2.le)]

private theorem weightedHeatStripSource {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    Integrable (fun Y ↦ Real.exp (z * Y) * heatStripSource p b t Y) ∧
      (∫ Y : ℝ, Real.exp (z * Y) * heatStripSource p b t Y) =
        Real.exp t * ∫ Y in logBoundary p b t..mu p, Real.exp ((rho p + z) * Y) := by
  have he : mu p - extendedBoundaryGap p b t = logBoundary p b t := by
    rw [extendedBoundaryGap_eq ht, boundaryGap, sub_sub_cancel]
  have hφ : logBoundary p b t ≤ mu p := sub_nonneg.mp (boundaryGap_mem_Icc hb ht).1
  have hcont : Continuous (fun Y : ℝ ↦ Real.exp ((rho p + z) * Y)) := by fun_prop
  have hpoint (Y : ℝ) : Real.exp (z * Y) * heatStripSource p b t Y =
      (Ioc (logBoundary p b t) (mu p)).indicator
        (fun Y ↦ Real.exp t * Real.exp ((rho p + z) * Y)) Y := by
    rw [heatStripSource, he]
    by_cases h : Y ∈ Ioc (logBoundary p b t) (mu p)
    · rw [indicator_of_mem h, indicator_of_mem h, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    · simp [h]
  simp_rw [hpoint]
  refine ⟨?_, ?_⟩
  · have h : IntegrableOn (fun Y : ℝ ↦ Real.exp t * Real.exp ((rho p + z) * Y))
        (Ioc (logBoundary p b t) (mu p)) :=
      (continuous_const.mul hcont).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact h.integrable_indicator measurableSet_Ioc
  · rw [integral_indicator measurableSet_Ioc, integral_const_mul, intervalIntegral.integral_of_le hφ]

set_option maxHeartbeats 800000 in
private theorem integrated_weightedHeatStrip {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {T : ℝ} (hT : 0 < T) (z : ℝ) :
    Integrable (fun X ↦ Real.exp (z * X) *
      ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (heatStripSource p b s) X) ∧
    (∫ X : ℝ, Real.exp (z * X) *
      ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (heatStripSource p b s) X) =
        Real.exp (z ^ 2 * T) * (∫ s in (0 : ℝ)..T, weightedHeatStrip p b z s) := by
  let F := fun s X : ℝ ↦ Real.exp (z * X) * heatFlow (T - s) (heatStripSource p b s) X
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  have hm := measurable_heatStripSource hb
  have hF : Measurable (uncurry F) := by
    have hK : Measurable (fun u : (ℝ × ℝ) × ℝ ↦
        heatGaussian (T - u.1.1) (u.1.2 - u.2) * heatStripSource p b u.1.1 u.2) := by
      have hP : Measurable (fun u : (ℝ × ℝ) × ℝ ↦ (T - u.1.1, u.1.2 - u.2)) := by fun_prop
      have hQ : Measurable (fun u : (ℝ × ℝ) × ℝ ↦ (u.1.1, u.2)) := by fun_prop
      have hG := Measurable.comp (g := uncurry heatGaussian) measurable_heatGaussian_uncurry hP
      have hS := Measurable.comp (g := uncurry (heatStripSource p b)) hm hQ
      change Measurable (fun u : (ℝ × ℝ) × ℝ ↦ heatGaussian (T - u.1.1) (u.1.2 - u.2)) at hG
      change Measurable (fun u : (ℝ × ℝ) × ℝ ↦ heatStripSource p b u.1.1 u.2) at hS
      exact hG.mul hS
    have hE : Measurable (fun u : ℝ × ℝ ↦ Real.exp (z * u.2)) := by fun_prop
    dsimp [F, heatFlow, uncurry]
    exact hE.mul hK.stronglyMeasurable.integral_prod_right'.measurable
  have hslice (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) :
      Integrable (F s) ∧ (∫ X : ℝ, F s X) = Real.exp (z ^ 2 * T) * weightedHeatStrip p b z s := by
    obtain ⟨hI, hsource⟩ := weightedHeatStripSource hb hs.1.le z
    have hP : Measurable (fun X : ℝ ↦ (s, X)) := by fun_prop
    have hmeas := Measurable.comp (g := uncurry (heatStripSource p b)) hm hP
    change Measurable (heatStripSource p b s) at hmeas
    obtain ⟨hF', hmoment⟩ := integrable_weightedHeatFlow_and_moment hmeas (sub_pos.mpr hs.2) z hI
    refine ⟨hF', ?_⟩
    change (∫ X, Real.exp (z * X) * heatFlow (T - s) (heatStripSource p b s) X) = _
    rw [hmoment, hsource, weightedHeatStrip]
    have he : Real.exp (z ^ 2 * (T - s)) * Real.exp s =
        Real.exp (z ^ 2 * T) * Real.exp ((1 - z ^ 2) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [← mul_assoc, he, mul_assoc]
  have hFnorm (s X : ℝ) : ‖F s X‖ = F s X := Real.norm_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦
      mul_nonneg (heatGaussian_nonneg _ _) (heatStripSource_nonneg p b _ _)))
  have hstrip : IntegrableOn (weightedHeatStrip p b z) (Ioo 0 T) := by
    have hcont : ContinuousOn (weightedHeatStrip p b z) (Icc 0 T) :=
      (continuousOn_weightedHeatStrip hb z).mono (fun _ hs ↦ hs.1)
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hprod : Integrable (uncurry F) (ν.prod volume) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).2
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      exact (hslice s hs).1
    · have hh : Integrable (fun s ↦ Real.exp (z ^ 2 * T) * weightedHeatStrip p b z s) ν :=
        hstrip.const_mul _
      apply hh.congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      change Real.exp (z ^ 2 * T) * weightedHeatStrip p b z s = ∫ X, ‖F s X‖
      simp_rw [hFnorm]
      exact (hslice s hs).2.symm
  have he (X : ℝ) : (∫ s, F s X ∂ν) = Real.exp (z * X) *
      ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (heatStripSource p b s) X :=
    integral_const_mul _ _
  constructor
  · simpa only [uncurry, he] using hprod.integral_prod_right
  · simp_rw [← he]
    rw [← integral_integral_swap hprod, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact (hslice s hs).2

/-- The Gaussian initial value and moving-strip source representation of the
transformed difference of perpetual and finite-maturity prices. -/
def SatisfiesMildHeatBalance (p : Parameters) (b : ℝ → ℝ) (V : ℝ → ℝ → ℝ) : Prop :=
  V 0 = initialHeatDensity p ∧ ∀ T > 0, ∀ X,
    V T X = heatFlow T (initialHeatDensity p) X - (1 - rho p ^ 2) *
      ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (heatStripSource p b s) X

private theorem measurable_initialHeatDensity (p : Parameters) : Measurable (initialHeatDensity p) := by
  have h₀ : Measurable (fun X : ℝ ↦
    (1 + rho p) / 2 * Real.exp (-(1 - rho p) * mu p) * Real.exp X) := by fun_prop
  have h₁ : Measurable (fun X : ℝ ↦ Real.exp (rho p * X)) := by fun_prop
  have h₂ : Measurable (fun X : ℝ ↦ Real.exp (-X)) := by fun_prop
  exact ((h₀.indicator measurableSet_Iic).sub (h₁.indicator measurableSet_Ioc)).add
    (h₂.indicator measurableSet_Ioc)

/-- Every finite-time exponential spatial moment of a mild difference
with nonnegative exponent is absolutely integrable. -/
theorem integrable_weightedHeatMoment_of_mildHeatBalance {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {V : ℝ → ℝ → ℝ} (hmild : SatisfiesMildHeatBalance p b V)
    {z T : ℝ} (hz : 0 ≤ z) (hT : 0 ≤ T) :
    Integrable (fun X ↦ Real.exp (z * X) * V T X) := by
  rcases hT.eq_or_lt with rfl | hT
  · rw [hmild.1]
    exact weightedInitialHeat_integrable (by linarith)
  have hI := (integrable_weightedHeatFlow_and_moment (measurable_initialHeatDensity p) hT z
    (weightedInitialHeat_integrable (by linarith))).1
  have hS := (integrated_weightedHeatStrip hb hT z).1
  refine (hI.sub (hS.const_mul (1 - rho p ^ 2))).congr (Filter.Eventually.of_forall fun X ↦ ?_)
  change Real.exp (z * X) * heatFlow T (initialHeatDensity p) X -
    (1 - rho p ^ 2) * (Real.exp (z * X) *
      ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (heatStripSource p b s) X) =
        Real.exp (z * X) * V T X
  rw [hmild.2 T hT X]
  ring

/-- The mild Gaussian representation implies the exact finite-time heat
mass balance by weighted Fubini. -/
theorem weightedHeatBalance_of_mildHeatBalance {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {V : ℝ → ℝ → ℝ} (hmild : SatisfiesMildHeatBalance p b V)
    (z : ℝ) (hz : 0 ≤ z) (T : ℝ) (hT : 0 ≤ T) :
    weightedHeatMoment V z T + (1 - rho p ^ 2) * (∫ s in (0 : ℝ)..T, weightedHeatStrip p b z s) =
      ∫ X : ℝ, Real.exp (z * X) * initialHeatDensity p X := by
  rcases hT.eq_or_lt with rfl | hT
  · simp [weightedHeatMoment, hmild.1]
  obtain ⟨hI, hIeq⟩ := integrable_weightedHeatFlow_and_moment (measurable_initialHeatDensity p) hT z
    (weightedInitialHeat_integrable (by linarith))
  obtain ⟨hS, hSeq⟩ := integrated_weightedHeatStrip hb hT z
  have hv (X : ℝ) : Real.exp (z * X) * V T X =
      Real.exp (z * X) * heatFlow T (initialHeatDensity p) X - (1 - rho p ^ 2) *
        (Real.exp (z * X) * ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (heatStripSource p b s) X) := by
    rw [hmild.2 T hT X]
    ring
  simp_rw [weightedHeatMoment, hv, integral_sub hI (hS.const_mul (1 - rho p ^ 2)),
    integral_const_mul, hIeq, hSeq]
  have h₁ : Real.exp (-(z ^ 2) * T) * Real.exp (z ^ 2 * T) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    _ = (Real.exp (-(z ^ 2) * T) * Real.exp (z ^ 2 * T)) *
        (∫ X : ℝ, Real.exp (z * X) * initialHeatDensity p X) +
        (1 - rho p ^ 2) * (1 - Real.exp (-(z ^ 2) * T) * Real.exp (z ^ 2 * T)) *
          (∫ s in (0 : ℝ)..T, weightedHeatStrip p b z s) := by ring
    _ = _ := by rw [h₁]; ring

end AmericanPut
