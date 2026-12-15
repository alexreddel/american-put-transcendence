import AmericanPut.Analysis.StefanLayerRestart

/-!
# Restart of killed Gaussian evolution in moving coordinates
-/

namespace AmericanPut

open MeasureTheory Set Filter
open scoped Interval

/-- A weighted finite measure at expiry evolved by killed heat in the wall frame. -/
noncomputable def stefanInitialLayer (a : ℝ → ℝ) (k : ℝ)
    (μ : Measure ℝ) (ρ : ℝ → ℝ) (t y : ℝ) : ℝ :=
  ∫ z, stefanGaussian k t (y + a t - z) * ρ z ∂μ

set_option maxHeartbeats 900000 in
private theorem integrable_stefanInitial_prod {a ρ K : ℝ → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hρM : Measurable ρ) (hρ : Integrable ρ μ) (hKM : Measurable K)
    {k t C : ℝ} (ht : 0 < t) (hK : ∀ x, ‖K x‖ ≤ C) :
    Integrable (fun q : ℝ × ℝ ↦ K q.2 * (stefanGaussian k t (q.2 + a t - q.1) * ρ q.1))
      (μ.prod volume) := by
  let F (z x : ℝ) := stefanGaussian k t (x + a t - z) * ρ z
  let G (z x : ℝ) := K x * F z x
  have hFM : Measurable (fun q : ℝ × ℝ ↦ F q.1 q.2) := by unfold F stefanGaussian heatGaussian; fun_prop
  have hGM : Measurable (fun q : ℝ × ℝ ↦ G q.1 q.2) := (hKM.comp measurable_snd).mul hFM
  have hFI : Integrable (fun q : ℝ × ℝ ↦ F q.1 q.2) (μ.prod volume) := by
    refine (integrable_prod_iff hFM.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact Eventually.of_forall fun z ↦ by
        simpa only [F, add_sub_assoc] using
          (integrable_stefanGaussian_shift ht k (a t - z)).mul_const (ρ z)
    · refine (hρ.norm.const_mul (Real.exp (-k * t))).mono'
        hFM.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp only [F, norm_mul, Real.norm_of_nonneg (stefanGaussian_nonneg _ _ _), integral_mul_const,
        add_sub_assoc, integral_stefanGaussian_shift ht, le_rfl]
  refine (hFI.norm.const_mul C).mono' hGM.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
  change ‖K q.2 * F q.1 q.2‖ ≤ C * ‖F q.1 q.2‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hK q.2) (norm_nonneg _)

private theorem integral_mul_stefanInitialLayer {a ρ K : ℝ → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hρM : Measurable ρ) (hρ : Integrable ρ μ) (hKM : Measurable K)
    {k t C : ℝ} (ht : 0 < t) (hK : ∀ x, ‖K x‖ ≤ C) :
    (∫ x, K x * stefanInitialLayer a k μ ρ t x) =
      ∫ z, (∫ x, K x * stefanGaussian k t (x + a t - z)) * ρ z ∂μ := by
  let G (z x : ℝ) := K x * (stefanGaussian k t (x + a t - z) * ρ z)
  have hGI := integrable_stefanInitial_prod (a := a) (k := k) hρM hρ hKM ht hK
  simp only [stefanInitialLayer, ← integral_const_mul]
  change (∫ x, ∫ z, G z x ∂μ) = _
  rw [← integral_integral_swap (f := G) hGI]
  simp only [G, ← mul_assoc, integral_mul_const]

/-- Spatial integrability of the convolved initial layer at positive time. -/
theorem integrable_mul_stefanInitialLayer {a ρ K : ℝ → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hρM : Measurable ρ) (hρ : Integrable ρ μ) (hKM : Measurable K)
    {k t C : ℝ} (ht : 0 < t) (hK : ∀ x, ‖K x‖ ≤ C) :
    Integrable (fun x ↦ K x * stefanInitialLayer a k μ ρ t x) := by
  have hGI := integrable_stefanInitial_prod (a := a) (k := k) hρM hρ hKM ht hK
  simpa only [stefanInitialLayer, ← integral_const_mul] using hGI.integral_prod_right

set_option maxHeartbeats 1500000 in
/-- The killed initial evolution in moving coordinates is the stationary heat
flow from its positive-time trace plus the drift and killing Duhamel term. -/
theorem stefanInitialLayer_eq_heatDuhamel_from_time
    {a g ρ : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (haM : Measurable a) (hgM : Measurable g) (hρM : Measurable ρ) (hρ : Integrable ρ μ)
    {k s t : ℝ} (hs : 0 < s) (hst : s < t) (hk : 0 ≤ k) (y : ℝ)
    (ha : ContinuousOn a (Icc s t)) (hg : ContinuousOn g (Icc s t))
    (hDiff : ∀ u ∈ Ioo s t, HasDerivAt a (g u) u) :
    IntervalIntegrable (fun u ↦ ∫ x : ℝ, heatForcingKernel k (k - 1 + g u) (t - u) y x *
      stefanInitialLayer a k μ ρ u x) volume s t ∧
    stefanInitialLayer a k μ ρ t y =
      (∫ x : ℝ, heatGaussian (t - s) (y - x) * stefanInitialLayer a k μ ρ s x) +
        ∫ u in s..t, ∫ x : ℝ,
          heatForcingKernel k (k - 1 + g u) (t - u) y x * stefanInitialLayer a k μ ρ u x := by
  let Z (z : ℝ) := y + a 0 - z
  let F (z u : ℝ) := stefanPulseForcing a g k t (Z z) 0 u * ρ z
  let K (u x : ℝ) := heatForcingKernel k (k - 1 + g u) (t - u) y x
  have ht := hs.trans hst
  have hgI := hg.intervalIntegrable_of_Icc (μ := volume) hst.le
  have hLag (z : ℝ) :
      stefanGaussian k t (y + a t - z) =
        pulseAtBase a k t (Z z) 0 s + ∫ u in s..t, stefanPulseForcing a g k t (Z z) 0 u := by
    have he := stefanGaussian_pulse_eq_heatDuhamel hs.le hst ha hDiff hgI k (Z z)
    simp only [sub_zero] at he
    rw [show y + a t - z = Z z + a t - a 0 by dsimp [Z]; ring, he]
    simp only [pulseAtBase, sub_zero]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le hst.le
    intro u hu
    simpa only [sub_zero] using (stefanPulseForcing_eq_convolution (a := a) (g := g)
      (k := k) (y := Z z) (r := 0) (hs.trans hu.1) hu.2).symm
  have hForce u (hu : u ∈ Ioo s t) :
      (∫ x, K u x * stefanInitialLayer a k μ ρ u x) = ∫ z, F z u ∂μ := by
    have hKM := measurable_heatForcingKernel k (k - 1 + g u) (t - u) y
    have hK := norm_heatForcingKernel_le (sub_pos.mpr hu.2) k (k - 1 + g u) y
    rw [integral_mul_stefanInitialLayer hρM hρ hKM (hs.trans hu.1) hK]
    apply integral_congr_ae
    refine Eventually.of_forall fun z ↦ ?_
    apply congrArg (· * ρ z)
    change (∫ x, K u x * stefanGaussian k u (x + a u - z)) =
      stefanPulseForcing a g k t (Z z) 0 u
    rw [stefanPulseForcing_eq_heatForcingKernel (hs.trans hu.1) hu.2]
    simp only [sub_zero]
    let L (x : ℝ) := heatForcingKernel k (k - 1 + g u) (t - u) (Z z) x *
      stefanGaussian k u (x + a u - a 0)
    change _ = ∫ x, L x
    rw [← integral_add_right_eq_self L (a 0 - z)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x ↦ ?_
    unfold L K heatForcingKernel
    dsimp only
    rw [show Z z - (x + (a 0 - z)) = y - x by dsimp [Z]; ring,
      show x + (a 0 - z) + a u - a 0 = x + a u - z by ring]
  have hInit :
      (∫ x, heatGaussian (t - s) (y - x) * stefanInitialLayer a k μ ρ s x) =
        ∫ z, pulseAtBase a k t (Z z) 0 s * ρ z ∂μ := by
    have hKM : Measurable (fun x : ℝ ↦ heatGaussian (t - s) (y - x)) := by
      unfold heatGaussian
      fun_prop
    rw [integral_mul_stefanInitialLayer hρM hρ hKM hs
      (fun x ↦ heatGaussian_bound (sub_pos.mpr hst) (y - x))]
    apply integral_congr_ae
    refine Eventually.of_forall fun z ↦ ?_
    apply congrArg (· * ρ z)
    simp only [sub_zero, add_sub_assoc, integral_heatGaussian_stefanGaussian (sub_pos.mpr hst) hs,
      pulseAtBase, show t - s + s = t by ring]
    congr 2
    dsimp [Z]
    ring
  have hL₁ : Measurable (fun z ↦ pulseAtBase a k t (Z z) 0 s * ρ z) := by
    dsimp [pulseAtBase, Z]
    unfold heatGaussian
    fun_prop
  have hL₁i : Integrable (fun z ↦ pulseAtBase a k t (Z z) 0 s * ρ z) μ := by
    let B := (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt t)⁻¹
    refine (hρ.norm.const_mul B).mono' hL₁.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    simp only [pulseAtBase, norm_mul, sub_zero, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hk hs.le)))).trans
        (heatGaussian_bound ht _)) (norm_nonneg _)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let B := (|k - 1| + D) * ((Real.sqrt (4 * Real.pi))⁻¹ / t) +
    |k| * ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt t)⁻¹)
  have hB z u (hu : u ∈ Ioc s t) : ‖F z u‖ ≤ B * ‖ρ z‖ := by
    change ‖stefanPulseForcing a g k t (Z z) 0 u * ρ z‖ ≤ _
    unfold stefanPulseForcing
    simp only [sub_zero, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hu₀ := hs.trans hu.1
    refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hk hu₀.le)))).trans ?_) (norm_nonneg _)
    let x := Z z + a u - a 0 + (k - 1) * u
    have hh := norm_heatForcingKernel_le ht k (k - 1 + g u) x 0
    simp only [heatForcingKernel, sub_zero] at hh
    refine hh.trans (add_le_add_left ?_ _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (abs_add_le _ _).trans (add_le_add_right
      (by simpa only [Real.norm_eq_abs] using hD u ⟨hu.1.le, hu.2⟩) _)
  have hFM : Measurable (fun q : ℝ × ℝ ↦ F q.1 q.2) := by
    simp_rw [F, stefanPulseForcing, (hasDerivAt_heatGaussian_space _ _).deriv]
    unfold heatGaussian Z
    fun_prop
  have hFi : Integrable (fun q : ℝ × ℝ ↦ F q.1 q.2) (μ.prod (volume.restrict (Ioc s t))) := by
    have hconst : Integrable (fun _ : ℝ ↦ B) (volume.restrict (Ioc s t)) :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine (hρ.norm.mul_prod hconst).mono' hFM.aestronglyMeasurable ?_
    have hmem : ∀ᵐ q ∂μ.prod (volume.restrict (Ioc s t)), q.2 ∈ Ioc s t :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).mpr
        (Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc)
    exact hmem.mono fun q hq ↦ (hB q.1 q.2 hq).trans_eq (mul_comm _ _)
  have hSwap : (∫ z, (∫ u in s..t, F z u) ∂μ) = ∫ u in s..t, ∫ z, F z u ∂μ := by
    simpa only [intervalIntegral.integral_of_le hst.le] using integral_integral_swap (f := F) hFi
  have hSum : Integrable (fun z ↦ ∫ u in s..t, F z u) μ := by
    simpa only [intervalIntegral.integral_of_le hst.le] using hFi.integral_prod_left
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le]
    have hInt : IntegrableOn (fun u ↦ ∫ z, F z u ∂μ) (Ioc s t) := hFi.integral_prod_right
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mp
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mpr hInt).congr_uIoo ?_
    rw [uIoo_of_le hst.le]
    exact fun u hu ↦ (hForce u hu).symm
  rw [hInit]
  calc
    _ = ∫ z, (pulseAtBase a k t (Z z) 0 s * ρ z + ∫ u in s..t, F z u) ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z ↦ ?_
      change stefanGaussian k t (y + a t - z) * ρ z =
        pulseAtBase a k t (Z z) 0 s * ρ z + ∫ u in s..t, F z u
      rw [hLag z, add_mul, intervalIntegral.integral_mul_const]
    _ = _ := by
      rw [integral_add hL₁i hSum, hSwap]
      congr 1
      exact intervalIntegral.integral_congr_Ioo_of_le hst.le fun u hu ↦ (hForce u hu).symm

end AmericanPut
