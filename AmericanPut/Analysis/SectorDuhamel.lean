import AmericanPut.Analysis.SectorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Complex-time Duhamel integration

An operator with a square-root singularity gives a holomorphic Duhamel
map bounded by a constant times the square root of the sector radius.
-/

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory Metric Set
open scoped Topology

set_option maxHeartbeats 600000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private noncomputable def duhamelWeight (q : ℝ) : ℝ := (1 - q) ^ (-((1 : ℝ) / 2))

private theorem integrable_duhamelWeight :
    IntegrableOn duhamelWeight (Ioo (0 : ℝ) 1) := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
    (r := -((1 : ℝ) / 2)) (by norm_num)
  have h' : IntervalIntegrable duhamelWeight volume 0 1 := by
    unfold duhamelWeight
    simpa only [sub_self, sub_zero] using (h.comp_sub_left (1 : ℝ)).symm
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h').mono_set
    Ioo_subset_Ioc_self

private theorem integral_duhamelWeight :
    (∫ q in Ioo (0 : ℝ) 1, duhamelWeight q) = 2 := by
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  unfold duhamelWeight
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-((1 : ℝ) / 2))) 1, sub_self, sub_zero,
    integral_rpow (Or.inl (by norm_num))]
  norm_num [Real.zero_rpow]

/-- A punctured sector with opening angle `π / 2` about positive real time. -/
def timeSector (δ : ℝ) : Set ℂ := {z | |z.im| < z.re ∧ ‖z‖ < δ}

theorem isOpen_timeSector (δ : ℝ) : IsOpen (timeSector δ) :=
  (isOpen_lt continuous_im.abs continuous_re).inter (isOpen_lt continuous_norm continuous_const)

private theorem real_mul_mem_timeSector {δ : ℝ} {z : ℂ} (hz : z ∈ timeSector δ)
    {q : ℝ} (hq : q ∈ Ioc 0 1) : (q : ℂ) * z ∈ timeSector δ := by
  change |z.im| < z.re ∧ ‖z‖ < δ at hz
  change |((q : ℂ) * z).im| < ((q : ℂ) * z).re ∧ ‖(q : ℂ) * z‖ < δ
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_zero,
    abs_mul, abs_of_pos hq.1, norm_mul, norm_real, Real.norm_eq_abs]
  exact ⟨mul_lt_mul_of_pos_left hz.1 hq.1,
    (mul_le_mul_of_nonneg_right hq.2 (norm_nonneg _)).trans_lt (by simpa using hz.2)⟩

/-- Duhamel integration along the ray segment, with endpoints of measure zero. -/
noncomputable def sectorDuhamel {X : Type*} (S : ℂ → F →L[ℂ] E) (N : X → F)
    (w : ℂ → X) (z : ℂ) : E :=
  ∫ q in Ioo (0 : ℝ) 1, z • S ((1 - (q : ℂ)) * z) (N (w ((q : ℂ) * z)))

omit [CompleteSpace E] in
private theorem duhamel_integrand_continuousOn {X : Type*} [TopologicalSpace X]
    {δ : ℝ} {S : ℂ → F →L[ℂ] E} {N : X → F} {w : ℂ → X} (hS : ContinuousOn S (timeSector δ)) (hN : Continuous N)
    (hw : ContinuousOn w (timeSector δ)) :
    ContinuousOn (fun p : ℂ × ℝ ↦ p.1 • S ((1 - (p.2 : ℂ)) * p.1) (N (w ((p.2 : ℂ) * p.1))))
      (timeSector δ ×ˢ Ioo (0 : ℝ) 1) := by
  have hmaps₁ : MapsTo (fun p : ℂ × ℝ ↦ (1 - (p.2 : ℂ)) * p.1)
      (timeSector δ ×ˢ Ioo (0 : ℝ) 1) (timeSector δ) := by
    intro p hp
    simpa only [ofReal_sub, ofReal_one] using real_mul_mem_timeSector hp.1
      (q := 1 - p.2) ⟨sub_pos.mpr hp.2.2, sub_le_self _ hp.2.1.le⟩
  have hmaps₂ : MapsTo (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1)
      (timeSector δ ×ˢ Ioo (0 : ℝ) 1) (timeSector δ) :=
    fun p hp ↦ real_mul_mem_timeSector hp.1 (q := p.2) ⟨hp.2.1, hp.2.2.le⟩
  have h₁ := hS.comp (by fun_prop) hmaps₁
  have h₂ := hN.comp_continuousOn (hw.comp (by fun_prop) hmaps₂)
  exact continuous_fst.continuousOn.smul (h₁.clm_apply h₂)

omit [CompleteSpace E] in
private theorem duhamel_scaled_op_le {δ C : ℝ} {S : ℂ → F →L[ℂ] E}
    (hC : 0 ≤ C)
    (hK : ∀ z ∈ timeSector δ, ‖S z‖ * Real.sqrt ‖z‖ ≤ C)
    {z : ℂ} (hz : z ∈ timeSector δ) {q : ℝ} (hq : q ∈ Ioo 0 1) :
    ‖z‖ * ‖S ((1 - (q : ℂ)) * z)‖ ≤ C * Real.sqrt δ * duhamelWeight q := by
  have hq' : 0 < 1 - q := sub_pos.mpr hq.2
  have hz' : ‖z‖ < δ := hz.2
  have hscale : (1 - (q : ℂ)) * z ∈ timeSector δ := by
    simpa only [ofReal_sub, ofReal_one] using real_mul_mem_timeSector hz
      (q := 1 - q) ⟨hq', sub_le_self _ hq.1.le⟩
  have he : ‖(1 - (q : ℂ)) * z‖ = (1 - q) * ‖z‖ := by
    rw [← ofReal_one, ← ofReal_sub, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hq']
  have hw : duhamelWeight q = (Real.sqrt (1 - q))⁻¹ := by
    rw [duhamelWeight, Real.rpow_neg hq'.le, Real.sqrt_eq_rpow]
  have hscaled := hK _ hscale
  rw [he, Real.sqrt_mul hq'.le] at hscaled
  calc
    _ = (‖S ((1 - (q : ℂ)) * z)‖ * (Real.sqrt (1 - q) * Real.sqrt ‖z‖)) *
        Real.sqrt ‖z‖ * duhamelWeight q := by
      rw [hw]
      field_simp [(Real.sqrt_pos.2 hq').ne']
      ring_nf
      rw [Real.sq_sqrt (norm_nonneg z)]
      ring
    _ ≤ C * Real.sqrt δ * duhamelWeight q :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hscaled (Real.sqrt_le_sqrt hz'.le) (Real.sqrt_nonneg _) hC)
        (by rw [hw]; positivity)

omit [CompleteSpace E] in
private theorem duhamel_norm_bound {δ C M : ℝ} {S : ℂ → F →L[ℂ] E}
    {G : ℂ → F} {z : ℂ} (hz : z ∈ timeSector δ) {q : ℝ} (hq : q ∈ Ioo 0 1)
    (hC : 0 ≤ C) (hK : ∀ z ∈ timeSector δ, ‖S z‖ * Real.sqrt ‖z‖ ≤ C)
    (hw : ∀ y ∈ timeSector δ, ‖G y‖ ≤ M) :
    ‖z • S ((1 - (q : ℂ)) * z) (G ((q : ℂ) * z))‖ ≤
      (C * Real.sqrt δ * M) * duhamelWeight q := by
  have hp := hw _ (real_mul_mem_timeSector hz ⟨hq.1, hq.2.le⟩)
  have hS := duhamel_scaled_op_le hC hK hz hq
  rw [norm_smul]
  calc
    _ ≤ ‖z‖ * (‖S ((1 - (q : ℂ)) * z)‖ * ‖G ((q : ℂ) * z)‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ (C * Real.sqrt δ * duhamelWeight q) * M := by
      rw [← mul_assoc]
      exact mul_le_mul hS hp (norm_nonneg _)
        ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hS)
    _ = _ := by ring

/-- A Banach-valued holomorphic Duhamel term, allowing a square-root
singularity of the operator at the terminal endpoint. -/
theorem analyticOnNhd_sectorDuhamel {δ C M : ℝ} {S : ℂ → F →L[ℂ] E} {N : E → F}
    {w : ℂ → E} (hS : AnalyticOnNhd ℂ S (timeSector δ)) (hN : AnalyticOnNhd ℂ N univ)
    (hw : AnalyticOnNhd ℂ w (timeSector δ))
    (hC : 0 ≤ C) (hK : ∀ z ∈ timeSector δ, ‖S z‖ * Real.sqrt ‖z‖ ≤ C)
    (hM : ∀ y ∈ timeSector δ, ‖N (w y)‖ ≤ M) :
    AnalyticOnNhd ℂ (sectorDuhamel S N w) (timeSector δ) := by
  unfold sectorDuhamel
  apply analyticOnNhd_integral_unit_of_local_bound
    (F := fun (y : ℂ) (q : ℝ) ↦ y • S ((1 - (q : ℂ)) * y) (N (w ((q : ℂ) * y))))
    (isOpen_timeSector δ)
    (duhamel_integrand_continuousOn hS.continuousOn
      (continuousOn_univ.mp hN.continuousOn) hw.continuousOn)
  · intro q hq z hz
    let v₁ : ℂ → ℂ := fun x ↦ (1 - (q : ℂ)) * x
    let v₂ : ℂ → ℂ := fun x ↦ (q : ℂ) * x
    have hv₁ : v₁ z ∈ timeSector δ := by
      simpa only [v₁, ofReal_sub, ofReal_one] using real_mul_mem_timeSector hz
        (q := 1 - q) ⟨sub_pos.mpr hq.2, sub_le_self _ hq.1.le⟩
    have hv₂ : v₂ z ∈ timeSector δ := real_mul_mem_timeSector hz ⟨hq.1, hq.2.le⟩
    have hA : AnalyticAt ℂ (S ∘ v₁) z := (hS _ hv₁).comp (by unfold v₁; fun_prop)
    have hB : AnalyticAt ℂ (N ∘ w ∘ v₂) z :=
      (hN _ (mem_univ _)).comp ((hw _ hv₂).comp (by unfold v₂; fun_prop))
    have h := (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := F) (F := E)).toContinuousLinearMap
      |>.analyticAt_bilinear (S (v₁ z), N (w (v₂ z)))
    exact analyticAt_id.smul (h.comp₂ hA hB)
  · intro K hKU _
    exact ⟨_, integrable_duhamelWeight.const_mul (C * Real.sqrt δ * M),
      fun z hz q hq ↦ duhamel_norm_bound (hKU hz) hq hC hK hM⟩

omit [CompleteSpace E] in
/-- The segment integrand is integrable under an inverse square-root
operator bound and a bound on the forcing. -/
theorem integrable_sectorDuhamel {X : Type*} [TopologicalSpace X]
    {δ C M : ℝ} {S : ℂ → F →L[ℂ] E} {N : X → F} {w : ℂ → X} (hS : ContinuousOn S (timeSector δ)) (hN : Continuous N)
    (hw : ContinuousOn w (timeSector δ))
    (hC : 0 ≤ C) (hK : ∀ z ∈ timeSector δ, ‖S z‖ * Real.sqrt ‖z‖ ≤ C)
    (hM : ∀ y ∈ timeSector δ, ‖N (w y)‖ ≤ M)
    {z : ℂ} (hz : z ∈ timeSector δ) :
    IntegrableOn (fun q : ℝ ↦ z • S ((1 - (q : ℂ)) * z) (N (w ((q : ℂ) * z))))
      (Ioo (0 : ℝ) 1) := by
  apply (integrable_duhamelWeight.const_mul (C * Real.sqrt δ * M)).mono'
  · exact (ContinuousOn.uncurry_left
      (f := fun (y : ℂ) (q : ℝ) ↦ y • S ((1 - (q : ℂ)) * y) (N (w ((q : ℂ) * y))))
      z hz (duhamel_integrand_continuousOn hS hN hw)).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    exact duhamel_norm_bound hz hq hC hK hM

omit [CompleteSpace E] in
/-- Norm control for the segment integration step. -/
theorem norm_sectorDuhamel_le {δ C M : ℝ} {S : ℂ → F →L[ℂ] E} {N : E → F} {w : ℂ → E}
    (hC : 0 ≤ C) (hK : ∀ z ∈ timeSector δ, ‖S z‖ * Real.sqrt ‖z‖ ≤ C)
    (hM : ∀ y ∈ timeSector δ, ‖N (w y)‖ ≤ M) {z : ℂ} (hz : z ∈ timeSector δ) :
    ‖sectorDuhamel S N w z‖ ≤ 2 * C * Real.sqrt δ * M := by
  unfold sectorDuhamel
  calc
    _ ≤ ∫ q in Ioo (0 : ℝ) 1, (C * Real.sqrt δ * M) * duhamelWeight q := by
      apply norm_integral_le_of_norm_le (integrable_duhamelWeight.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      exact duhamel_norm_bound hz hq hC hK hM
    _ = _ := by rw [integral_const_mul, integral_duhamelWeight]; ring

omit [CompleteSpace E] in
/-- A uniform difference estimate makes the Picard map a contraction on
a sufficiently short sector. -/
theorem norm_sectorDuhamel_sub_le {δ C M₁ M₂ d : ℝ} {S : ℂ → F →L[ℂ] E} {N : E → F}
    {w₁ w₂ : ℂ → E} (hS : ContinuousOn S (timeSector δ)) (hN : Continuous N)
    (hw₁ : ContinuousOn w₁ (timeSector δ)) (hw₂ : ContinuousOn w₂ (timeSector δ))
    (hC : 0 ≤ C) (hK : ∀ z ∈ timeSector δ, ‖S z‖ * Real.sqrt ‖z‖ ≤ C)
    (h₁ : ∀ y ∈ timeSector δ, ‖N (w₁ y)‖ ≤ M₁) (h₂ : ∀ y ∈ timeSector δ, ‖N (w₂ y)‖ ≤ M₂)
    (hd : ∀ y ∈ timeSector δ, ‖N (w₁ y) - N (w₂ y)‖ ≤ d)
    {z : ℂ} (hz : z ∈ timeSector δ) :
    ‖sectorDuhamel S N w₁ z - sectorDuhamel S N w₂ z‖ ≤ 2 * C * Real.sqrt δ * d := by
  unfold sectorDuhamel
  rw [← integral_sub (integrable_sectorDuhamel hS hN hw₁ hC hK h₁ hz)
    (integrable_sectorDuhamel hS hN hw₂ hC hK h₂ hz)]
  simp only [← smul_sub, ← map_sub]
  calc
    _ ≤ ∫ q in Ioo (0 : ℝ) 1, (C * Real.sqrt δ * d) * duhamelWeight q := by
      apply norm_integral_le_of_norm_le (integrable_duhamelWeight.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      exact duhamel_norm_bound hz hq hC hK hd
    _ = _ := by rw [integral_const_mul, integral_duhamelWeight]; ring

end AmericanPut.Analysis
