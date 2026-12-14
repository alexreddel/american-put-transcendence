import AmericanPut.Analysis.HeatGaussianLaplace

/-! # The Laplace transform of a heat source integral -/

namespace AmericanPut

open MeasureTheory Set

private theorem integrate_dampedHeatFlow_from {s : ℝ} (hs : 0 < s)
    {g : ℝ → ℝ} (hg : Measurable g) (hgi : Integrable g) (v X : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * heatFlow (t - v) g X) (Ioi v) ∧
    (∫ t in Ioi v, Real.exp (-s * t) * heatFlow (t - v) g X) =
      Real.exp (-s * v) * ∫ Y : ℝ,
        (Real.exp (-(Real.sqrt s * |X - Y|)) / (2 * Real.sqrt s)) * g Y := by
  let H (r : ℝ) := Real.exp (-s * r) * heatFlow r g X
  obtain ⟨hi, he⟩ := laplace_heatFlow hs hg hgi X
  have hm : Measurable H := by
    unfold H
    apply Measurable.mul (by fun_prop)
    have hG : Measurable (fun a : ℝ × ℝ ↦ heatGaussian a.1 (X - a.2) * g a.2) := by
      unfold heatGaussian
      fun_prop
    exact hG.stronglyMeasurable.integral_prod_right'.measurable
  let τ : ℝ → ℝ := fun t ↦ t + -v
  have hτ : MeasurePreserving τ volume volume := measurePreserving_add_right volume (-v)
  have hτ' : MeasurableEmbedding τ := measurableEmbedding_addRight (-v)
  have hpre : τ ⁻¹' Ioi (0 : ℝ) = Ioi v := by
    ext t
    change 0 < t + -v ↔ v < t
    constructor <;> intro h <;> linarith
  have hchange := (hτ.integrableOn_comp_preimage hτ' (f := H) (s := Ioi 0)).mpr hi
  rw [hpre] at hchange
  have hmapi := setIntegral_map (μ := volume) (g := τ) (f := H)
    (measurableSet_Ioi (a := (0 : ℝ))) (by rw [hτ.map_eq]; exact hm.aestronglyMeasurable)
    hτ.measurable.aemeasurable
  rw [hτ.map_eq, hpre] at hmapi
  have hid (t : ℝ) : Real.exp (-s * t) * heatFlow (t - v) g X =
      Real.exp (-s * v) * (H ∘ τ) t := by
    dsimp [H, τ]
    rw [← mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    congr 2
    ring
  constructor
  · change Integrable _ (volume.restrict (Ioi v))
    simpa only [hid] using hchange.const_mul (Real.exp (-s * v))
  · simp_rw [hid]
    rw [integral_const_mul]
    exact congrArg (Real.exp (-s * v) * ·) (hmapi.symm.trans he)

/-- Transferring the Laplace integral through the past source in the Gaussian
mild heat equation. -/
theorem laplace_heatFlow_timeIntegral {s : ℝ} (hs : 0 < s) {g : ℝ → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) (hg₀ : ∀ v Y, 0 ≤ g v Y)
    (hgi : ∀ v > 0, Integrable (g v))
    (hmass : IntegrableOn (fun v ↦ Real.exp (-s * v) * ∫ Y, g v Y) (Ioi 0)) (X : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) *
      ∫ v in Ioo (0 : ℝ) t, heatFlow (t - v) (g v) X) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
      ∫ v in Ioo (0 : ℝ) t, heatFlow (t - v) (g v) X) =
      ∫ v in Ioi (0 : ℝ), Real.exp (-s * v) * ∫ Y : ℝ,
        (Real.exp (-(Real.sqrt s * |X - Y|)) / (2 * Real.sqrt s)) * g v Y := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let K (Y : ℝ) := Real.exp (-(Real.sqrt s * |X - Y|)) / (2 * Real.sqrt s)
  let F (v t : ℝ) := (Ioi v).indicator
    (fun t ↦ Real.exp (-s * t) * heatFlow (t - v) (g v) X) t
  have hkernel : Measurable (fun a : ℝ × ℝ ↦ heatFlow (a.2 - a.1) (g a.1) X) := by
    let G := fun a : (ℝ × ℝ) × ℝ ↦
      heatGaussian (a.1.2 - a.1.1) (X - a.2) * g a.1.1 a.2
    have hGauss : Measurable (fun a : (ℝ × ℝ) × ℝ ↦
        heatGaussian (a.1.2 - a.1.1) (X - a.2)) := by
      unfold heatGaussian
      fun_prop
    have hG : Measurable G :=
      hGauss.mul (hg.comp (by fun_prop : Measurable (fun a : (ℝ × ℝ) × ℝ ↦ (a.1.1, a.2))))
    exact hG.stronglyMeasurable.integral_prod_right'.measurable
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun a : ℝ × ℝ ↦ ({a : ℝ × ℝ | a.1 < a.2} : Set (ℝ × ℝ)).indicator
      (fun a ↦ Real.exp (-s * a.2) * heatFlow (a.2 - a.1) (g a.1) X) a)
    exact ((by fun_prop : Measurable (fun a : ℝ × ℝ ↦ Real.exp (-s * a.2))).mul hkernel).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  have hslice (v : ℝ) (hv : 0 < v) : Integrable (F v) ν ∧
      (∫ t, F v t ∂ν) = Real.exp (-s * v) * ∫ Y, K Y * g v Y := by
    have hgm : Measurable (g v) := hg.comp (by fun_prop : Measurable (fun Y : ℝ ↦ (v, Y)))
    obtain ⟨hi, he⟩ := integrate_dampedHeatFlow_from hs hgm (hgi v hv) v X
    have hsub : Ioi v ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hv.le
    constructor
    · dsimp only [F, ν]
      rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict_of_subset hsub]
      exact hi
    · dsimp only [F, ν]
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset hsub]
      exact he
  have hF₀ (v t : ℝ) : 0 ≤ F v t := by
    apply indicator_nonneg
    intro r _
    exact mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun Y ↦
      mul_nonneg (heatGaussian_nonneg _ _) (hg₀ v Y))
  have hK₀ (Y : ℝ) : 0 ≤ K Y := by dsimp [K]; positivity
  have hK (Y : ℝ) : K Y ≤ (2 * Real.sqrt s)⁻¹ := by
    rw [← one_div]
    exact (div_le_div_iff_of_pos_right (by positivity)).mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hKi (v : ℝ) (hv : 0 < v) : Integrable (fun Y ↦ K Y * g v Y) := by
    apply ((hgi v hv).const_mul ((2 * Real.sqrt s)⁻¹)).mono'
    · have hKm : Measurable K := by unfold K; fun_prop
      have hgv : Measurable (g v) := hg.comp (by fun_prop : Measurable (fun Y : ℝ ↦ (v, Y)))
      exact (hKm.mul hgv).aestronglyMeasurable
    · filter_upwards with Y
      rw [Real.norm_of_nonneg (mul_nonneg (hK₀ Y) (hg₀ v Y))]
      exact mul_le_mul_of_nonneg_right (hK Y) (hg₀ v Y)
  have hprod : Integrable (Function.uncurry F) (ν.prod ν) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with v hv
      exact (hslice v hv).1
    · apply (hmass.const_mul ((2 * Real.sqrt s)⁻¹)).mono'
      · exact hF.norm.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with v hv
        change ‖∫ t, ‖F v t‖ ∂ν‖ ≤ _
        simp_rw [Real.norm_of_nonneg (hF₀ _ _)]
        rw [Real.norm_of_nonneg (integral_nonneg (hF₀ v)), (hslice v hv).2,
          mul_left_comm ((2 * Real.sqrt s)⁻¹), ← integral_const_mul ((2 * Real.sqrt s)⁻¹) (g v)]
        exact mul_le_mul_of_nonneg_left (integral_mono (hKi v hv)
          ((hgi v hv).const_mul _) (fun Y ↦ mul_le_mul_of_nonneg_right (hK Y) (hg₀ v Y)))
          (Real.exp_nonneg _)
  have he (t : ℝ) : (∫ v, F v t ∂ν) =
      Real.exp (-s * t) * ∫ v in Ioo (0 : ℝ) t, heatFlow (t - v) (g v) X := by
    let φ : ℝ → ℝ := fun v ↦ Real.exp (-s * t) * heatFlow (t - v) (g v) X
    have h : (fun v ↦ F v t) = (Iio t).indicator φ := by
      funext v
      by_cases hv : v < t <;> simp [F, φ, hv]
    rw [h, integral_indicator measurableSet_Iio]
    dsimp only [ν]
    rw [Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, integral_const_mul]
  constructor
  · change Integrable _ ν
    simpa only [Function.uncurry, he] using hprod.integral_prod_right
  · simp_rw [← he]
    rw [← integral_integral_swap hprod]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with v hv
    exact (hslice v hv).2

end AmericanPut
