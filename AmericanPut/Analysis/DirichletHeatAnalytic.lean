import AmericanPut.Analysis.DirichletHeatOperator
import AmericanPut.Analysis.ImproperAnalytic
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Operator holomorphy of the Dirichlet heat kernel

Dominated convergence in the spatial L¹ norm gives operator continuity.
Scalar evaluation and Morera's theorem give operator holomorphy.
-/

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction Interval Topology

private noncomputable def heatKernel (derivative : Bool) : ℂ → ℝ → ℂ :=
  if derivative then complexHeatGaussianDx else complexHeatGaussian

private theorem continuousOn_uncurry_heatKernel (derivative : Bool) (δ : ℝ) :
    ContinuousOn (Function.uncurry (heatKernel derivative)) (timeSector δ ×ˢ univ) := by
  cases derivative
  · exact continuousOn_uncurry_complexHeatGaussian δ
  · exact continuousOn_uncurry_complexHeatGaussianDx δ

private theorem analyticOnNhd_heatKernel (derivative : Bool) (δ x : ℝ) :
    AnalyticOnNhd ℂ (fun z ↦ heatKernel derivative z x) (timeSector δ) := by
  cases derivative
  · exact analyticOnNhd_complexHeatGaussian δ x
  · exact analyticOnNhd_complexHeatGaussianDx δ x

private theorem integrable_heatKernel (derivative : Bool) {δ : ℝ} {z : ℂ}
    (hz : z ∈ timeSector δ) : Integrable (heatKernel derivative z) := by
  cases derivative
  · exact integrable_complexHeatGaussian hz
  · exact integrable_complexHeatGaussianDx hz

private theorem continuous_heatKernel (derivative : Bool) (z : ℂ) :
    Continuous (heatKernel derivative z) := by
  cases derivative
  · change Continuous (complexHeatGaussian z)
    unfold complexHeatGaussian
    fun_prop
  · change Continuous (complexHeatGaussianDx z)
    unfold complexHeatGaussianDx complexHeatGaussian
    fun_prop

private theorem norm_heatKernel_le_of_domination {g : ℝ → ℝ} {z : ℂ} {x : ℝ}
    (h : ‖complexHeatGaussian z x‖ ≤ g x ∧ ‖complexHeatGaussianDx z x‖ ≤ g x)
    (derivative : Bool) : ‖heatKernel derivative z x‖ ≤ g x := by
  cases derivative
  · exact h.1
  · exact h.2

private theorem tendsto_integral_norm_heatKernel_sub (derivative : Bool) {δ : ℝ}
    {z₀ : ℂ} (hz₀ : z₀ ∈ timeSector δ) :
    Tendsto (fun z ↦ ∫ x : ℝ, ‖heatKernel derivative z x - heatKernel derivative z₀ x‖)
      (𝓝[timeSector δ] z₀) (𝓝 0) := by
  have hn : 0 < ‖z₀‖ := norm_pos_iff.mpr (timeSector_ne_zero hz₀)
  obtain ⟨C, b, hC, hb, hg⟩ := exists_heatKernel_envelope (hn.trans hz₀.2) (half_pos hn)
  let g (x : ℝ) := C * ((1 + |x|) * Real.exp (-b * x ^ 2))
  have hgI : Integrable g := by
    have h₀ := integrable_exp_neg_mul_sq hb
    have h₁ : Integrable (fun x : ℝ ↦ |x| * Real.exp (-b * x ^ 2)) := by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using
        (integrable_mul_exp_neg_mul_sq hb).norm
    convert (h₀.add h₁).const_mul C using 1
    funext x
    simp [g, add_mul]
  have hbound z (hz : z ∈ timeSector δ) (hnz : ‖z₀‖ / 2 ≤ ‖z‖) x :
      ‖heatKernel derivative z x‖ ≤ g x :=
    norm_heatKernel_le_of_domination (hg z hz hnz x) derivative
  have hevent : ∀ᶠ z in 𝓝[timeSector δ] z₀, ‖z₀‖ / 2 ≤ ‖z‖ :=
    (continuous_norm.continuousWithinAt.tendsto.eventually
      (Ici_mem_nhds (half_lt_self hn)))
  have hg0 x : ‖heatKernel derivative z₀ x‖ ≤ g x := hbound z₀ hz₀ (half_lt_self hn).le x
  have hlim : Tendsto (fun z ↦ ∫ x : ℝ, ‖heatKernel derivative z x - heatKernel derivative z₀ x‖)
      (𝓝[timeSector δ] z₀) (𝓝 (∫ _x : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * g x) ?_ ?_
      (hgI.const_mul _) ?_
    · exact Eventually.of_forall fun z ↦ ((continuous_heatKernel derivative z).sub
        (continuous_heatKernel derivative z₀)).norm.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, hevent] with z hz hz'
      exact Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hbound z hz hz' x) (hg0 x))
    · exact Eventually.of_forall fun x ↦ by
        have hc : ContinuousWithinAt (fun z ↦ heatKernel derivative z x) (timeSector δ) z₀ :=
          (analyticOnNhd_heatKernel derivative δ x z₀ hz₀).continuousAt.continuousWithinAt
        have hh : ContinuousWithinAt
            (fun t ↦ ‖heatKernel derivative t x - heatKernel derivative z₀ x‖)
            (timeSector δ) z₀ := (hc.sub continuousWithinAt_const).norm
        simpa only [sub_self, norm_zero] using hh.tendsto
  simpa only [integral_zero] using hlim

private theorem norm_dirichletHeat_sub_le {δ : ℝ} {z w : ℂ}
    (hz : z ∈ timeSector δ) (hw : w ∈ timeSector δ) :
    ‖dirichletHeat z - dirichletHeat w‖ ≤ max
      (2 * ∫ y : ℝ, ‖complexHeatGaussian z y - complexHeatGaussian w y‖)
      (2 * ∫ y : ℝ, ‖complexHeatGaussianDx z y - complexHeatGaussianDx w y‖) := by
  let C₀ := 2 * ∫ y : ℝ, ‖complexHeatGaussian z y - complexHeatGaussian w y‖
  let C₁ := 2 * ∫ y : ℝ, ‖complexHeatGaussianDx z y - complexHeatGaussianDx w y‖
  let C := max C₀ C₁
  have hC₀ : 0 ≤ C₀ := mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  rw [sub_apply]
  change max ‖(dirichletHeat z f).val.1 - (dirichletHeat w f).val.1‖
    ‖(dirichletHeat z f).val.2 - (dirichletHeat w f).val.2‖ ≤ C * ‖f‖
  have hh := mul_nonneg hC (norm_nonneg f)
  apply max_le
  · apply (BoundedContinuousFunction.norm_le hh).2
    intro x
    rw [sub_apply, dirichletHeat_value hz, dirichletHeat_value hw,
      reflectedConvolution_sub_kernel (integrable_complexHeatGaussian hz)
        (integrable_complexHeatGaussian hw)]
    exact (norm_reflectedConvolution_le ((integrable_complexHeatGaussian hz).sub
      (integrable_complexHeatGaussian hw)) f x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f))
  · apply (BoundedContinuousFunction.norm_le hh).2
    intro x
    rw [sub_apply, dirichletHeat_spatialDerivative hz,
      dirichletHeat_spatialDerivative hw, reflectedConvolution_sub_kernel
        (integrable_complexHeatGaussianDx hz) (integrable_complexHeatGaussianDx hw)]
    exact (norm_reflectedConvolution_le ((integrable_complexHeatGaussianDx hz).sub
      (integrable_complexHeatGaussianDx hw)) f x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg f))

set_option maxHeartbeats 800000 in
theorem continuousOn_dirichletHeat (δ : ℝ) : ContinuousOn dirichletHeat (timeSector δ) := by
  intro z hz
  have hh : Tendsto (fun w ↦ ‖dirichletHeat w - dirichletHeat z‖)
      (𝓝[timeSector δ] z) (𝓝 0) := by
    have hK := (tendsto_integral_norm_heatKernel_sub false hz).const_mul (2 : ℝ)
    have hD := (tendsto_integral_norm_heatKernel_sub true hz).const_mul (2 : ℝ)
    have hmax : Tendsto (fun w ↦ max
        (2 * ∫ y : ℝ, ‖complexHeatGaussian w y - complexHeatGaussian z y‖)
        (2 * ∫ y : ℝ, ‖complexHeatGaussianDx w y - complexHeatGaussianDx z y‖))
          (𝓝[timeSector δ] z) (𝓝 0) := by
      simpa only [mul_zero, max_self, heatKernel, Bool.false_eq_true, ite_false, ite_true] using
        hK.max hD
    have hb : ∀ᶠ w in 𝓝[timeSector δ] z,
        ‖dirichletHeat w - dirichletHeat z‖ ≤ max
          (2 * ∫ y : ℝ, ‖complexHeatGaussian w y - complexHeatGaussian z y‖)
          (2 * ∫ y : ℝ, ‖complexHeatGaussianDx w y - complexHeatGaussianDx z y‖) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact norm_dirichletHeat_sub_le hw hz
    exact squeeze_zero' (Eventually.of_forall fun w ↦ norm_nonneg (dirichletHeat w - dirichletHeat z))
      hb hmax
  exact (tendsto_iff_norm_sub_tendsto_zero (f := dirichletHeat) (a := 𝓝[timeSector δ] z)
    (b := dirichletHeat z)).2 hh

private theorem analyticOnNhd_reflectedConvolution_time (derivative : Bool) {δ : ℝ}
    (hδ : 0 < δ) (f : HalfLineForcing) (x : ℝ) :
    AnalyticOnNhd ℂ (fun z ↦ reflectedConvolution (heatKernel derivative z) f x) (timeSector δ) := by
  let F (z : ℂ) (y : ℝ) :=
    (heatKernel derivative z (x - y) - heatKernel derivative z (x + y)) * halfLineExtension f y
  change AnalyticOnNhd ℂ (fun z ↦ ∫ y in Ioi (0 : ℝ), F z y) (timeSector δ)
  have hm₁ : MapsTo (fun p : ℂ × ℝ ↦ (p.1, x - p.2)) (timeSector δ ×ˢ Ici (0 : ℝ))
      (timeSector δ ×ˢ univ) := fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  have hm₂ : MapsTo (fun p : ℂ × ℝ ↦ (p.1, x + p.2)) (timeSector δ ×ˢ Ici (0 : ℝ))
      (timeSector δ ×ˢ univ) := fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  have h₁ : ContinuousOn (fun p : ℂ × ℝ ↦ heatKernel derivative p.1 (x - p.2))
      (timeSector δ ×ˢ Ici (0 : ℝ)) :=
    (continuousOn_uncurry_heatKernel derivative δ).comp (by fun_prop) hm₁
  have h₂ : ContinuousOn (fun p : ℂ × ℝ ↦ heatKernel derivative p.1 (x + p.2))
      (timeSector δ ×ˢ Ici (0 : ℝ)) :=
    (continuousOn_uncurry_heatKernel derivative δ).comp (by fun_prop) hm₂
  refine analyticOnNhd_integral_Ioi_of_local_bound (isOpen_timeSector δ)
    ((h₁.sub h₂).mul ((continuous_halfLineExtension f).comp continuous_snd).continuousOn) ?_ ?_
  · intro y _ z hz
    exact (((analyticOnNhd_heatKernel derivative δ (x - y)) z hz).sub
      ((analyticOnNhd_heatKernel derivative δ (x + y)) z hz)).mul analyticAt_const
  · intro K hKU hK
    by_cases hne : K.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
      have hm : 0 < ‖z₀‖ := norm_pos_iff.mpr (timeSector_ne_zero (hKU hz₀))
      obtain ⟨g, hg, hg0, hge, hKdom⟩ := exists_shifted_heatKernel_majorant hδ hm (abs_nonneg x)
      refine ⟨fun y ↦ (2 * ‖f‖) * g y, (hg.const_mul _).integrableOn, ?_⟩
      intro z hz y _
      have hdom v := hKdom z (hKU hz) (hmin hz) x le_rfl v
      have hleft : ‖heatKernel derivative z (x - y)‖ ≤ g y := by
        cases derivative
        · exact (hdom y).1
        · exact (hdom y).2
      have hright : ‖heatKernel derivative z (x + y)‖ ≤ g y := by
        cases derivative
        · simpa only [heatKernel, Bool.false_eq_true, ite_false, sub_neg_eq_add, hge] using
            (hdom (-y)).1
        · simpa only [heatKernel, ite_true, sub_neg_eq_add, hge] using (hdom (-y)).2
      change ‖(heatKernel derivative z (x - y) - heatKernel derivative z (x + y)) *
        halfLineExtension f y‖ ≤ _
      rw [norm_mul]
      exact (mul_le_mul ((norm_sub_le _ _).trans (add_le_add hleft hright))
        (norm_halfLineExtension_le f y) (norm_nonneg _) (add_nonneg (hg0 _) (hg0 _))).trans_eq (by ring)
    · have he : K = ∅ := not_nonempty_iff_eq_empty.mp hne
      exact ⟨0, integrable_zero _ _ _, fun z hz ↦ False.elim (by simp [he] at hz)⟩

private theorem map_wedgeIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {U : Set ℂ} {z w : ℂ}
    (L : E →L[ℂ] ℂ) (hf : ContinuousOn f U) (hU : Rectangle z w ⊆ U) :
    L (wedgeIntegral z w f) = wedgeIntegral z w (L ∘ f) := by
  have hm₁ : MapsTo (fun x : ℝ ↦ x + z.im * I) [[z.re, w.re]] U := by
    intro x hx
    exact hU (mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩)
  have hm₂ : MapsTo (fun y : ℝ ↦ w.re + y * I) [[z.im, w.im]] U := by
    intro y hy
    exact hU (mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩)
  have h₁ : IntervalIntegrable (fun x : ℝ ↦ f (x + z.im * I)) volume z.re w.re :=
    (hf.comp (by fun_prop) hm₁).intervalIntegrable
  have h₂ : IntervalIntegrable (fun y : ℝ ↦ f (w.re + y * I)) volume z.im w.im :=
    (hf.comp (by fun_prop) hm₂).intervalIntegrable
  simp only [wedgeIntegral, map_add, map_smul, Function.comp_apply]
  rw [L.intervalIntegral_comp_comm h₁, L.intervalIntegral_comp_comm h₂]

private theorem analyticOnNhd_of_separating_evaluations {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : ContinuousOn f U)
    (L : ι → E →L[ℂ] ℂ)
    (hsep : ∀ x y : E, (∀ i, L i x = L i y) → x = y)
    (hL : ∀ i, AnalyticOnNhd ℂ (L i ∘ f) U) :
    AnalyticOnNhd ℂ f U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp ⟨?_, hf⟩
  intro z w hrect
  apply hsep
  intro i
  rw [map_neg, map_wedgeIntegral (L i) hf hrect,
    map_wedgeIntegral (L i) hf (by simpa only [Rectangle, uIcc_comm w.re, uIcc_comm w.im] using hrect)]
  exact (hL i).differentiableOn.isConservativeOn z w hrect

private noncomputable def heatEval (f : HalfLineForcing) (derivative : Bool) (x : ℝ) :
    (HalfLineForcing →L[ℂ] DirichletProfile) →L[ℂ] ℂ :=
  let proj := if derivative then ContinuousLinearMap.snd ℂ (ℝ →ᵇ ℂ) (ℝ →ᵇ ℂ)
    else ContinuousLinearMap.fst ℂ (ℝ →ᵇ ℂ) (ℝ →ᵇ ℂ)
  (BoundedContinuousFunction.evalCLM ℂ x).comp
    (proj.comp (dirichletProfiles.subtypeL.comp (ContinuousLinearMap.apply ℂ DirichletProfile f)))

/-- The reflected heat operator is holomorphic in the operator norm
throughout each open time sector. -/
theorem analyticOnNhd_dirichletHeat (δ : ℝ) :
    AnalyticOnNhd ℂ dirichletHeat (timeSector δ) := by
  rcases le_or_gt δ 0 with hδ | hδ
  · intro z hz
    exact ((norm_nonneg _).not_gt (hz.2.trans_le hδ)).elim
  refine analyticOnNhd_of_separating_evaluations (isOpen_timeSector δ) (continuousOn_dirichletHeat δ)
    (fun p : HalfLineForcing × Bool × ℝ ↦ heatEval p.1 p.2.1 p.2.2) ?_ ?_
  · intro S T he
    apply ContinuousLinearMap.ext
    intro f
    apply Subtype.ext
    apply Prod.ext
    · ext x
      exact he (f, false, x)
    · ext x
      exact he (f, true, x)
  · rintro ⟨f, d, x⟩
    refine (analyticOnNhd_reflectedConvolution_time d hδ f x).congr
      (isOpen_timeSector δ) fun z hz ↦ ?_
    cases d
    · exact (dirichletHeat_value hz f x).symm
    · exact (dirichletHeat_spatialDerivative hz f x).symm

end AmericanPut.Analysis
