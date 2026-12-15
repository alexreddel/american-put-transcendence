import AmericanPut.Analysis.HeatGaussianTail
import AmericanPut.Dividends.MildHeatBalance

/-! # The positive-part moment of the heat flow -/

namespace AmericanPut.Dividends

open Filter Function MeasureTheory Set
open scoped Topology

private theorem integrable_heatGaussian_displacement {t : ℝ} (ht : 0 < t) (x c : ℝ) :
    Integrable (fun y ↦ (y - c) * heatGaussian t (y - x)) := by
  let P (y : ℝ) := Real.exp (1 * y) * heatGaussian t (y - x) +
    Real.exp (-1 * y) * heatGaussian t (y - x) + |c| * heatGaussian t (y - x)
  have hP : Integrable P := ((integrable_exp_mul_heatGaussian ht 1 x).add
    (integrable_exp_mul_heatGaussian ht (-1) x)).add
      (by simpa using (integrable_exp_mul_heatGaussian ht 0 x).const_mul |c|)
  apply hP.mono' (by unfold heatGaussian; fun_prop)
  filter_upwards with y
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (heatGaussian_nonneg _ _)]
  dsimp [P]
  rw [one_mul, neg_one_mul, ← add_mul, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (heatGaussian_nonneg _ _)
  refine (abs_sub y c).trans ?_
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    linarith [Real.add_one_le_exp y, Real.exp_nonneg (-y)]
  · rw [abs_of_neg hy]
    linarith [Real.add_one_le_exp (-y), Real.exp_nonneg y]

private theorem integral_heatGaussian_displacement_Ioi {t : ℝ} (ht : 0 < t) (x c : ℝ) :
    (∫ y in Ioi c, (y - x) * heatGaussian t (y - x)) = 2 * t * heatGaussian t (c - x) := by
  let P (y : ℝ) := -(2 * t) * heatGaussian t (y - x)
  have hP (y : ℝ) : HasDerivAt P ((y - x) * heatGaussian t (y - x)) y := by
    have h := ((hasDerivAt_heatGaussian_space t (y - x)).comp y ((hasDerivAt_id y).sub_const x)).const_mul
      (-(2 * t))
    convert h using 1
    · rfl
    · rw [mul_one]
      field_simp [ht.ne']
  have hs : Tendsto (fun y : ℝ ↦ y - x) atTop atTop := tendsto_atTop_add_const_right _ (-x) tendsto_id
  have hq : Tendsto (fun y : ℝ ↦ (y - x) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hs
  have he : Tendsto (fun y : ℝ ↦ -(y - x) ^ 2 / (4 * t)) atTop atBot := by
    have hn : -(4 * t)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (by positivity))
    simpa only [Function.comp_apply, div_eq_mul_inv, neg_mul, mul_neg, mul_comm] using
      hq.const_mul_atTop_of_neg hn
  have hlim : Tendsto P atTop (𝓝 0) := by
    unfold P heatGaussian
    have h := ((Real.tendsto_exp_atBot.comp he).const_mul ((Real.sqrt (4 * Real.pi * t))⁻¹)).const_mul (-(2 * t))
    change Tendsto (fun y : ℝ ↦ -(2 * t) * ((Real.sqrt (4 * Real.pi * t))⁻¹ *
      Real.exp (-(y - x) ^ 2 / (4 * t)))) atTop (𝓝 _) at h
    simpa only [mul_zero] using h
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ ↦ hP y)
    (integrable_heatGaussian_displacement ht x x).integrableOn hlim]
  simp [P]

private theorem div_sqrt_heatScale {t : ℝ} (ht : 0 < t) :
    (2 * t) / Real.sqrt (4 * Real.pi * t) = Real.sqrt t / Real.sqrt Real.pi := by
  have hπ := Real.pi_pos
  have hprod : Real.sqrt (4 * Real.pi * t) = 2 * Real.sqrt Real.pi * Real.sqrt t := by
    have h4 : Real.sqrt (4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi), Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
    rw [h4]
  rw [hprod]
  field_simp [(Real.sqrt_pos.2 ht).ne', (Real.sqrt_pos.2 hπ).ne']
  rw [Real.sq_sqrt ht.le]

private theorem tendsto_two_mul_heatGaussian_zero (x : ℝ) :
    Tendsto (fun t : ℝ ↦ 2 * t * heatGaussian t x) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_sqrt.continuousAt.div_const (Real.sqrt Real.pi)).tendsto (x := (0 : ℝ))
  apply squeeze_zero_norm' _ (by simpa using h.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (by have : 0 ≤ t := le_of_lt ht; positivity) (heatGaussian_nonneg _ _))]
  unfold heatGaussian
  rw [← mul_assoc, ← div_eq_mul_inv, div_sqrt_heatScale ht]
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by have : 0 ≤ t := le_of_lt ht; positivity))

private theorem intervalIntegrable_heatGaussian_time (x : ℝ) {T : ℝ} (hT : 0 < T) :
    IntervalIntegrable (fun t ↦ heatGaussian t x) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ)) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)))
  refine (hpow.const_mul (Real.sqrt (4 * Real.pi))⁻¹).mono' (by unfold heatGaussian; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (heatGaussian_nonneg _ _)]
  unfold heatGaussian
  rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi), mul_inv, Real.sqrt_eq_rpow t,
    ← Real.rpow_neg ht.1.le]
  have ht₀ : 0 ≤ t := ht.1.le
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by have : 0 ≤ t := ht.1.le; positivity))

/-- Evolving the positive-part payoff adds the integrated Gaussian kernel
at its kink. -/
theorem integral_heatGaussian_hinge {T : ℝ} (hT : 0 < T) (x c : ℝ) :
    (∫ y in Ioi c, (y - c) * heatGaussian T (y - x)) =
      max (x - c) 0 + ∫ s in (0 : ℝ)..T, heatGaussian s (x - c) := by
  let F (t : ℝ) := (x - c) * heatGaussianTail 0 c t x + 2 * t * heatGaussian t (x - c)
  have hspace : (∫ y in Ioi c, (y - c) * heatGaussian T (y - x)) = F T := by
    have htail :
        (∫ y in Ioi c, heatGaussian T (y - x)) = heatGaussianTail 0 c T x := by
      rw [← integral_Ici_eq_integral_Ioi, heatGaussianTail_eq_integral hT]
      simp only [zero_mul, Real.exp_zero, one_mul, ← heatGaussian_neg T (x - _), neg_sub]
    have hpoint (y : ℝ) :
        (y - c) * heatGaussian T (y - x) = (y - x) * heatGaussian T (y - x) +
          (x - c) * heatGaussian T (y - x) := by ring
    simp_rw [hpoint]
    have hi : Integrable (fun y ↦ heatGaussian T (y - x)) := by
      simpa using integrable_exp_mul_heatGaussian hT 0 x
    rw [integral_add (integrable_heatGaussian_displacement hT x x).integrableOn
      (hi.const_mul (x - c)).integrableOn, integral_const_mul,
      integral_heatGaussian_displacement_Ioi hT, htail, ← neg_sub x c, heatGaussian_neg]
    exact add_comm _ _
  have hF (t : ℝ) (ht : 0 < t) : HasDerivAt F (heatGaussian t (x - c)) t := by
    have htail := (hasDerivAt_heatGaussianTail_time ht 0 c x).const_mul (x - c)
    have hga := ((hasDerivAt_id t).const_mul 2).mul (hasDerivAt_heatGaussian_time ht (x - c))
    refine (htail.add hga).congr_deriv ?_
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_add, zero_sub, Real.exp_zero,
      one_mul, mul_one, id_eq]
    field_simp [ht.ne']
    ring
  have h0 : Tendsto F (𝓝[>] 0) (𝓝 (max (x - c) 0)) := by
    rcases lt_trichotomy x c with hlt | he | hgt
    · simpa only [F, max_eq_right (sub_nonpos.mpr hlt.le), mul_zero, add_zero] using
        ((tendsto_heatGaussianTail_of_lt 0 hlt).const_mul (x - c)).add (tendsto_two_mul_heatGaussian_zero (x - c))
    · subst x
      simpa only [F, sub_self, zero_mul, zero_add, max_self] using tendsto_two_mul_heatGaussian_zero (0 : ℝ)
    · simpa only [F, max_eq_left (sub_nonneg.mpr hgt.le), zero_mul, Real.exp_zero, mul_one, add_zero] using
        ((tendsto_heatGaussianTail_of_gt 0 hgt).const_mul (x - c)).add (tendsto_two_mul_heatGaussian_zero (x - c))
  have hFTC : (∫ s in (0 : ℝ)..T, heatGaussian s (x - c)) = F T - max (x - c) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT
      (fun s hs ↦ hF s hs.1) (intervalIntegrable_heatGaussian_time (x - c) hT) h0
      ((hF T hT).continuousAt.continuousWithinAt.tendsto)
  rw [hspace, hFTC]
  ring

private theorem heatGaussian_le_at_zero {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatGaussian t x ≤ heatGaussian t 0 := by
  unfold heatGaussian
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

set_option maxHeartbeats 450000 in
private theorem integral_heatGaussian_time_le {a T : ℝ} (ha : 0 < a) (haT : a ≤ T) (x : ℝ) :
    (∫ r in (0 : ℝ)..a, heatGaussian r x) ≤ ∫ r in (0 : ℝ)..T, heatGaussian r 0 := by
  have hi (y : ℝ) (a : ℝ) (ha : 0 < a) : IntegrableOn (fun t ↦ heatGaussian t y) (Ioc 0 a) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp (intervalIntegrable_heatGaussian_time y ha)
  rw [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le (ha.trans_le haT).le]
  refine (setIntegral_mono_on (hi x a ha) (hi 0 a ha) measurableSet_Ioc
    (fun r hr ↦ heatGaussian_le_at_zero hr.1 x)).trans ?_
  have hnonneg : ∀ᵐ r ∂(volume.restrict (Ioc 0 T)), 0 ≤ heatGaussian r 0 :=
    ae_of_all _ (fun r ↦ heatGaussian_nonneg r 0)
  have hsub : Ioc (0 : ℝ) a ⊆ Ioc 0 T := Ioc_subset_Ioc_right haT
  exact setIntegral_mono_set (hi 0 T (ha.trans_le haT)) hnonneg (Filter.Eventually.of_forall hsub)

private theorem integrate_heatFlow_hinge {g : ℝ → ℝ} (hgm : Measurable g) (hg : Integrable g)
    (hg₀ : ∀ y, 0 ≤ g y) (c : ℝ) (hg₁ : Integrable (fun y ↦ max (y - c) 0 * g y))
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun y ↦ max (y - c) 0 * heatFlow a g y) ∧
    (∫ y, max (y - c) 0 * heatFlow a g y) = ∫ x,
      (max (x - c) 0 + ∫ r in (0 : ℝ)..a, heatGaussian r (x - c)) * g x := by
  let F (x y : ℝ) := g x * (max (y - c) 0 * heatGaussian a (y - x))
  have hF : Measurable (uncurry F) :=
    (hgm.comp measurable_fst).mul (by unfold heatGaussian; fun_prop :
      Measurable (fun p : ℝ × ℝ ↦ max (p.2 - c) 0 * heatGaussian a (p.2 - p.1)))
  have hpos (x y : ℝ) : 0 ≤ F x y :=
    mul_nonneg (hg₀ x) (mul_nonneg (le_max_right _ _) (heatGaussian_nonneg _ _))
  have hpoint (x y : ℝ) : max (y - c) 0 * heatGaussian a (y - x) =
      (Ioi c).indicator (fun y ↦ (y - c) * heatGaussian a (y - x)) y := by
    by_cases hy : c < y
    · rw [max_eq_left (sub_nonneg.mpr hy.le), indicator_of_mem hy]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hy)), indicator_of_notMem hy, zero_mul]
  have hs (x : ℝ) : Integrable (F x) := by
    simp_rw [F, hpoint]
    exact (((integrable_heatGaussian_displacement ha x c).indicator measurableSet_Ioi)).const_mul _
  have he (x : ℝ) : (∫ y, F x y) =
      (max (x - c) 0 + ∫ r in (0 : ℝ)..a, heatGaussian r (x - c)) * g x := by
    simp_rw [F, hpoint, integral_const_mul, integral_indicator measurableSet_Ioi, integral_heatGaussian_hinge ha]
    exact mul_comm _ _
  have hprod : Integrable (uncurry F) (volume.prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall hs, ?_⟩
    let C := ∫ r in (0 : ℝ)..a, heatGaussian r 0
    apply (hg₁.add (hg.const_mul C)).mono'
    · exact hF.norm.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable
    · filter_upwards with x
      change ‖∫ y, ‖F x y‖‖ ≤ max (x - c) 0 * g x + C * g x
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
      simp_rw [Real.norm_of_nonneg (hpos x _)]
      rw [he, add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (integral_heatGaussian_time_le ha le_rfl _) (hg₀ x))
  have hf (y : ℝ) : (∫ x, F x y) = max (y - c) 0 * heatFlow a g y := by
    rw [heatFlow, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x ↦ by dsimp [F]; ring)
  constructor
  · simpa only [uncurry, hf] using hprod.integral_prod_right
  · simp_rw [← hf, ← he]
    exact (integral_integral_swap hprod).symm


private theorem integral_timeKernel_heatFlow {g : ℝ → ℝ} (hgm : Measurable g) (hg : Integrable g)
    (hg₀ : ∀ y, 0 ≤ g y) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun y ↦ (∫ r in (0 : ℝ)..a, heatGaussian r (y - c)) * g y) ∧
    (∫ y, (∫ r in (0 : ℝ)..a, heatGaussian r (y - c)) * g y) =
      ∫ r in (0 : ℝ)..a, heatFlow r g c := by
  let μ := volume.restrict (Ioc (0 : ℝ) a)
  let F (r y : ℝ) := heatGaussian r (y - c) * g y
  have hF : Measurable (uncurry F) :=
    (by unfold heatGaussian; fun_prop : Measurable (fun a : ℝ × ℝ ↦ heatGaussian a.1 (a.2 - c))).mul
      (hgm.comp measurable_snd)
  have hle {r : ℝ} (hr : 0 < r) (y : ℝ) : ‖F r y‖ ≤ heatGaussian r 0 * g y := by
    rw [Real.norm_of_nonneg (mul_nonneg (heatGaussian_nonneg _ _) (hg₀ y))]
    exact mul_le_mul_of_nonneg_right (heatGaussian_le_at_zero hr _) (hg₀ y)
  have hs (r : ℝ) (hr : 0 < r) : Integrable (F r) := by
    refine (hg.const_mul (heatGaussian r 0)).mono' ?_ (Filter.Eventually.of_forall (hle hr))
    exact ((by unfold heatGaussian; fun_prop : Measurable (fun y : ℝ ↦ heatGaussian r (y - c))).mul
      hgm).aestronglyMeasurable
  have hI : Integrable (fun r ↦ heatGaussian r 0) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp (intervalIntegrable_heatGaussian_time 0 ha)
  have hprod : Integrable (uncurry F) (μ.prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
      exact hs r hr.1
    · refine (hI.mul_const (∫ y, g y)).mono' hF.norm.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _)), ← integral_const_mul]
      exact integral_mono (hs r hr.1).norm (hg.const_mul _) (hle hr.1)
  refine ⟨?_, ?_⟩
  · apply hprod.integral_prod_right.congr
    exact Filter.Eventually.of_forall fun y ↦ by
      change (∫ r, heatGaussian r (y - c) * g y ∂μ) =
        (∫ r in (0 : ℝ)..a, heatGaussian r (y - c)) * g y
      rw [integral_mul_const, intervalIntegral.integral_of_le ha.le]
  rw [intervalIntegral.integral_of_le ha.le]
  simp_rw [intervalIntegral.integral_of_le ha.le, ← integral_mul_const]
  change (∫ y, ∫ r, F r y ∂μ) = _
  rw [← integral_integral_swap hprod]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  unfold F heatFlow
  simp_rw [← heatGaussian_neg r (c - _), neg_sub]


theorem heatFlow_nonneg_of_nonneg {g : ℝ → ℝ} (hg : ∀ y, 0 ≤ g y) (a c : ℝ) :
    0 ≤ heatFlow a g c :=
  integral_nonneg (fun y ↦ mul_nonneg (heatGaussian_nonneg _ _) (hg y))

theorem heatFlow_le_of_le_const {g : ℝ → ℝ} (hgm : Measurable g) {C a : ℝ}
    (ha : 0 < a) (hg₀ : ∀ y, 0 ≤ g y) (hgC : ∀ y, g y ≤ C) (c : ℝ) :
    heatFlow a g c ≤ C := by
  have hG : Integrable (fun y ↦ heatGaussian a (c - y)) := by
    have h := integrable_exp_mul_heatGaussian ha 0 c
    refine h.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    change Real.exp (0 * y) * heatGaussian a (y - c) = heatGaussian a (c - y)
    rw [zero_mul, Real.exp_zero, one_mul, ← neg_sub y c, heatGaussian_neg]
  have hi : Integrable (fun y ↦ heatGaussian a (c - y) * g y) := by
    apply (hG.mul_const C).mono'
    · exact ((by unfold heatGaussian; fun_prop : Measurable (fun y : ℝ ↦ heatGaussian a (c - y))).mul
        hgm).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_of_nonneg (mul_nonneg (heatGaussian_nonneg _ _) (hg₀ y))]
      exact mul_le_mul_of_nonneg_left (hgC y) (heatGaussian_nonneg _ _)
  have h := integral_mono hi (hG.mul_const C) (fun y ↦ mul_le_mul_of_nonneg_left (hgC y)
    (heatGaussian_nonneg _ _))
  rw [integral_mul_const] at h
  have hOne : (∫ y, heatGaussian a (c - y)) = 1 := by
    rw [← integral_heatGaussian ha c]
    apply integral_congr_ae
    filter_upwards with y
    rw [← neg_sub y c, heatGaussian_neg]
  simpa only [heatFlow, hOne, one_mul] using h

set_option maxHeartbeats 800000 in
private theorem heatFlow_time_triangle {g : ℝ → ℝ → ℝ} (hgm : Measurable (uncurry g))
    {T C : ℝ} (hC : 0 ≤ C)
    (hg₀ : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y, 0 ≤ g s y)
    (hgC : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y, g s y ≤ C) (c : ℝ) :
    IntegrableOn (fun s ↦ ∫ r in (0 : ℝ)..T - s, heatFlow r (g s) c) (Ioo (0 : ℝ) T) ∧
    IntegrableOn (fun q ↦ ∫ s in Ioo (0 : ℝ) q, heatFlow (q - s) (g s) c) (Ioo (0 : ℝ) T) ∧
    (∫ s in Ioo (0 : ℝ) T, ∫ r in (0 : ℝ)..T - s, heatFlow r (g s) c) =
      ∫ q in Ioo (0 : ℝ) T, ∫ s in Ioo (0 : ℝ) q, heatFlow (q - s) (g s) c := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let F (s q : ℝ) := (Ioi s).indicator (fun q ↦ heatFlow (q - s) (g s) c) q
  have hEa : Measurable (fun a : ℝ × ℝ ↦ heatFlow (a.2 - a.1) (g a.1) c) := by
    let G (a : (ℝ × ℝ) × ℝ) := heatGaussian (a.1.2 - a.1.1) (c - a.2) * g a.1.1 a.2
    have hG : Measurable G := (by unfold heatGaussian; fun_prop :
        Measurable (fun a : (ℝ × ℝ) × ℝ ↦ heatGaussian (a.1.2 - a.1.1) (c - a.2))).mul
      (hgm.comp (by fun_prop : Measurable (fun a : (ℝ × ℝ) × ℝ ↦ (a.1.1, a.2))))
    exact hG.stronglyMeasurable.integral_prod_right'.measurable
  have hF : Measurable (uncurry F) := hEa.indicator (measurableSet_lt measurable_fst measurable_snd)
  have hbound (s q : ℝ) (hs : s ∈ Ioo 0 T) : ‖F s q‖ ≤ C := by
    change ‖(Ioi s).indicator (fun q ↦ heatFlow (q - s) (g s) c) q‖ ≤ C
    by_cases hq : s < q
    · have hgms : Measurable (g s) := hgm.comp (by fun_prop : Measurable (fun y : ℝ ↦ (s, y)))
      rw [indicator_of_mem hq, Real.norm_of_nonneg (heatFlow_nonneg_of_nonneg (hg₀ s hs) _ _)]
      exact heatFlow_le_of_le_const hgms (sub_pos.mpr hq) (hg₀ s hs) (hgC s hs) c
    · rwa [indicator_of_notMem hq, norm_zero]
  let : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hprod : Integrable (uncurry F) (ν.prod ν) := by
    apply (integrable_const C).mono' hF.aestronglyMeasurable
    apply (Measure.ae_prod_iff_ae_ae (by exact measurableSet_le hF.norm measurable_const)).2
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact Filter.Eventually.of_forall (fun q ↦ hbound s q hs)
  have hleft (s : ℝ) (hs : s ∈ Ioo 0 T) : (∫ q, F s q ∂ν) =
      ∫ r in (0 : ℝ)..T - s, heatFlow r (g s) c := by
    unfold F ν
    rw [setIntegral_indicator measurableSet_Ioi]
    have hset : Ioo (0 : ℝ) T ∩ Ioi s = Ioo s T := by
      ext q
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hs.1.trans h.1, h.2⟩, h.1⟩⟩
    rw [hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le]
    simpa only [sub_self] using intervalIntegral.integral_comp_sub_right
      (a := s) (b := T) (fun r : ℝ ↦ heatFlow r (g s) c) s
  have hright (q : ℝ) (hq : q ∈ Ioo 0 T) : (∫ s, F s q ∂ν) =
      ∫ s in Ioo (0 : ℝ) q, heatFlow (q - s) (g s) c := by
    have he : (fun s ↦ F s q) = (Iio q).indicator (fun s ↦ heatFlow (q - s) (g s) c) := by
      funext s
      rfl
    unfold ν
    rw [he, setIntegral_indicator measurableSet_Iio]
    have hset : Ioo (0 : ℝ) T ∩ Iio q = Ioo 0 q := by
      ext s
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hq.2⟩, h.2⟩⟩
    rw [hset]
  refine ⟨?_, ?_, ?_⟩
  · apply hprod.integral_prod_left.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact hleft s hs
  · apply hprod.integral_prod_right.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with q hq
    exact hright q hq
  calc
    _ = ∫ s, ∫ q, F s q ∂ν ∂ν := by
      apply setIntegral_congr_fun measurableSet_Ioo
      exact fun s hs ↦ (hleft s hs).symm
    _ = ∫ q, ∫ s, F s q ∂ν ∂ν := integral_integral_swap hprod
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      exact hright


set_option maxHeartbeats 800000 in
private theorem integrate_heatFlow_time_hinge {g : ℝ → ℝ → ℝ}
    (hgm : Measurable (uncurry g)) {T B D : ℝ} (hT : 0 < T)
    (c : ℝ) (hg₀ : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y, 0 ≤ g s y)
    (hL1 : ∀ s ∈ Ioo (0 : ℝ) T, Integrable (g s) ∧ (∫ y, g s y) ≤ B)
    (hφ1 : ∀ s ∈ Ioo (0 : ℝ) T, Integrable (fun y ↦ max (y - c) 0 * g s y) ∧
      (∫ y, max (y - c) 0 * g s y) ≤ D) :
    Integrable (fun y ↦ max (y - c) 0 * ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (g s) y) ∧
    (∫ y, max (y - c) 0 * ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (g s) y) =
      ∫ s in Ioo (0 : ℝ) T, ∫ x,
        (max (x - c) 0 + ∫ r in (0 : ℝ)..T - s, heatGaussian r (x - c)) * g s x := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let F (s y : ℝ) := max (y - c) 0 * heatFlow (T - s) (g s) y
  have hF : Measurable (uncurry F) := by
    have hG : Measurable (fun u : (ℝ × ℝ) × ℝ ↦ heatGaussian (T - u.1.1) (u.1.2 - u.2)) := by
      unfold heatGaussian
      fun_prop
    have hS : Measurable (fun u : (ℝ × ℝ) × ℝ ↦ g u.1.1 u.2) :=
      hgm.comp (by fun_prop : Measurable (fun u : (ℝ × ℝ) × ℝ ↦ (u.1.1, u.2)))
    exact (by fun_prop : Measurable (fun a : ℝ × ℝ ↦ max (a.2 - c) 0)).mul
      (hG.mul hS).stronglyMeasurable.integral_prod_right'.measurable
  have hs (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) : Integrable (F s) ∧
      (∫ y, F s y) = ∫ x, (max (x - c) 0 + ∫ r in (0 : ℝ)..T - s, heatGaussian r (x - c)) * g s x := by
    have hgv : Measurable (g s) := hgm.comp (by fun_prop : Measurable (fun y : ℝ ↦ (s, y)))
    exact integrate_heatFlow_hinge hgv (hL1 s hs).1 (hg₀ s hs) c (hφ1 s hs).1 (sub_pos.mpr hs.2)
  let K := ∫ r in (0 : ℝ)..T, heatGaussian r 0
  have hK : 0 ≤ K := intervalIntegral.integral_nonneg_of_forall hT.le (heatGaussian_nonneg · 0)
  have hpos (s y : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) : 0 ≤ F s y :=
    mul_nonneg (le_max_right _ _) (heatFlow_nonneg_of_nonneg (hg₀ s hs) _ _)
  have hprod : Integrable (uncurry F) (ν.prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hst
      exact (hs s hst).1
    · have hC : Integrable (fun _ : ℝ ↦ D + K * B) ν := integrableOn_const (ne_of_lt measure_Ioo_lt_top)
      apply hC.mono' hF.norm.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hst
      change ‖∫ y, ‖F s y‖‖ ≤ _
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
      simp_rw [fun y ↦ Real.norm_of_nonneg (hpos s y hst)]
      rw [(hs s hst).2]
      calc
        _ ≤ ∫ x, max (x - c) 0 * g s x + K * g s x := by
          apply integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall fun x ↦ mul_nonneg
              (add_nonneg (le_max_right _ _)
                (intervalIntegral.integral_nonneg_of_forall (sub_nonneg.mpr hst.2.le)
                  (heatGaussian_nonneg · (x - c)))) (hg₀ s hst x)
          · exact (hφ1 s hst).1.add ((hL1 s hst).1.const_mul K)
          · exact Filter.Eventually.of_forall fun x ↦ by
              change (max (x - c) 0 + ∫ r in (0 : ℝ)..T - s, heatGaussian r (x - c)) * g s x ≤
                max (x - c) 0 * g s x + K * g s x
              rw [add_mul]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
                (integral_heatGaussian_time_le (sub_pos.mpr hst.2) (sub_le_self _ hst.1.le) _)
                (hg₀ s hst x))
        _ ≤ D + K * B := by
          rw [integral_add (hφ1 s hst).1 ((hL1 s hst).1.const_mul K), integral_const_mul]
          exact add_le_add (hφ1 s hst).2 (mul_le_mul_of_nonneg_left (hL1 s hst).2 hK)
  have hf (y : ℝ) : (∫ s, F s y ∂ν) =
      max (y - c) 0 * ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (g s) y :=
    integral_const_mul _ _
  constructor
  · simpa only [uncurry, hf] using hprod.integral_prod_right
  · simp_rw [← hf]
    rw [← integral_integral_swap hprod]
    apply setIntegral_congr_fun measurableSet_Ioo
    exact fun s hst ↦ (hs s hst).2


theorem dividendHeatStripSource_bounded (p : Parameters) {u : ℝ → ℝ} {U T : ℝ}
    (huU : ∀ t ≥ 0, u t ∈ Icc (0 : ℝ) U)
    (hω : ∀ t ≥ 0, ∀ y ∈ Ioc 0 (u t), 0 ≤ heatSourceWeight p y) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Ioo 0 T, ∀ y : ℝ,
      0 ≤ dividendHeatStripSource p u t y ∧
      dividendHeatStripSource p u t y ≤ (Icc (0 : ℝ) U).indicator (fun _ ↦ C) y := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((heatSourceWeight_continuous p).continuousOn (s := Icc (0 : ℝ) U))
  refine ⟨Real.exp T * max K 0, by positivity, ?_⟩
  intro t ht y
  by_cases hy : y ∈ Ioc 0 (u t)
  · have hyU : y ∈ Icc (0 : ℝ) U := ⟨hy.1.le, hy.2.trans (huU t ht.1.le).2⟩
    simp only [dividendHeatStripSource, indicator_of_mem hy, indicator_of_mem hyU]
    exact ⟨mul_nonneg (Real.exp_pos _).le (hω t ht.1.le y hy),
      mul_le_mul (Real.exp_le_exp.mpr ht.2.le)
        ((by simpa only [Real.norm_eq_abs] using le_abs_self (heatSourceWeight p y) :
          heatSourceWeight p y ≤ ‖heatSourceWeight p y‖).trans ((hK y hyU).trans (le_max_left _ _)))
        (hω t ht.1.le y hy) (Real.exp_pos _).le⟩
  · rw [dividendHeatStripSource, indicator_of_notMem hy]
    exact ⟨le_rfl, indicator_nonneg (fun _ _ ↦ by positivity) y⟩

private theorem weighted_indicator_bound {f : ℝ → ℝ} (hf : Measurable f)
    {U C : ℝ} (hU : 0 ≤ U) (hf₀ : ∀ y, 0 ≤ f y)
    (hbound : ∀ y, f y ≤ (Icc (0 : ℝ) U).indicator (fun _ ↦ C) y) :
    Integrable f ∧ (∫ y, f y) ≤ U * C := by
  have hi : Integrable ((Icc (0 : ℝ) U).indicator (fun _ ↦ C)) :=
    (integrableOn_const (ne_of_lt measure_Icc_lt_top)).integrable_indicator measurableSet_Icc
  have hfi := hi.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ by
    simpa only [Real.norm_of_nonneg (hf₀ y)] using hbound y)
  refine ⟨hfi, (integral_mono hfi hi hbound).trans_eq ?_⟩
  rw [integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le hU, sub_zero, smul_eq_mul]

private theorem hinge_nonnegative_source_data (p : Parameters) {u : ℝ → ℝ}
    (hum : Measurable u) {U T C : ℝ} (hU : 0 ≤ U)
    (hg : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y, 0 ≤ dividendHeatStripSource p u s y ∧
      dividendHeatStripSource p u s y ≤ (Icc (0 : ℝ) U).indicator (fun _ ↦ C) y) (c : ℝ) :
    (∀ s ∈ Ioo (0 : ℝ) T, Integrable (dividendHeatStripSource p u s) ∧
      (∫ y, dividendHeatStripSource p u s y) ≤ U * C) ∧
    ∀ s ∈ Ioo (0 : ℝ) T, Integrable (fun y ↦ max (y - c) 0 * dividendHeatStripSource p u s y) ∧
      (∫ y, max (y - c) 0 * dividendHeatStripSource p u s y) ≤ U * (max (U - c) 0 * C) := by
  have hm := measurable_dividendHeatStripSource p hum
  have hs (s : ℝ) : Measurable (dividendHeatStripSource p u s) :=
    hm.comp (by fun_prop : Measurable (fun y : ℝ ↦ (s, y)))
  refine ⟨fun s hst ↦ weighted_indicator_bound (hs s) hU (fun y ↦ (hg s hst y).1)
    (fun y ↦ (hg s hst y).2), ?_⟩
  intro s hst
  apply weighted_indicator_bound ((by fun_prop : Measurable (fun y : ℝ ↦ max (y - c) 0)).mul (hs s)) hU
    (fun y ↦ mul_nonneg (le_max_right _ _) (hg s hst y).1)
  intro y
  by_cases hy : y ∈ Icc (0 : ℝ) U
  · rw [indicator_of_mem hy]
    have hgy := (hg s hst y).2
    rw [indicator_of_mem hy] at hgy
    exact mul_le_mul (max_le_max (sub_le_sub_right hy.2 _) le_rfl) hgy (hg s hst y).1 (le_max_right _ _)
  · change max (y - c) 0 * dividendHeatStripSource p u s y ≤ (Icc (0 : ℝ) U).indicator _ y
    rw [indicator_of_notMem hy, show dividendHeatStripSource p u s y = 0 from le_antisymm
        ((hg s hst y).2.trans_eq (indicator_of_notMem hy _)) (hg s hst y).1, mul_zero]


private theorem initial_heatFlow_time_integrable {h : ℝ → ℝ} (hhm : Measurable h) {C T : ℝ}
    (hh₀ : ∀ y, 0 ≤ h y) (hhb : ∀ y, h y ≤ C) (c : ℝ) :
    IntegrableOn (fun q ↦ heatFlow q h c) (Ioo (0 : ℝ) T) := by
  have hm : Measurable (fun q ↦ heatFlow q h c) := by
    have hG : Measurable (fun a : ℝ × ℝ ↦ heatGaussian a.1 (c - a.2)) := by unfold heatGaussian; fun_prop
    exact (hG.mul (hhm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hi : IntegrableOn (fun _ : ℝ ↦ C) (Ioo (0 : ℝ) T) := integrableOn_const (ne_of_lt measure_Ioo_lt_top)
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with q hq
  rw [Real.norm_of_nonneg (heatFlow_nonneg_of_nonneg hh₀ _ _)]
  exact heatFlow_le_of_le_const hhm hq.1 hh₀ hhb c

private theorem integral_hinge_initial_heatFlow {h : ℝ → ℝ} (hhm : Measurable h) (hh : Integrable h)
    (hh₀ : ∀ y, 0 ≤ h y) (c : ℝ) (hhφ : Integrable (fun y ↦ max (y - c) 0 * h y))
    {T : ℝ} (hT : 0 < T) :
    (∫ y, max (y - c) 0 * heatFlow T h y) =
      (∫ y, max (y - c) 0 * h y) + ∫ r in (0 : ℝ)..T, heatFlow r h c := by
  have hJ : Integrable (fun y ↦ (∫ r in (0 : ℝ)..T, heatGaussian r (y - c)) * h y) := by
    let K := ∫ r in (0 : ℝ)..T, heatGaussian r 0
    refine (hh.const_mul K).mono' ?_ ?_
    · have hm : Measurable (fun y ↦ ∫ r in (0 : ℝ)..T, heatGaussian r (y - c)) := by
        simp_rw [intervalIntegral.integral_of_le hT.le]
        have hG : Measurable (fun a : ℝ × ℝ ↦ heatGaussian a.2 (a.1 - c)) := by unfold heatGaussian; fun_prop
        exact hG.stronglyMeasurable.integral_prod_right'.measurable
      exact (hm.mul hhm).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_of_nonneg (mul_nonneg (intervalIntegral.integral_nonneg_of_forall hT.le
        (heatGaussian_nonneg · (y - c))) (hh₀ y))]
      exact mul_le_mul_of_nonneg_right (integral_heatGaussian_time_le hT le_rfl _) (hh₀ y)
  rw [(integrate_heatFlow_hinge hhm hh hh₀ c hhφ hT).2]
  simp_rw [add_mul]
  rw [integral_add hhφ hJ, (integral_timeKernel_heatFlow hhm hh hh₀ hT c).2]

set_option maxHeartbeats 2000000 in
/-- The hinge moment and the accumulated source moment are given by the
initial moment and the heat crossing the hinge. -/
theorem hingeMoment_balance_of_dividend_mild (p : Parameters) {u h : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (hum : Measurable u) {U C₀ : ℝ} (huU : ∀ s ≥ 0, u s ∈ Icc (0 : ℝ) U)
    (hω : ∀ s ≥ 0, ∀ y ∈ Ioc 0 (u s), 0 ≤ heatSourceWeight p y)
    (hhm : Measurable h) (hh : Integrable h) (hh₀ : ∀ y, 0 ≤ h y) (hhb : ∀ y, h y ≤ C₀)
    (hmild : SatisfiesDividendMildHeat p u h H)
    (c : ℝ) (hhφ : Integrable (fun y ↦ max (y - c) 0 * h y))
    {T : ℝ} (hT : 0 < T) :
    Integrable (fun y ↦ max (y - c) 0 * H y T) ∧
    (∫ y, max (y - c) 0 * H y T) +
      (∫ s in Ioo (0 : ℝ) T, ∫ y, max (y - c) 0 * dividendHeatStripSource p u s y) =
      (∫ y, max (y - c) 0 * h y) + ∫ q in Ioo (0 : ℝ) T, H c q := by
  let g := dividendHeatStripSource p u
  have hgm : Measurable (uncurry g) := measurable_dividendHeatStripSource p hum
  have hU : 0 ≤ U := (huU 0 le_rfl).1.trans (huU 0 le_rfl).2
  obtain ⟨C, hC, hg⟩ := dividendHeatStripSource_bounded p huU (T := T) hω
  have hg₀ (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) (y : ℝ) : 0 ≤ g s y := (hg s hs y).1
  have hgC (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) (y : ℝ) : g s y ≤ C := by
    refine (hg s hs y).2.trans ?_
    by_cases hy : y ∈ Icc (0 : ℝ) U <;> simp [hy, hC]
  obtain ⟨hL1, hφ1⟩ := hinge_nonnegative_source_data p hum hU hg c
  obtain ⟨hSi, hSe⟩ := integrate_heatFlow_time_hinge hgm hT c hg₀ hL1 hφ1
  obtain ⟨hTr, hTi, hTe⟩ := heatFlow_time_triangle hgm hC hg₀ hgC c
  let src (s : ℝ) := ∫ y, max (y - c) 0 * g s y
  have hsrcI : IntegrableOn src (Ioo (0 : ℝ) T) := by
    have hm : Measurable src := by
      have hm : Measurable (fun a : ℝ × ℝ ↦ max (a.2 - c) 0 * g a.1 a.2) :=
        (by fun_prop : Measurable (fun a : ℝ × ℝ ↦ max (a.2 - c) 0)).mul hgm
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    have hB : IntegrableOn (fun _ : ℝ ↦ U * (max (U - c) 0 * C)) (Ioo (0 : ℝ) T) :=
      integrableOn_const (ne_of_lt measure_Ioo_lt_top)
    refine hB.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ mul_nonneg (le_max_right _ _) (hg₀ s hs y))]
    exact (hφ1 s hs).2
  have hS :
      (∫ y, max (y - c) 0 * ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (g s) y) =
        (∫ s in Ioo (0 : ℝ) T, src s) + ∫ s in Ioo (0 : ℝ) T, ∫ r in (0 : ℝ)..T - s, heatFlow r (g s) c := by
    rw [hSe, ← integral_add hsrcI hTr]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have hgms : Measurable (g s) := hgm.comp (by fun_prop : Measurable (fun y : ℝ ↦ (s, y)))
    obtain ⟨hJi, hJe⟩ := integral_timeKernel_heatFlow hgms (hL1 s hs).1 (hg₀ s hs) (sub_pos.mpr hs.2) c
    simp_rw [add_mul]
    rw [integral_add (hφ1 s hs).1 hJi, hJe]
  have hv (y : ℝ) : max (y - c) 0 * H y T = max (y - c) 0 * heatFlow T h y -
      max (y - c) 0 * ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (g s) y := by
    rw [hmild.2 T hT y, mul_sub]
  have hi := (integrate_heatFlow_hinge hhm hh hh₀ c hhφ hT).1
  refine ⟨(hi.sub hSi).congr (Filter.Eventually.of_forall fun y ↦ (hv y).symm), ?_⟩
  have hGreat : (∫ y, max (y - c) 0 * H y T) =
      (∫ y, max (y - c) 0 * heatFlow T h y) -
        (∫ y, max (y - c) 0 * ∫ s in Ioo (0 : ℝ) T, heatFlow (T - s) (g s) y) :=
    (integral_congr_ae (Filter.Eventually.of_forall hv)).trans (integral_sub hi hSi)
  have htimeI : IntegrableOn (fun q ↦ heatFlow q h c) (Ioo (0 : ℝ) T) :=
    initial_heatFlow_time_integrable hhm hh₀ hhb c
  have htimeEq : (∫ r in (0 : ℝ)..T, heatFlow r h c) -
      (∫ q in Ioo (0 : ℝ) T, ∫ s in Ioo (0 : ℝ) q, heatFlow (q - s) (g s) c) =
        ∫ q in Ioo (0 : ℝ) T, H c q := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo, ← integral_sub htimeI hTi]
    exact setIntegral_congr_fun measurableSet_Ioo (fun q hq ↦ (hmild.2 q hq.1 c).symm)
  have htemp : (∫ y, max (y - c) 0 * H y T) + (∫ s in Ioo (0 : ℝ) T, src s) =
      (∫ y, max (y - c) 0 * h y) + ((∫ r in (0 : ℝ)..T, heatFlow r h c) -
        ∫ q in Ioo (0 : ℝ) T, ∫ s in Ioo (0 : ℝ) q, heatFlow (q - s) (g s) c) := by
    rw [hGreat, integral_hinge_initial_heatFlow hhm hh hh₀ c hhφ hT, hS, hTe]
    ring
  exact htemp.trans (congrArg ((∫ y, max (y - c) 0 * h y) + ·) htimeEq)


private theorem initialHeat_hinge_data (p : Parameters) {c : ℝ} (hc : 0 ≤ c) :
    let h := (Ioi (0 : ℝ)).indicator (initialHeatProfile p)
    Measurable h ∧ Integrable h ∧ (∀ y, 0 ≤ h y) ∧ (∀ y, h y ≤ initialHeatBound p) ∧
      Integrable (fun y ↦ max (y - c) 0 * h y) := by
  let h := (Ioi (0 : ℝ)).indicator (initialHeatProfile p)
  have hhm : Measurable h :=
    ((continuousOn_initialHeatProfile p).mono Ioi_subset_Ici_self).measurable_piecewise
      (g := fun _ ↦ 0) continuousOn_const measurableSet_Ioi
  have hh₀ (y : ℝ) : 0 ≤ h y := indicator_nonneg (fun y _ ↦ initialHeatProfile_nonneg p y) y
  have hB : 0 ≤ initialHeatBound p := (initialHeatBound_pos p).le
  have hhB (y : ℝ) : h y ≤ initialHeatBound p := by
    change (Ioi (0 : ℝ)).indicator (initialHeatProfile p) y ≤ _
    by_cases hy : 0 < y
    · rw [indicator_of_mem hy]
      exact (initialHeatProfile_le p hy.le).trans (mul_le_of_le_one_right hB
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.le)))
    · rw [indicator_of_notMem (fun hp ↦ hy hp)]
      exact hB
  refine ⟨hhm, ?_, hh₀, hhB, ?_⟩
  · rw [integrable_indicator_iff measurableSet_Ioi]
    apply ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul (initialHeatBound p)).mono'
    · exact ((continuousOn_initialHeatProfile p).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
      rw [Real.norm_of_nonneg (initialHeatProfile_nonneg p y), neg_one_mul]
      exact initialHeatProfile_le p hy.le
  · have he : (fun y ↦ max (y - c) 0 * h y) =
        (Ioi (0 : ℝ)).indicator (fun y ↦ max (y - c) 0 * initialHeatProfile p y) := by
      funext y
      exact (indicator_mul_right (i := y) (Ioi 0) (fun y ↦ max (y - c) 0) (initialHeatProfile p)).symm
    rw [he, integrable_indicator_iff measurableSet_Ioi]
    have hi : IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y)) (Ioi 0) := by
      simpa only [Real.rpow_one, neg_one_mul] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) zero_lt_one (b := 1) zero_lt_one
    refine (hi.const_mul (initialHeatBound p)).mono' ?_ ?_
    · exact (((continuous_id.sub continuous_const).max continuous_const).continuousOn.mul
        ((continuousOn_initialHeatProfile p).mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (initialHeatProfile_nonneg p y))]
      have hy₀ := (mem_Ioi.mp hy).le
      have h := mul_le_mul (max_le (sub_le_self y hc) hy₀) (initialHeatProfile_le p hy₀)
        (initialHeatProfile_nonneg p y) hy₀
      refine h.trans_eq ?_
      ring

/-- A nonnegative dividend mild heat solution retains at least the first
moment of the initial profile beyond the upper edge of the source. -/
theorem firstMoment_ge_initialTail_of_dividend_mild (p : Parameters) {u : ℝ → ℝ}
    {H : ℝ → ℝ → ℝ} (hum : Measurable u) {U : ℝ} (huU : ∀ s ≥ 0, u s ∈ Icc (0 : ℝ) U)
    (hω : ∀ s ≥ 0, ∀ y ∈ Ioc 0 (u s), 0 ≤ heatSourceWeight p y)
    (hmild : SatisfiesDividendMildHeat p u ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) H)
    (hH : ∀ T ≥ 0, ∀ y : ℝ, 0 ≤ H y T) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun y ↦ y * H y T) (Ioi 0) ∧
      (∫ y in Ioi U, (y - U) * initialHeatProfile p y) ≤ ∫ y in Ioi (0 : ℝ), y * H y T := by
  let h := (Ioi (0 : ℝ)).indicator (initialHeatProfile p)
  have hU : 0 ≤ U := (huU 0 le_rfl).1.trans (huU 0 le_rfl).2
  obtain ⟨hhm, hh, hh₀, hhB, hhφ⟩ := initialHeat_hinge_data p hU
  obtain ⟨hhingei, hhinge⟩ := hingeMoment_balance_of_dividend_mild p hum huU hω hhm hh hh₀ hhB
    hmild U hhφ hT
  have hZeroSource : (∫ s in Ioo (0 : ℝ) T, ∫ y, max (y - U) 0 * dividendHeatStripSource p u s y) = 0 := by
    have he (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) : (∫ y, max (y - U) 0 * dividendHeatStripSource p u s y) = 0 := by
      have hp (y : ℝ) : max (y - U) 0 * dividendHeatStripSource p u s y = 0 := by
        by_cases hy : y ∈ Ioc 0 (u s)
        · rw [max_eq_right (sub_nonpos.mpr (hy.2.trans (huU s hs.1.le).2)), zero_mul]
        · simp [dividendHeatStripSource, hy]
      simp_rw [hp, integral_zero]
    calc
      _ = ∫ s in Ioo (0 : ℝ) T, (0 : ℝ) := setIntegral_congr_fun measurableSet_Ioo he
      _ = 0 := by simp
  rw [hZeroSource, add_zero] at hhinge
  obtain ⟨C, hC, hg⟩ := dividendHeatStripSource_bounded p (T := T) huU hω
  obtain ⟨hL1, hφ1⟩ := hinge_nonnegative_source_data p hum hU hg 0
  have hgm := measurable_dividendHeatStripSource p hum
  have hg₀ (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) (y : ℝ) := (hg s hs y).1
  have hi1 := (integrate_heatFlow_hinge hhm hh hh₀ 0 (initialHeat_hinge_data p le_rfl).2.2.2.2 hT).1
  have hi2 := (integrate_heatFlow_time_hinge hgm hT 0 hg₀ hL1 hφ1).1
  have hi : Integrable (fun y ↦ max (y - 0) 0 * H y T) := by
    refine (hi1.sub hi2).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    change _ = max (y - 0) 0 * H y T
    rw [hmild.2 T hT y, mul_sub]
    rfl
  have hyEq (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : max (y - 0) 0 * H y T = y * H y T := by
    rw [sub_zero, max_eq_left (mem_Ioi.mp hy).le]
  refine ⟨hi.integrableOn.congr (ae_restrict_of_forall_mem measurableSet_Ioi hyEq), ?_⟩
  have hInit (y : ℝ) : max (y - U) 0 * h y =
      (Ioi U).indicator (fun y ↦ (y - U) * initialHeatProfile p y) y := by
    by_cases hy : U < y
    · have he : h y = initialHeatProfile p y := indicator_of_mem (hU.trans_lt hy) _
      rw [max_eq_left (sub_nonneg.mpr hy.le), he, indicator_of_mem hy]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hy)), indicator_of_notMem hy, zero_mul]
  have hFinal (y : ℝ) : max (y - 0) 0 * H y T =
      (Ioi (0 : ℝ)).indicator (fun y ↦ y * H y T) y := by
    by_cases hy : 0 < y
    · rw [hyEq y hy, indicator_of_mem hy]
    · rw [sub_zero, max_eq_right (le_of_not_gt hy), indicator_of_notMem hy, zero_mul]
  calc
    _ = ∫ y, max (y - U) 0 * h y := by simp_rw [hInit, integral_indicator measurableSet_Ioi]
    _ ≤ ∫ y, max (y - U) 0 * H y T := by
      rw [hhinge]
      exact le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ioo (fun q hq ↦ hH q hq.1.le U))
    _ ≤ ∫ y, max (y - 0) 0 * H y T :=
      integral_mono hhingei hi (fun y ↦ mul_le_mul_of_nonneg_right
        (max_le_max (sub_le_sub_left hU y) le_rfl) (hH T hT.le y))
    _ = _ := by simp_rw [hFinal, integral_indicator measurableSet_Ioi]


/-- With zero heat at the origin, a mild heat solution has the exact
finite-time linear moment balance. -/
theorem dividendFirstMomentBalance_of_initial_mild (p : Parameters) {u : ℝ → ℝ}
    {H : ℝ → ℝ → ℝ} (hum : Measurable u) {U : ℝ} (huU : ∀ s ≥ 0, u s ∈ Icc (0 : ℝ) U)
    (hω : ∀ s ≥ 0, ∀ y ∈ Ioc 0 (u s), 0 ≤ heatSourceWeight p y)
    (hmild : SatisfiesDividendMildHeat p u ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) H)
    (hzero : ∀ T ≥ 0, ∀ y ≤ 0, H y T = 0) {T : ℝ} (hT : 0 < T) :
    (∫ y in Ioi (0 : ℝ), y * H y T) +
      (∫ s in (0 : ℝ)..T, Real.exp s * ∫ y in (0 : ℝ)..u s, y * heatSourceWeight p y) =
        ∫ y in Ioi (0 : ℝ), y * initialHeatProfile p y := by
  let h := (Ioi (0 : ℝ)).indicator (initialHeatProfile p)
  obtain ⟨hhm, hh, hh₀, hhB, hφ⟩ := initialHeat_hinge_data p (c := (0 : ℝ)) le_rfl
  have hmoment := (hingeMoment_balance_of_dividend_mild p hum huU hω hhm hh hh₀ hhB hmild 0 hφ hT).2
  have hwall : (∫ q in Ioo (0 : ℝ) T, H 0 q) = 0 := by
    have he : ∀ q ∈ Ioo (0 : ℝ) T, H 0 q = 0 := fun q hq ↦ hzero q hq.1.le 0 le_rfl
    calc
      _ = ∫ q in Ioo (0 : ℝ) T, (0 : ℝ) := setIntegral_congr_fun measurableSet_Ioo he
      _ = 0 := by simp
  have hHeat (y : ℝ) : max (y - 0) 0 * H y T =
      (Ioi (0 : ℝ)).indicator (fun y ↦ y * H y T) y := by
    by_cases hy : 0 < y
    · rw [sub_zero, max_eq_left hy.le, indicator_of_mem hy]
    · rw [sub_zero, max_eq_right (le_of_not_gt hy), indicator_of_notMem hy, zero_mul]
  have hInitial (y : ℝ) : max (y - 0) 0 * h y =
      (Ioi (0 : ℝ)).indicator (fun y ↦ y * initialHeatProfile p y) y := by
    by_cases hy : 0 < y
    · have hhy : h y = initialHeatProfile p y := indicator_of_mem hy _
      rw [sub_zero, max_eq_left hy.le, indicator_of_mem hy, hhy]
    · rw [sub_zero, max_eq_right (le_of_not_gt hy), indicator_of_notMem hy, zero_mul]
  have hSourceOne (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) :
      (∫ y, max (y - 0) 0 * dividendHeatStripSource p u s y) =
        Real.exp s * (∫ y in (0 : ℝ)..u s, y * heatSourceWeight p y) := by
    have he (y : ℝ) : max (y - 0) 0 * dividendHeatStripSource p u s y =
        (Ioc 0 (u s)).indicator (fun y ↦ Real.exp s * (y * heatSourceWeight p y)) y := by
      by_cases hy : y ∈ Ioc 0 (u s)
      · rw [sub_zero, max_eq_left hy.1.le, dividendHeatStripSource, indicator_of_mem hy, indicator_of_mem hy]
        ring
      · simp [dividendHeatStripSource, hy]
    simp_rw [he, integral_indicator measurableSet_Ioc, integral_const_mul,
      intervalIntegral.integral_of_le (huU s hs.1.le).1]
  have hSource : (∫ s in Ioo (0 : ℝ) T, ∫ y, max (y - 0) 0 * dividendHeatStripSource p u s y) =
      ∫ s in (0 : ℝ)..T, Real.exp s * ∫ y in (0 : ℝ)..u s, y * heatSourceWeight p y := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hSourceOne
  simpa only [hHeat, show ∀ y, max (y - 0) 0 * (Ioi (0 : ℝ)).indicator (initialHeatProfile p) y =
    (Ioi (0 : ℝ)).indicator (fun y ↦ y * initialHeatProfile p y) y from hInitial,
    integral_indicator measurableSet_Ioi, hSource, hwall, add_zero] using hmoment

end AmericanPut.Dividends
