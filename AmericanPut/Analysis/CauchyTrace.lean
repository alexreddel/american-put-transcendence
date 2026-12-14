import AmericanPut.Analysis.CauchyJump
import AmericanPut.Analysis.SegmentConvolution
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Continuous bank traces of Cauchy transforms

Subtracting the local value of the density removes the singularity of the real
part. A fixed symmetric cutoff in the translated variable leaves an integrable
Hölder majorant, uniformly as the point moves along the cut.
-/

open Complex Filter Function MeasureTheory Metric Set
open scoped Topology Interval

namespace AmericanPut

private noncomputable def boxDensity : ℝ → ℂ :=
  (Icc (-1 : ℝ) 1).indicator (fun _ ↦ 1)

private theorem integrable_boxDensity : Integrable boxDensity := by
  rw [boxDensity, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (isCompact_Icc.measure_ne_top)

private theorem norm_boxDensity_le (v : ℝ) : ‖boxDensity v‖ ≤ 1 := by
  by_cases hv : v ∈ Icc (-1 : ℝ) 1 <;> simp [boxDensity, hv]

private theorem continuousAt_boxDensity : ContinuousAt boxDensity 0 := by
  apply continuousAt_const.congr
  filter_upwards [isOpen_Ioo.eventually_mem (show (0 : ℝ) ∈ Ioo (-1) 1 from by norm_num)] with v hv
  exact (indicator_of_mem (Ioo_subset_Icc_self hv) _).symm

private theorem boxDensity_zero : boxDensity 0 = 1 := by
  exact indicator_of_mem (show (0 : ℝ) ∈ Icc (-1) 1 from by norm_num) _

private theorem boxDensity_neg (v : ℝ) : boxDensity (-v) = boxDensity v := by
  have hv : -v ∈ Icc (-1 : ℝ) 1 ↔ v ∈ Icc (-1 : ℝ) 1 := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  simp only [boxDensity, indicator, hv]

private theorem cauchyDensityTransform_box_neg (z : ℂ) :
    cauchyDensityTransform boxDensity (-z) = -cauchyDensityTransform boxDensity z := by
  have h := Measure.integral_comp_mul_left (fun v : ℝ ↦ boxDensity v / (-z + (v : ℂ))) (-1)
  simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at h
  unfold cauchyDensityTransform
  rw [← h, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with v
  simp only [boxDensity_neg, ofReal_neg, ← neg_add, div_neg]

private theorem tendsto_box_cauchy_upper :
    Tendsto (fun y : ℝ ↦ cauchyDensityTransform boxDensity (I * (y : ℂ))) (𝓝[>] (0 : ℝ))
      (𝓝 (-(Real.pi : ℂ) * I)) := by
  have hj := tendsto_cauchyDensityJump integrable_boxDensity continuousAt_boxDensity 1 norm_boxDensity_le
  simp only [boxDensity_zero, ofReal_zero, neg_zero, zero_sub, zero_add] at hj
  have hmul := (tendsto_const_nhds (x := (-(Real.pi : ℂ) * I))).mul hj
  rw [mul_one] at hmul
  refine hmul.congr' (Eventually.of_forall fun y ↦ ?_)
  rw [cauchyDensityTransform_box_neg]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, I_ne_zero]
  ring

private theorem tendsto_box_cauchy_lower :
    Tendsto (fun y : ℝ ↦ cauchyDensityTransform boxDensity (-(I * (y : ℂ)))) (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.pi : ℂ) * I)) := by
  simp only [cauchyDensityTransform_box_neg]
  simpa only [neg_mul, neg_neg] using tendsto_box_cauchy_upper.neg

private theorem integrableOn_abs_rpow_Icc {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun v : ℝ ↦ |v| ^ a) (Icc (-1 : ℝ) 1) := by
  let p := (Icc (0 : ℝ) 1).indicator (fun v : ℝ ↦ v ^ a)
  have hp : Integrable p := by
    dsimp only [p]
    rw [integrable_indicator_iff measurableSet_Icc, integrableOn_Icc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr ha
  have hpn : Integrable (fun v : ℝ ↦ p (-v)) := by
    simpa only [neg_one_mul] using hp.comp_mul_left' (show (-1 : ℝ) ≠ 0 by norm_num)
  rw [← integrable_indicator_iff measurableSet_Icc]
  refine (hp.add hpn).congr ?_
  filter_upwards [volume.ae_ne (0 : ℝ)] with v hv
  rcases lt_or_gt_of_ne hv with hvn | hvp
  · have hneg : v ∉ Icc (0 : ℝ) 1 := fun h ↦ hvn.not_ge h.1
    have hs : -v ∈ Icc (0 : ℝ) 1 ↔ v ∈ Icc (-1 : ℝ) 1 := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hb : v ∈ Icc (-1 : ℝ) 1
    · simp [p, indicator_of_notMem hneg, indicator_of_mem (hs.mpr hb), indicator_of_mem hb,
        abs_of_neg hvn]
    · simp [p, indicator_of_notMem hneg, indicator_of_notMem (fun h ↦ hb (hs.mp h)),
        indicator_of_notMem hb]
  · have hneg : -v ∉ Icc (0 : ℝ) 1 := fun h ↦ (neg_lt_zero.mpr hvp).not_ge h.1
    have hs : v ∈ Icc (0 : ℝ) 1 ↔ v ∈ Icc (-1 : ℝ) 1 := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hb : v ∈ Icc (-1 : ℝ) 1
    · simp [p, indicator_of_mem (hs.mpr hb), indicator_of_notMem hneg, indicator_of_mem hb,
        abs_of_pos hvp]
    · simp [p, indicator_of_notMem (fun h ↦ hb (hs.mp h)), indicator_of_notMem hneg,
        indicator_of_notMem hb]

private noncomputable def centeredDensity (D : ℝ → ℂ) (x v : ℝ) : ℂ :=
  D (x + v) - D x * boxDensity v

/-- The principal value after subtracting the value of the density on a symmetric
unit interval centered at the point on the cut. -/
noncomputable def cauchyPrincipalTrace (D : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ v : ℝ, centeredDensity D x v / (v : ℂ)

private theorem cauchyDensityTransform_decompose {D : ℝ → ℂ} (hD : Integrable D)
    (x y : ℝ) (hy : y ≠ 0) : cauchyDensityTransform D (-(x : ℂ) + I * (y : ℂ)) =
      (∫ v : ℝ, centeredDensity D x v / ((v : ℂ) + I * (y : ℂ))) +
        D x * cauchyDensityTransform boxDensity (I * (y : ℂ)) := by
  have hdi := integrable_cauchyDensityIntegrand hD
    (s := -(x : ℂ) + I * (y : ℂ)) (by simp [mul_im, hy])
  have hbi := integrable_cauchyDensityIntegrand integrable_boxDensity
    (s := I * (y : ℂ)) (by simp [mul_im, hy])
  have hcomp : ∀ v : ℝ, -(x : ℂ) + I * (y : ℂ) + ((x + v : ℝ) : ℂ) =
    (v : ℂ) + I * (y : ℂ) := by intro v; push_cast; ring
  have hil : Integrable (fun v : ℝ ↦ D (x + v) / ((v : ℂ) + I * (y : ℂ))) := by
    refine (hdi.comp_add_left x).congr ?_
    exact Eventually.of_forall fun v ↦ by simp only [hcomp]
  have hir : Integrable (fun v : ℝ ↦ D x * (boxDensity v / ((v : ℂ) + I * (y : ℂ)))) := by
    simpa only [add_comm (I * (y : ℂ))] using hbi.const_mul (D x)
  simp_rw [centeredDensity, sub_div, mul_div_assoc]
  rw [integral_sub hil hir, integral_const_mul, cauchyDensityTransform, cauchyDensityTransform]
  have hboxI : (∫ v : ℝ, boxDensity v / (I * (y : ℂ) + (v : ℂ))) =
      ∫ v : ℝ, boxDensity v / ((v : ℂ) + I * (y : ℂ)) := by
    simp only [add_comm (I * (y : ℂ))]
  rw [hboxI, sub_add_cancel]
  symm
  calc
    _ = ∫ v : ℝ, D (x + v) / (-(x : ℂ) + I * (y : ℂ) + ((x + v : ℝ) : ℂ)) := by
      apply integral_congr_ae
      filter_upwards with v
      rw [hcomp]
    _ = _ := integral_add_left_eq_self (fun t : ℝ ↦ D t / (-(x : ℂ) + I * (y : ℂ) + (t : ℂ))) x

private theorem tendsto_centeredDensity_integral {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {D : ℝ → ℂ} (hD : Continuous D) {α : ℝ} (hα : 0 < α) {M B R : ℝ}
    (hM : ∀ x, ‖D x‖ ≤ M) (hB : ∀ x, R < |x| → D x = 0)
    (hHolder : ∀ x y, ‖D x - D y‖ ≤ B * |x - y| ^ α)
    {x y : ι → ℝ} {x₀ : ℝ} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ v : ℝ, centeredDensity D (x i) v / ((v : ℂ) + I * (y i : ℂ))) l
      (𝓝 (cauchyPrincipalTrace D x₀)) := by
  let A := R + |x₀| + 1
  let J := Icc (-1 : ℝ) 1
  let JA := Icc (-A) A
  let boundSmall := J.indicator (fun v : ℝ ↦ B * |v| ^ (α - 1))
  let boundLarge := JA.indicator (fun _ : ℝ ↦ M)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hB0 : 0 ≤ B := by
    have h := hHolder 1 0
    simp only [sub_zero, abs_one, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  have hiSmall : Integrable boundSmall := by
    dsimp only [boundSmall]
    rw [integrable_indicator_iff measurableSet_Icc]
    exact (integrableOn_abs_rpow_Icc (by linarith)).const_mul B
  have hiLarge : Integrable boundLarge := by
    dsimp only [boundLarge]
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (isCompact_Icc.measure_ne_top)
  have hsmall0 (v : ℝ) : 0 ≤ boundSmall v := by
    by_cases hv : v ∈ J
    · dsimp only [boundSmall]
      rw [indicator_of_mem hv]
      exact mul_nonneg hB0 (Real.rpow_nonneg (abs_nonneg _) _)
    · simp [boundSmall, hv]
  have hlarge0 (v : ℝ) : 0 ≤ boundLarge v := by
    by_cases hv : v ∈ JA <;> simp [boundLarge, hv, hM0]
  unfold cauchyPrincipalTrace
  apply tendsto_integral_filter_of_dominated_convergence (fun v ↦ boundSmall v + boundLarge v)
    ?_ ?_ (hiSmall.add hiLarge) ?_
  · apply Eventually.of_forall
    intro i
    have hbox : Measurable boxDensity := measurable_const.indicator measurableSet_Icc
    have hcent : Measurable (centeredDensity D (x i)) := by
      unfold centeredDensity
      fun_prop
    exact (hcent.div (by fun_prop)).aestronglyMeasurable
  · filter_upwards [hx.eventually (Metric.ball_mem_nhds x₀ zero_lt_one)] with i hi
    filter_upwards [volume.ae_ne (0 : ℝ)] with v hv0
    have hnorm : |v| ≤ ‖(v : ℂ) + I * (y i : ℂ)‖ := by
      simpa [mul_re] using abs_re_le_norm ((v : ℂ) + I * (y i : ℂ))
    have hvabs : 0 < |v| := abs_pos.mpr hv0
    have hnormpos : 0 < ‖(v : ℂ) + I * (y i : ℂ)‖ := hvabs.trans_le hnorm
    rw [norm_div]
    by_cases hv : v ∈ J
    · have hboxv : boxDensity v = 1 := indicator_of_mem hv _
      simp only [centeredDensity, hboxv, mul_one]
      apply le_trans _ (le_add_of_nonneg_right (hlarge0 v))
      dsimp only [boundSmall]
      rw [indicator_of_mem hv]
      calc
        _ ≤ ‖D (x i + v) - D (x i)‖ / |v| := div_le_div_of_nonneg_left (norm_nonneg _) hvabs hnorm
        _ ≤ (B * |v| ^ α) / |v| := by
          apply div_le_div_of_nonneg_right _ hvabs.le
          simpa only [add_sub_cancel_left] using hHolder (x i + v) (x i)
        _ = _ := by rw [mul_div_assoc, Real.rpow_sub hvabs, Real.rpow_one]
    · have hvOne : 1 < |v| := by
        exact lt_of_not_ge (fun h ↦ hv (by simpa [J, abs_le] using h))
      have hboxv : boxDensity v = 0 := indicator_of_notMem hv _
      simp only [centeredDensity, hboxv, mul_zero, sub_zero]
      apply le_trans _ (le_add_of_nonneg_left (hsmall0 v))
      by_cases hvA : v ∈ JA
      · dsimp only [boundLarge]
        rw [indicator_of_mem hvA]
        calc
          _ ≤ ‖D (x i + v)‖ := div_le_self (norm_nonneg _) (hvOne.le.trans hnorm)
          _ ≤ M := hM _
      · have hb : A < |v| := lt_of_not_ge (fun h ↦ hvA (by simpa [JA, abs_le] using h))
        have hxabs : |x i| ≤ |x₀| + 1 := by
          have h1 : |x i - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hi
          have h2 := abs_add_le (x i - x₀) x₀
          rw [sub_add_cancel] at h2
          linarith
        have hs : R < |x i + v| := by
          have harg := abs_add_le (x i + v) (-x i)
          have heq : x i + v + -x i = v := by ring
          rw [heq, abs_neg] at harg
          dsimp [A] at hb
          linarith
        dsimp only [boundLarge]
        rw [hB _ hs, norm_zero, zero_div, indicator_of_notMem hvA]
  · filter_upwards [volume.ae_ne (0 : ℝ)] with v hv
    have hsum : Tendsto (fun i ↦ x i + v) l (𝓝 (x₀ + v)) := hx.add_const v
    have hnum : Tendsto (fun i ↦ centeredDensity D (x i) v) l (𝓝 (centeredDensity D x₀ v)) :=
      (hD.continuousAt.tendsto.comp hsum).sub ((hD.continuousAt.tendsto.comp hx).mul_const _)
    have hden : Tendsto (fun i ↦ (v : ℂ) + I * (y i : ℂ)) l (𝓝 (v : ℂ)) := by
      have hc : Tendsto (fun y : ℝ ↦ (v : ℂ) + I * (y : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (v : ℂ)) := by
        have hcon : Continuous (fun y : ℝ ↦ (v : ℂ) + I * (y : ℂ)) := by fun_prop
        simpa using (hcon.continuousAt (x := 0)).tendsto
      exact hc.comp hy
    exact hnum.div hden (ofReal_ne_zero.mpr hv)

/-- Joint approach to the upper bank for a compactly supported Hölder density. -/
theorem tendsto_cauchyDensityTransform_upper {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {D : ℝ → ℂ} (hD : Continuous D) (hDi : Integrable D) {α : ℝ} (hα : 0 < α) {M B R : ℝ}
    (hM : ∀ x, ‖D x‖ ≤ M) (hB : ∀ x, R < |x| → D x = 0)
    (hHolder : ∀ x y, ‖D x - D y‖ ≤ B * |x - y| ^ α)
    {x y : ι → ℝ} {x₀ : ℝ} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝[>] (0 : ℝ))) :
    Tendsto (fun i ↦ cauchyDensityTransform D (-(x i : ℂ) + I * (y i : ℂ))) l
      (𝓝 (cauchyPrincipalTrace D x₀ + D x₀ * (-(Real.pi : ℂ) * I))) := by
  have hR := tendsto_centeredDensity_integral hD hα hM hB hHolder hx (hy.mono_right nhdsWithin_le_nhds)
  have hDlim := hD.continuousAt.tendsto.comp hx
  have hsum := hR.add (hDlim.mul (tendsto_box_cauchy_upper.comp hy))
  refine hsum.congr' ?_
  filter_upwards [hy.eventually self_mem_nhdsWithin] with i hi
  exact (cauchyDensityTransform_decompose hDi (x i) (y i) (mem_Ioi.mp hi).ne').symm

/-- Joint approach to the lower bank for a compactly supported Hölder density. -/
theorem tendsto_cauchyDensityTransform_lower {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {D : ℝ → ℂ} (hD : Continuous D) (hDi : Integrable D) {α : ℝ} (hα : 0 < α) {M B R : ℝ}
    (hM : ∀ x, ‖D x‖ ≤ M) (hB : ∀ x, R < |x| → D x = 0)
    (hHolder : ∀ x y, ‖D x - D y‖ ≤ B * |x - y| ^ α)
    {x y : ι → ℝ} {x₀ : ℝ} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝[>] (0 : ℝ))) :
    Tendsto (fun i ↦ cauchyDensityTransform D (-(x i : ℂ) - I * (y i : ℂ))) l
      (𝓝 (cauchyPrincipalTrace D x₀ + D x₀ * ((Real.pi : ℂ) * I))) := by
  have hyn : Tendsto (fun i ↦ -y i) l (𝓝 0) := by
    simpa only [neg_zero] using (hy.mono_right nhdsWithin_le_nhds).neg
  have hR := tendsto_centeredDensity_integral hD hα hM hB hHolder hx hyn
  have hDlim := hD.continuousAt.tendsto.comp hx
  have hsum := hR.add (hDlim.mul (tendsto_box_cauchy_lower.comp hy))
  refine hsum.congr' ?_
  filter_upwards [hy.eventually self_mem_nhdsWithin] with i hi
  simpa only [ofReal_neg, mul_neg, sub_eq_add_neg, Function.comp_apply] using
    (cauchyDensityTransform_decompose hDi (x i) (-y i) (neg_ne_zero.mpr (mem_Ioi.mp hi).ne')).symm

/-- Continuity of the subtracted principal value on the real axis. -/
theorem continuous_cauchyPrincipalTrace {D : ℝ → ℂ} (hD : Continuous D)
    {α : ℝ} (hα : 0 < α) {M B R : ℝ}
    (hM : ∀ x, ‖D x‖ ≤ M) (hB : ∀ x, R < |x| → D x = 0)
    (hHolder : ∀ x y, ‖D x - D y‖ ≤ B * |x - y| ^ α) :
    Continuous (cauchyPrincipalTrace D) := by
  rw [continuous_iff_continuousAt]
  intro x
  change Tendsto (cauchyPrincipalTrace D) (𝓝 x) (𝓝 (cauchyPrincipalTrace D x))
  unfold cauchyPrincipalTrace
  simpa only [ofReal_zero, mul_zero, add_zero, id_eq, cauchyPrincipalTrace] using
    tendsto_centeredDensity_integral hD hα hM hB hHolder
      (l := 𝓝 x) (x := id) (y := fun _ : ℝ ↦ 0) tendsto_id tendsto_const_nhds

/-- A continuous density supported in a compact interval has a holomorphic Cauchy transform
away from the reflected interval. -/
theorem analyticOnNhd_cauchyDensityTransform {D : ℝ → ℂ} {a b : ℝ} (hD : Continuous D)
    (hab : a ≤ b) (hD0 : ∀ t ∉ Icc a b, D t = 0) :
    AnalyticOnNhd ℂ (cauchyDensityTransform D) ((fun t : ℝ ↦ -(t : ℂ)) '' Icc a b)ᶜ := by
  let U := ((fun t : ℝ ↦ -(t : ℂ)) '' Icc a b)ᶜ
  have hU : IsOpen U := (isCompact_Icc.image continuous_ofReal.neg).isClosed.isOpen_compl
  have heq : cauchyDensityTransform D = fun s : ℂ ↦ ∫ t : ℝ in a..b, D t / (s + (t : ℂ)) := by
    ext s
    rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
    unfold cauchyDensityTransform
    apply integral_congr_ae
    filter_upwards [volume.ae_ne a] with t ht
    by_cases ht' : t ∈ Ioc a b
    · rw [indicator_of_mem ht']
    · rw [indicator_of_notMem ht', hD0]
      · exact zero_div _
      · exact fun h ↦ ht' ⟨lt_of_le_of_ne h.1 (Ne.symm ht), h.2⟩
  have hden (s : ℂ) (hs : s ∈ U) (t : ℝ) (ht : t ∈ uIcc a b) : s + (t : ℂ) ≠ 0 := by
    intro hz
    rw [uIcc_of_le hab] at ht
    exact hs ⟨t, ht, eq_neg_of_add_eq_zero_left hz |>.symm⟩
  rw [heq]
  apply analyticOnNhd_intervalIntegral hU
  · unfold uncurry
    apply (hD.comp continuous_snd).continuousOn.div (by fun_prop)
    exact fun p hp ↦ hden p.1 hp.1 p.2 hp.2
  · intro t ht s hs
    have ha : AnalyticAt ℂ (fun z : ℂ ↦ z + (t : ℂ)) s := analyticAt_id.add analyticAt_const
    have hb : AnalyticAt ℂ (fun _ : ℂ ↦ D t) s := analyticAt_const
    exact hb.div ha (hden s hs t ht)

private noncomputable def extendUpperBank (F : ℂ → ℂ) (G : ℝ → ℂ) (s : ℂ) : ℂ :=
  if s.im = 0 then G s.re else F s

private theorem continuousOn_extendUpperBank {F : ℂ → ℂ} {G : ℝ → ℂ}
    (hF : ∀ s : ℂ, 0 < s.im → ContinuousAt F s) (hG : Continuous G)
    (hT : ∀ s : ℂ, s.im = 0 → Tendsto F (𝓝[{z : ℂ | 0 < z.im}] s) (𝓝 (G s.re))) :
    ContinuousOn (extendUpperBank F G) {s : ℂ | 0 ≤ s.im} := by
  intro s hs
  have hs' : 0 ≤ s.im := hs
  rcases hs'.eq_or_lt with heq | hpos
  · have hzero := heq.symm
    change Tendsto (extendUpperBank F G) (𝓝[{s : ℂ | 0 ≤ s.im}] s)
      (𝓝 (extendUpperBank F G s))
    rw [show {s : ℂ | 0 ≤ s.im} = {s : ℂ | 0 < s.im} ∪ {s : ℂ | s.im = 0} from by
      ext z
      simp only [mem_ofPred_eq, mem_union]
      constructor
      · intro h
        rcases h.eq_or_lt with h0 | h1
        · exact Or.inr h0.symm
        · exact Or.inl h1
      · exact fun h ↦ h.elim le_of_lt (fun h' ↦ h'.symm.le),
      nhdsWithin_union, extendUpperBank, ite_eq_left hzero]
    apply Tendsto.sup
    · refine (hT s hzero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (ite_eq_right (ne_of_gt hz)).symm
    · refine (((hG.comp continuous_re).continuousAt (x := s)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (ite_eq_left hz).symm
  · have he : F =ᶠ[𝓝 s] extendUpperBank F G := by
      filter_upwards [(isOpen_im_gt 0).eventually_mem hpos] with z hz
      exact (ite_eq_right (ne_of_gt hz)).symm
    exact ((hF s hpos).congr he).continuousWithinAt

/-- The Cauchy transform with its upper-bank values included. -/
noncomputable def cauchyUpperBank (D : ℝ → ℂ) : ℂ → ℂ :=
  extendUpperBank (cauchyDensityTransform D)
    (fun x : ℝ ↦ cauchyPrincipalTrace D (-x) + D (-x) * (-(Real.pi : ℂ) * I))

/-- The lower bank after rotation by π, with its boundary values included. -/
noncomputable def cauchyReflectedLowerBank (D : ℝ → ℂ) : ℂ → ℂ :=
  extendUpperBank (fun s ↦ cauchyDensityTransform D (-s))
    (fun x : ℝ ↦ cauchyPrincipalTrace D x + D x * ((Real.pi : ℂ) * I))

theorem cauchyUpperBank_ofReal (D : ℝ → ℂ) (x : ℝ) :
    cauchyUpperBank D x = cauchyPrincipalTrace D (-x) + D (-x) * (-(Real.pi : ℂ) * I) := by
  simp [cauchyUpperBank, extendUpperBank]

theorem cauchyReflectedLowerBank_ofReal (D : ℝ → ℂ) (x : ℝ) :
    cauchyReflectedLowerBank D x = cauchyPrincipalTrace D x + D x * ((Real.pi : ℂ) * I) := by
  simp [cauchyReflectedLowerBank, extendUpperBank]

/-- Away from the real axis the upper extension agrees with the Cauchy transform. -/
theorem cauchyUpperBank_eq {D : ℝ → ℂ} {s : ℂ} (hs : s.im ≠ 0) :
    cauchyUpperBank D s = cauchyDensityTransform D s := by
  rw [cauchyUpperBank, extendUpperBank, ite_eq_right hs]

/-- Away from the real axis the rotated lower extension agrees with the rotated transform. -/
theorem cauchyReflectedLowerBank_eq {D : ℝ → ℂ} {s : ℂ} (hs : s.im ≠ 0) :
    cauchyReflectedLowerBank D s = cauchyDensityTransform D (-s) := by
  rw [cauchyReflectedLowerBank, extendUpperBank, ite_eq_right hs]

/-- The upper-bank extension is continuous on the closed upper half-plane. -/
theorem continuousOn_cauchyUpperBank {D : ℝ → ℂ} (hD : Continuous D) (hDi : Integrable D)
    {α M B R : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hM : ∀ x, ‖D x‖ ≤ M) (hB : ∀ x, R < |x| → D x = 0)
    (hHolder : ∀ x y, ‖D x - D y‖ ≤ B * |x - y| ^ α) :
    ContinuousOn (cauchyUpperBank D) {s : ℂ | 0 ≤ s.im} := by
  have hAn := analyticOnNhd_cauchyDensityTransform hD (a := -R) (b := R) (by linarith) (by
    intro x hx
    exact hB x (lt_of_not_ge (fun h ↦ hx (abs_le.mp h))))
  apply continuousOn_extendUpperBank
  · intro s hs
    exact (hAn s (by rintro ⟨v, _, rfl⟩; simp at hs)).continuousAt
  · exact ((continuous_cauchyPrincipalTrace hD hα hM hB hHolder).comp continuous_neg).add
      ((hD.comp continuous_neg).mul continuous_const)
  · intro s hs
    have hx : Tendsto (fun z : ℂ ↦ -z.re) (𝓝[{z : ℂ | 0 < z.im}] s) (𝓝 (-s.re)) :=
      continuous_re.neg.continuousAt.continuousWithinAt
    have hy : Tendsto im (𝓝[{z : ℂ | 0 < z.im}] s) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hs ▸ continuous_im.continuousAt.continuousWithinAt, self_mem_nhdsWithin⟩
    refine (tendsto_cauchyDensityTransform_upper hD hDi hα hM hB hHolder hx hy).congr' ?_
    exact Eventually.of_forall fun z ↦ by
      dsimp only
      rw [ofReal_neg, neg_neg, mul_comm I, re_add_im]

/-- The rotated lower-bank extension is continuous on the closed upper half-plane. -/
theorem continuousOn_cauchyReflectedLowerBank {D : ℝ → ℂ} (hD : Continuous D) (hDi : Integrable D)
    {α M B R : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hM : ∀ x, ‖D x‖ ≤ M) (hB : ∀ x, R < |x| → D x = 0)
    (hHolder : ∀ x y, ‖D x - D y‖ ≤ B * |x - y| ^ α) :
    ContinuousOn (cauchyReflectedLowerBank D) {s : ℂ | 0 ≤ s.im} := by
  have hAn := analyticOnNhd_cauchyDensityTransform hD (a := -R) (b := R) (by linarith) (by
    intro x hx
    exact hB x (lt_of_not_ge (fun h ↦ hx (abs_le.mp h))))
  apply continuousOn_extendUpperBank
  · intro s hs
    have hC : ContinuousAt (cauchyDensityTransform D) (-s) :=
      (hAn _ (by
        rintro ⟨v, _, hv⟩
        have hz := congrArg Complex.im hv
        simp only [neg_im, ofReal_im, neg_zero] at hz
        exact hs.ne' (neg_eq_zero.mp hz.symm))).continuousAt
    exact hC.comp (continuous_neg.continuousAt (x := s))
  · exact (continuous_cauchyPrincipalTrace hD hα hM hB hHolder).add (hD.mul continuous_const)
  · intro s hs
    have hx : Tendsto re (𝓝[{z : ℂ | 0 < z.im}] s) (𝓝 s.re) :=
      continuous_re.continuousAt.continuousWithinAt
    have hy : Tendsto im (𝓝[{z : ℂ | 0 < z.im}] s) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hs ▸ continuous_im.continuousAt.continuousWithinAt, self_mem_nhdsWithin⟩
    refine (tendsto_cauchyDensityTransform_lower hD hDi hα hM hB hHolder hx hy).congr' ?_
    exact Eventually.of_forall fun z ↦ by
      have he : -(z.re : ℂ) - I * (z.im : ℂ) = -z := by
        calc
          _ = -((z.re : ℂ) + z.im * I) := by ring
          _ = -z := by rw [re_add_im]
      dsimp only
      rw [he]

/-- Subtracting the upper bank from the rotated lower bank at a real point gives the
Cauchy jump with its exact orientation and normalization. -/
theorem cauchyBanks_sub_eq_jump (D : ℝ → ℂ) (x : ℝ) :
    cauchyReflectedLowerBank D (x : ℂ) - cauchyUpperBank D (-(x : ℂ)) =
      (2 * (Real.pi : ℂ) * I) * D x := by
  simp only [cauchyReflectedLowerBank, cauchyUpperBank, extendUpperBank, ofReal_im, neg_im, neg_zero,
    ite_true, ofReal_re, neg_re, neg_neg]
  ring

private theorem integrable_cauchyPrincipalIntegrand {D : ℝ → ℂ} (hDi : Integrable D)
    {α B : ℝ} (hα : 0 < α)
    (hHolder : ∀ x y, ‖D x - D y‖ ≤ B * |x - y| ^ α) (x : ℝ) :
    Integrable (fun v : ℝ ↦ centeredDensity D x v / (v : ℂ)) := by
  let J := Icc (-1 : ℝ) 1
  let bound := J.indicator (fun v : ℝ ↦ B * |v| ^ (α - 1))
  have hI : Integrable bound := by
    dsimp only [bound]
    rw [integrable_indicator_iff measurableSet_Icc]
    exact (integrableOn_abs_rpow_Icc (by linarith)).const_mul B
  have hbox : Measurable boxDensity := measurable_const.indicator measurableSet_Icc
  have hm : AEStronglyMeasurable (fun v : ℝ ↦ centeredDensity D x v / (v : ℂ)) := by
    unfold centeredDensity
    have hg : AEStronglyMeasurable (fun v : ℝ ↦ D (x + v) - D x * boxDensity v) :=
      (hDi.comp_add_left x).aestronglyMeasurable.sub (measurable_const.mul hbox).aestronglyMeasurable
    have hi : Measurable (fun v : ℝ ↦ ((v : ℂ))⁻¹) := by fun_prop
    simp only [div_eq_mul_inv]
    exact hg.mul hi.aestronglyMeasurable
  refine (hI.add (hDi.comp_add_left x).norm).mono' hm ?_
  filter_upwards [volume.ae_ne (0 : ℝ)] with v hv0
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  by_cases hv : v ∈ J
  · have hboxv : boxDensity v = 1 := indicator_of_mem hv _
    change ‖centeredDensity D x v‖ / |v| ≤ bound v + ‖D (x + v)‖
    rw [centeredDensity, hboxv, mul_one]
    apply le_trans _ (le_add_of_nonneg_right (norm_nonneg _))
    dsimp only [bound]
    rw [indicator_of_mem hv, Real.rpow_sub (abs_pos.mpr hv0), Real.rpow_one, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by simpa using hHolder (x + v) x) (abs_nonneg _)
  · have hboxv : boxDensity v = 0 := indicator_of_notMem hv _
    have hvOne : 1 < |v| := lt_of_not_ge (fun h ↦ hv (by simpa [J, abs_le] using h))
    change ‖centeredDensity D x v‖ / |v| ≤ bound v + ‖D (x + v)‖
    dsimp only [centeredDensity, bound]
    rw [hboxv, mul_zero, sub_zero, indicator_of_notMem hv, zero_add]
    exact div_le_self (norm_nonneg _) hvOne.le

/-- On bounded intervals, the principal trace of a compactly supported Hölder density is
Hölder with exponent `α/2`. The two bounds near the singularity are interpolated directly. -/
theorem cauchyPrincipalTrace_holder {D : ℝ → ℂ} (hDi : Integrable D) {α B R S : ℝ}
    (hα : 0 < α) (hB : 0 ≤ B)
    (hR : ∀ x, R < |x| → D x = 0)
    (hHolder : ∀ x y, ‖D x - D y‖ ≤ B * |x - y| ^ α) :
    ∃ C ≥ (0 : ℝ), ∀ x y : ℝ, |x| ≤ S → |y| ≤ S → |x - y| ≤ 1 →
      ‖cauchyPrincipalTrace D x - cauchyPrincipalTrace D y‖ ≤ C * |x - y| ^ (α / 2) := by
  let J := Icc (-1 : ℝ) 1
  let L := Icc (-(R + S)) (R + S)
  let wSmall := J.indicator (fun v : ℝ ↦ |v| ^ (α / 2 - 1))
  let wLarge := L.indicator (fun _ : ℝ ↦ (1 : ℝ))
  let w := fun v : ℝ ↦ 2 * B * (wSmall v + wLarge v)
  have hsmall : Integrable wSmall := by
    dsimp only [wSmall]
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_abs_rpow_Icc (by linarith)
  have hlarge : Integrable wLarge := by
    dsimp only [wLarge]
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (isCompact_Icc.measure_ne_top)
  have hw : Integrable w := (hsmall.add hlarge).const_mul _
  have hwSmall0 (v : ℝ) : 0 ≤ wSmall v := by
    by_cases hv : v ∈ J
    · dsimp only [wSmall]
      rw [indicator_of_mem hv]
      exact Real.rpow_nonneg (abs_nonneg _) _
    · simp [wSmall, hv]
  have hwLarge0 (v : ℝ) : 0 ≤ wLarge v := by
    by_cases hv : v ∈ L <;> simp [wLarge, hv]
  refine ⟨∫ v : ℝ, w v, integral_nonneg (fun v ↦ by dsimp only [w]; positivity [hwSmall0 v, hwLarge0 v]),
    fun x y hx hy hxy ↦ ?_⟩
  unfold cauchyPrincipalTrace
  rw [← integral_sub (integrable_cauchyPrincipalIntegrand hDi hα hHolder x)
    (integrable_cauchyPrincipalIntegrand hDi hα hHolder y), ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hw.mul_const _)
  filter_upwards [volume.ae_ne (0 : ℝ)] with v hv0
  let U := |v| ^ (α / 2)
  let V := |x - y| ^ (α / 2)
  have hU0 : 0 ≤ U := Real.rpow_nonneg (abs_nonneg _) _
  have hV0 : 0 ≤ V := Real.rpow_nonneg (abs_nonneg _) _
  have hU2 : U * U = |v| ^ α := by
    dsimp only [U]
    rw [← Real.rpow_add (abs_pos.mpr hv0), show α / 2 + α / 2 = α by ring]
  have hV2 : V * V = |x - y| ^ α := by
    dsimp only [V]
    rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (by positivity) (by positivity),
      show α / 2 + α / 2 = α by ring]
  have hV1 : V ≤ 1 := Real.rpow_le_one (abs_nonneg _) hxy (by positivity)
  have hDxy : ‖D (x + v) - D (y + v)‖ ≤ B * (V * V) := by
    rw [hV2]
    simpa only [add_sub_add_right_eq_sub] using hHolder (x + v) (y + v)
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs]
  by_cases hv : v ∈ J
  · have hboxv : boxDensity v = 1 := indicator_of_mem hv _
    have hdiffU : ‖centeredDensity D x v - centeredDensity D y v‖ ≤ 2 * B * (U * U) := by
      simp only [centeredDensity, hboxv, mul_one, hU2]
      calc
        _ ≤ ‖D (x + v) - D x‖ + ‖D (y + v) - D y‖ := norm_sub_le _ _
        _ ≤ _ := by
          have h1 := hHolder (x + v) x
          have h2 := hHolder (y + v) y
          simp only [add_sub_cancel_left] at h1 h2
          linarith
    have hdiffV : ‖centeredDensity D x v - centeredDensity D y v‖ ≤ 2 * B * (V * V) := by
      simp only [centeredDensity, hboxv, mul_one]
      rw [show D (x + v) - D x - (D (y + v) - D y) = D (x + v) - D (y + v) - (D x - D y) by ring]
      calc
        _ ≤ ‖D (x + v) - D (y + v)‖ + ‖D x - D y‖ := norm_sub_le _ _
        _ ≤ _ := by
          have hxy' := hHolder x y
          rw [← hV2] at hxy'
          exact (add_le_add hDxy hxy').trans_eq (by ring)
    have hprod : ‖centeredDensity D x v - centeredDensity D y v‖ ≤ 2 * B * (U * V) := by
      rcases le_total U V with h | h
      · exact hdiffU.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hU0) (by positivity))
      · exact hdiffV.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hV0) (by positivity))
    have hpow : U / |v| = wSmall v := by
      dsimp only [U, wSmall]
      rw [indicator_of_mem hv, Real.rpow_sub (abs_pos.mpr hv0), Real.rpow_one]
    calc
      _ ≤ (2 * B * (U * V)) / |v| := div_le_div_of_nonneg_right hprod (abs_nonneg _)
      _ = 2 * B * wSmall v * V := by rw [← hpow]; ring
      _ ≤ w v * V := by
        dsimp only [w]
        gcongr
        exact le_add_of_nonneg_right (hwLarge0 v)
  · have hboxv : boxDensity v = 0 := indicator_of_notMem hv _
    have hvOne : 1 < |v| := lt_of_not_ge (fun h ↦ hv (by simpa [J, abs_le] using h))
    simp only [centeredDensity, hboxv, mul_zero, sub_zero]
    by_cases hvL : v ∈ L
    · have hLarge : wLarge v = 1 := indicator_of_mem hvL _
      have hSmall : wSmall v = 0 := indicator_of_notMem hv _
      calc
        _ ≤ ‖D (x + v) - D (y + v)‖ := div_le_self (norm_nonneg _) hvOne.le
        _ ≤ B * (V * V) := hDxy
        _ ≤ 2 * B * V := by
          have hV2le := mul_le_of_le_one_right hV0 hV1
          nlinarith [mul_le_mul_of_nonneg_left hV2le hB, mul_nonneg hB hV0]
        _ = _ := by simp [w, hSmall, hLarge, V]
    · have hvBig : R + S < |v| := lt_of_not_ge (fun h ↦ hvL (by simpa [L, abs_le] using h))
      have hOutside (u : ℝ) (hu : |u| ≤ S) : D (u + v) = 0 := by
        apply hR
        have hTri := abs_add_le (u + v) (-u)
        rw [show u + v + -u = v by ring, abs_neg] at hTri
        linarith
      rw [hOutside x hx, hOutside y hy, sub_self, norm_zero, zero_div]
      exact mul_nonneg (by dsimp only [w]; positivity [hwSmall0 v, hwLarge0 v]) hV0

/-- Either principal boundary value plus a constant multiple of its density is locally
Hölder, with the explicit loss of exponent furnished by the principal trace. -/
theorem cauchyBankValue_holder {D : ℝ → ℂ} (hDi : Integrable D) {α B R S : ℝ}
    (hα : 0 < α) (hB : 0 ≤ B) (hR : ∀ x, R < |x| → D x = 0)
    (hHolder : ∀ x y, ‖D x - D y‖ ≤ B * |x - y| ^ α) (c : ℂ) :
    ∃ C ≥ (0 : ℝ), ∀ x y : ℝ, |x| ≤ S → |y| ≤ S → |x - y| ≤ 1 →
      ‖(cauchyPrincipalTrace D x + D x * c) - (cauchyPrincipalTrace D y + D y * c)‖ ≤
        C * |x - y| ^ (α / 2) := by
  obtain ⟨C, hC0, hC⟩ := cauchyPrincipalTrace_holder (S := S) hDi hα hB hR hHolder
  refine ⟨C + B * ‖c‖, by positivity, fun x y hx hy hxy ↦ ?_⟩
  have hpow : |x - y| ^ α ≤ |x - y| ^ (α / 2) := by
    by_cases h : x = y
    · subst y
      simp [Real.zero_rpow (ne_of_gt hα), Real.zero_rpow (show α / 2 ≠ 0 by positivity)]
    · exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr h)) hxy (by linarith)
  rw [show cauchyPrincipalTrace D x + D x * c - (cauchyPrincipalTrace D y + D y * c) =
    cauchyPrincipalTrace D x - cauchyPrincipalTrace D y + (D x - D y) * c by ring]
  calc
    _ ≤ ‖cauchyPrincipalTrace D x - cauchyPrincipalTrace D y‖ + ‖(D x - D y) * c‖ := norm_add_le _ _
    _ ≤ C * |x - y| ^ (α / 2) + (B * |x - y| ^ (α / 2)) * ‖c‖ := by
      rw [norm_mul]
      exact add_le_add (hC x y hx hy hxy) (mul_le_mul_of_nonneg_right
        ((hHolder x y).trans (mul_le_mul_of_nonneg_left hpow hB)) (norm_nonneg _))
    _ = _ := by ring

end AmericanPut
