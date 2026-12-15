import AmericanPut.Dividends.HeatSource
import AmericanPut.Analysis.TailRegularity
import Mathlib.Topology.Order.LeftRight

/-! # The exercise boundary in heat coordinates -/

namespace AmericanPut.Dividends

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

/-- The log gap from the perpetual boundary, with the right-limit convention
at expiry required for the heat source. -/
noncomputable def normalizedBoundaryGap (p : Parameters) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then heatSpot p (b ((heatTimeScale p)⁻¹ * t))
  else heatSpot p (expiryBoundaryLimit p)

theorem heatSpot_continuousAt (p : Parameters) {stock : ℝ} (hstock : 0 < stock) :
    ContinuousAt (heatSpot p) stock := by
  apply ContinuousAt.div_const
  exact (continuousAt_id.div_const _).log
    (div_ne_zero hstock.ne' (perpetualBoundary_pos p).ne')

theorem heatSpot_le (p : Parameters) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    heatSpot p s ≤ heatSpot p t := by
  apply div_le_div_of_nonneg_right _ (heatLengthScale_pos p).le
  exact Real.log_le_log (div_pos hs (perpetualBoundary_pos p))
    (div_le_div_of_nonneg_right hst (perpetualBoundary_pos p).le)

theorem normalizedBoundaryGap_nonneg (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b) (t : ℝ) :
    0 ≤ normalizedBoundaryGap p b t := by
  have hzero : heatSpot p (perpetualBoundary p) = 0 := by
    simp [heatSpot, (perpetualBoundary_pos p).ne']
  rw [← hzero, normalizedBoundaryGap]
  split
  · rename_i ht
    exact heatSpot_le p (perpetualBoundary_pos p) (hb.lower (mul_nonneg (inv_pos.mpr (heatTimeScale_pos p)).le ht.le))
  · exact heatSpot_le p (perpetualBoundary_pos p) hb.perpetual_le_expiry

theorem normalizedBoundaryGap_antitone (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b) : Antitone (normalizedBoundaryGap p b) := by
  intro s t hst
  by_cases ht : 0 < t
  · by_cases hs : 0 < s
    · simp only [normalizedBoundaryGap, ite_eq_left hs, ite_eq_left ht]
      exact heatSpot_le p ((hb.interior _ (mul_pos (inv_pos.mpr (heatTimeScale_pos p)) ht)).1)
        (hb.antitone (mul_pos (inv_pos.mpr (heatTimeScale_pos p)) hs).le
          (mul_pos (inv_pos.mpr (heatTimeScale_pos p)) ht).le
          (mul_le_mul_of_nonneg_left hst (inv_pos.mpr (heatTimeScale_pos p)).le))
    · simp only [normalizedBoundaryGap, ite_eq_left ht, ite_eq_right hs]
      exact heatSpot_le p ((hb.interior _ (mul_pos (inv_pos.mpr (heatTimeScale_pos p)) ht)).1)
        (hb.upper (mul_pos (inv_pos.mpr (heatTimeScale_pos p)) ht))
  · rw [normalizedBoundaryGap, ite_eq_right ht, normalizedBoundaryGap,
      ite_eq_right (not_lt_of_ge (hst.trans (le_of_not_gt ht)))]

theorem normalizedBoundaryGap_tendsto (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b) :
    Tendsto (normalizedBoundaryGap p b) atTop (𝓝 0) := by
  have htime : Tendsto (fun t : ℝ ↦ (heatTimeScale p)⁻¹ * t) atTop atTop :=
    tendsto_id.const_mul_atTop (inv_pos.mpr (heatTimeScale_pos p))
  have h := (heatSpot_continuousAt p (perpetualBoundary_pos p)).tendsto.comp
    (hb.perpetual.comp htime)
  have hzero : heatSpot p (perpetualBoundary p) = 0 := by
    simp [heatSpot, (perpetualBoundary_pos p).ne']
  rw [hzero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp [normalizedBoundaryGap, ht, Function.comp_def]

theorem normalizedBoundaryGap_continuousOn (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b) :
    ContinuousOn (normalizedBoundaryGap p b) (Ici 0) := by
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with ht | ht
  · subst t
    apply continuousWithinAt_Ioi_iff_Ici.mp
    have ha : 0 < (heatTimeScale p)⁻¹ := inv_pos.mpr (heatTimeScale_pos p)
    have htime : Tendsto (fun u : ℝ ↦ (heatTimeScale p)⁻¹ * u) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hcont : Continuous (fun u : ℝ ↦ (heatTimeScale p)⁻¹ * u) :=
          continuous_const.mul continuous_id
        simpa only [mul_zero] using (hcont.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with u hu
        exact mul_pos ha hu
    have hlim := (heatSpot_continuousAt p (expiryBoundaryLimit_pos p)).tendsto.comp
      (hb.expiryLimit.comp htime)
    have hzero : normalizedBoundaryGap p b 0 = heatSpot p (expiryBoundaryLimit p) := by
      simp [normalizedBoundaryGap]
    change Tendsto (normalizedBoundaryGap p b) (𝓝[>] 0) (𝓝 (normalizedBoundaryGap p b 0))
    rw [hzero]
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with u hu
    simp [normalizedBoundaryGap, mem_Ioi.mp hu, Function.comp_def]
  · have ht' : 0 < (heatTimeScale p)⁻¹ * t := mul_pos (inv_pos.mpr (heatTimeScale_pos p)) ht
    have htime : ContinuousAt (fun u : ℝ ↦ (heatTimeScale p)⁻¹ * u) t :=
      (continuous_const.mul continuous_id).continuousAt
    have hboundary : ContinuousAt (fun u ↦ b ((heatTimeScale p)⁻¹ * u)) t :=
      (hb.continuous _ ht').comp htime
    have hc : ContinuousAt
        (fun u ↦ heatSpot p (b ((heatTimeScale p)⁻¹ * u))) t :=
      ContinuousAt.comp (f := fun u ↦ b ((heatTimeScale p)⁻¹ * u))
        (x := t) (heatSpot_continuousAt p (hb.interior _ ht').1) hboundary
    apply ContinuousAt.continuousWithinAt
    apply hc.congr
    filter_upwards [Ioi_mem_nhds ht] with u hu
    simp [normalizedBoundaryGap, mem_Ioi.mp hu]

theorem heatBoundaryGap_eq_exp_mul_normalizedBoundaryGap (p : Parameters) (b : ℝ → ℝ) {t : ℝ}
    (ht : 0 < t) : heatBoundaryGap p b t = Real.exp t * normalizedBoundaryGap p b t := by
  simp [heatBoundaryGap, normalizedBoundaryGap, ht]

/-- Finite weighted mass and monotonicity imply the exponential bound used
to continue the normalized boundary Laplace transform. -/
theorem exists_normalizedBoundaryGap_exponential_bound
    (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hi : IntegrableOn (fun t ↦ Real.exp t * normalizedBoundaryGap p b t) (Ioi 0)) :
    ∃ M ≥ (0 : ℝ), ∀ t > 0, normalizedBoundaryGap p b t ≤ M * Real.exp (-t) := by
  let u := normalizedBoundaryGap p b
  have hpos := normalizedBoundaryGap_nonneg p hb
  have hmono := normalizedBoundaryGap_antitone p hb
  let total := ∫ s in Ioi (0 : ℝ), (fun s ↦ Real.exp s * u s) s
  let M := Real.exp 1 * max (u 0) total
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le
    ((hpos 0).trans (le_max_left _ _))
  refine ⟨M, hM, fun t ht ↦ ?_⟩
  have hmul : Real.exp t * u t ≤ M := by
    by_cases ht1 : t ≤ 1
    · exact mul_le_mul (Real.exp_le_exp.mpr ht1) ((hmono ht.le).trans (le_max_left _ _))
        (hpos t) (Real.exp_pos _).le
    · have hsub : Ioc (t - 1) t ⊆ Ioi (0 : ℝ) :=
        fun _ hs ↦ (sub_nonneg.mpr (le_of_lt (lt_of_not_ge ht1))).trans_lt hs.1
      have hpoint (s : ℝ) (hs : s ∈ Ioc (t - 1) t) :
          Real.exp (t - 1) * u t ≤ (fun s ↦ Real.exp s * u s) s := by
        exact mul_le_mul (Real.exp_le_exp.mpr hs.1.le)
          (hmono hs.2) (hpos t) (Real.exp_pos _).le
      have hfirst := setIntegral_ge_of_const_le_real measurableSet_Ioc
        (ne_of_lt (measure_Ioc_lt_top : volume (Ioc (t - 1) t) < ⊤)) hpoint (hi.mono_set hsub)
      rw [Real.volume_real_Ioc_of_le (by linarith : t - 1 ≤ t), sub_sub_cancel, mul_one] at hfirst
      have hmass : (∫ s in Ioc (t - 1) t, (fun s ↦ Real.exp s * u s) s) ≤ total := by
        apply setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall hsub)
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
        exact mul_nonneg (Real.exp_pos _).le (hpos s)
      calc
        Real.exp t * u t =
            Real.exp 1 * (Real.exp (t - 1) * u t) := by
              rw [← mul_assoc, ← Real.exp_add]
              congr 2
              ring
        _ ≤ M := mul_le_mul_of_nonneg_left
          (hfirst.trans (hmass.trans (le_max_right _ _))) (Real.exp_pos _).le
  calc
    u t = Real.exp (-t) * (Real.exp t * u t) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ M * Real.exp (-t) := by
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le

/-- Holomorphic extensions of a gap with a common radius and bound on each positive tail. -/
def HasUniformGapExtensions (u : ℝ → ℝ) : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∃ M ≥ 0, ∀ t : ℝ, ε ≤ t → ∃ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f (ball (t : ℂ) (2 * r)) ∧
      (∀ z ∈ sphere (t : ℂ) r, ‖f z‖ ≤ M) ∧
      EqOn (fun x : ℝ ↦ (u x : ℂ)) (fun x ↦ f (x : ℂ)) (Ioo (t - r) (t + r))

/-- Uniform holomorphic extensions control the tail derivatives and give
analyticity of the physical exercise level. -/
theorem boundary_regular_of_uniformGapExtensions (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hExt : HasUniformGapExtensions (normalizedBoundaryGap p b)) :
    AnalyticOnNhd ℝ b (Ioi 0) ∧
    (∀ t > 0, ContDiffAt ℝ ∞ (scaledGap (normalizedBoundaryGap p b)) t) ∧
    ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ t ≥ 1,
      ‖iteratedDeriv n (scaledGap (normalizedBoundaryGap p b)) t‖ ≤ N * Real.exp t := by
  obtain ⟨hu, hreg, hderiv⟩ := Analysis.scaledGap_regular_of_uniform_extensions _ hExt
  refine ⟨?_, hreg, hderiv⟩
  intro t ht
  have htp : 0 < t := ht
  let T := heatTimeScale p
  have ht' : 0 < T * t := mul_pos (heatTimeScale_pos p) ht
  have hscale : AnalyticAt ℝ (fun s : ℝ ↦ T * s) t := by fun_prop
  have hbase : AnalyticAt ℝ (normalizedBoundaryGap p b) (T * t) := hu _ ht'
  have hf : AnalyticAt ℝ (fun s ↦ perpetualBoundary p *
      Real.exp (heatLengthScale p * normalizedBoundaryGap p b (T * s))) t :=
    analyticAt_const.mul (analyticAt_rexp.comp (analyticAt_const.mul (hbase.comp hscale)))
  apply hf.congr
  filter_upwards [Ioi_mem_nhds htp] with s hs
  have hsp : 0 < s := hs
  have htime : 0 < T * s := mul_pos (heatTimeScale_pos p) hsp
  have hrescale : T⁻¹ * (T * s) = s := inv_mul_cancel_left₀ (heatTimeScale_pos p).ne' s
  have hstock : 0 < b s := (hb.interior s hsp).1
  calc
    _ = perpetualBoundary p * Real.exp (heatLengthScale p *
        (Real.log (b s / perpetualBoundary p) / heatLengthScale p)) := by
      simp only [normalizedBoundaryGap, ite_eq_left htime, heatSpot, hrescale, T]
    _ = b s := by
      rw [mul_div_cancel₀ _ (heatLengthScale_pos p).ne',
        Real.exp_log (div_pos hstock (perpetualBoundary_pos p)), mul_comm,
        div_mul_cancel₀ _ (perpetualBoundary_pos p).ne']

theorem heatSourceWeight_nonneg_on_strip (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t y : ℝ} (hy : y ∈ Ioc 0 (normalizedBoundaryGap p b t)) :
    0 ≤ heatSourceWeight p y := by
  have hu : normalizedBoundaryGap p b t ≤ heatSpot p (expiryBoundaryLimit p) := by
    rcases le_or_gt 0 t with ht | ht
    · simpa [normalizedBoundaryGap] using normalizedBoundaryGap_antitone p hb ht
    · simp [normalizedBoundaryGap, not_lt_of_ge ht.le]
  have hlog : heatLengthScale p * y ≤ Real.log (expiryBoundaryLimit p / perpetualBoundary p) := by
    simpa only [mul_comm y (heatLengthScale p)] using
      (le_div_iff₀ (heatLengthScale_pos p)).mp (hy.2.trans hu)
  have hStock : perpetualBoundary p * Real.exp (heatLengthScale p * y) ≤ expiryBoundaryLimit p := by
    have he := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (div_pos (expiryBoundaryLimit_pos p) (perpetualBoundary_pos p))] at he
    exact (le_div_iff₀' (perpetualBoundary_pos p)).mp he
  have hCap : p.dividend * expiryBoundaryLimit p ≤ p.rate * p.strike := by
    unfold expiryBoundaryLimit
    split
    · exact mul_le_mul_of_nonneg_right ‹p.dividend ≤ p.rate› p.strike_pos.le
    · rename_i h
      have hq : 0 < p.dividend := p.rate_pos.trans (lt_of_not_ge h)
      rw [mul_comm p.dividend, div_mul_cancel₀ _ hq.ne']
  unfold heatSourceWeight
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left hStock p.dividend_nonneg).trans hCap))) (perpetualExerciseSource_pos p).le

end AmericanPut.Dividends
