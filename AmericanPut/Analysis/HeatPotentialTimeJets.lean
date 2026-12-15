import AmericanPut.Analysis.HeatGaussianTimeJets
import AmericanPut.Analysis.MildHeatBalance
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Time jets for a moving heat source -/

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology

private theorem iteratedDeriv_integral_eq_of_domination {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {U : Set ℝ} (hU : IsOpen U) {F : ℕ → ℝ → α → ℂ}
    (hm : ∀ n t, AEStronglyMeasurable (F n t) ν)
    (hI : ∀ n, ∃ bound : α → ℝ, Integrable bound ν ∧
      ∀ᵐ y ∂ν, ∀ t ∈ U, ‖F n t y‖ ≤ bound y)
    (hd : ∀ n, ∀ᵐ y ∂ν, ∀ t ∈ U, HasDerivAt (fun s ↦ F n s y) (F (n + 1) t y) t) :
    ∀ n : ℕ,
      EqOn (iteratedDeriv n (fun t ↦ ∫ y, F 0 t y ∂ν))
        (fun t ↦ ∫ y, F n t y ∂ν) U ∧
      ∀ t ∈ U, DifferentiableAt ℝ (iteratedDeriv n (fun t ↦ ∫ y, F 0 t y ∂ν)) t := by
  have hDeriv (n : ℕ) (t : ℝ) (ht : t ∈ U) :
      HasDerivAt (fun s ↦ ∫ y, F n s y ∂ν) (∫ y, F (n + 1) t y ∂ν) t := by
    obtain ⟨G, hG, hGb⟩ := hI n
    have hFint : Integrable (F n t) ν := hG.mono' (hm n t) (hGb.mono fun _ hy ↦ hy t ht)
    obtain ⟨B, hB, hBb⟩ := hI (n + 1)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hU.mem_nhds ht)
      (Eventually.of_forall (hm n)) hFint (hm (n + 1) t) hBb hB (hd n)).2
  have hEq (n : ℕ) : EqOn (iteratedDeriv n (fun t ↦ ∫ y, F 0 t y ∂ν))
      (fun t ↦ ∫ y, F n t y ∂ν) U := by
    induction n with
    | zero => intro t _; rfl
    | succ n ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have hN : ∀ᶠ s in 𝓝 t, s ∈ U := hU.mem_nhds ht
      have he : (iteratedDeriv n (fun t ↦ ∫ y, F 0 t y ∂ν)) =ᶠ[𝓝 t] fun t ↦ ∫ y, F n t y ∂ν :=
        hN.mono fun _ hu ↦ ih hu
      exact he.deriv_eq.trans (hDeriv n t ht).deriv
  refine fun n ↦ ⟨hEq n, fun t ht ↦ ?_⟩
  have hN : ∀ᶠ s in 𝓝 t, s ∈ U := hU.mem_nhds ht
  exact ((hDeriv n t ht).congr_of_eventuallyEq (hN.mono fun _ hu ↦ hEq n hu)).differentiableAt

theorem iteratedDeriv_heatFlow_bound {g : ℝ → ℝ} (hinit : Integrable g) (X : ℝ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ 2,
      ‖iteratedDeriv n (fun s : ℝ ↦ (heatFlow s g X : ℂ)) t‖ ≤ C ∧
      DifferentiableAt ℝ (iteratedDeriv n (fun s : ℝ ↦ (heatFlow s g X : ℂ))) t := by
  let F (n : ℕ) (t y : ℝ) := causalHeatJet n t (X - y) * (g y : ℂ)
  have hm (n : ℕ) (t : ℝ) : AEStronglyMeasurable (F n t) volume := by
    have hxy : Measurable (fun y : ℝ ↦ (t, X - y)) := by fun_prop
    have hK : Measurable (fun y : ℝ ↦ causalHeatJet n t (X - y)) := (measurable_causalHeatJet n).comp hxy
    exact hK.aestronglyMeasurable.mul (continuous_ofReal.aestronglyMeasurable.comp_aemeasurable
      hinit.aemeasurable)
  choose C hC hCb using fun n ↦ causalHeatJet_bound_of_time n (ε := 1) zero_lt_one
  have hB (n : ℕ) (t : ℝ) (ht : 1 < t) (y : ℝ) :
      ‖F n t y‖ ≤ C n * ‖g y‖ := by
    dsimp only [F]
    rw [norm_mul, norm_real]
    exact mul_le_mul_of_nonneg_right (hCb n t ht.le (X - y)) (norm_nonneg _)
  have hI (n : ℕ) : Integrable (fun y ↦ C n * ‖g y‖) := hinit.norm.const_mul _
  have hEq := iteratedDeriv_integral_eq_of_domination (ν := volume) (U := Ioi 1) isOpen_Ioi hm
    (fun n ↦ ⟨_, hI n, Eventually.of_forall fun y t ht ↦ hB n t ht y⟩)
    (fun n ↦ Eventually.of_forall fun y t ht ↦
      (hasDerivAt_causalHeatJet n t (X - y) (fun h ↦ by linarith [show 1 < t from ht])).mul_const _)
  have hval {t : ℝ} (ht : 0 < t) : (∫ y, F 0 t y) = (heatFlow t g X : ℂ) := by
    rw [heatFlow, ← integral_complex_ofReal]
    simp only [F, causalHeatJet_zero_of_pos ht, ofReal_mul]
  let B := ∫ y, C n * ‖g y‖
  have hB₀ : 0 ≤ B := integral_nonneg fun y ↦ mul_nonneg (hC n) (norm_nonneg _)
  refine ⟨B, hB₀, fun t ht ↦ ?_⟩
  have ht' : 1 < t := by linarith
  have hNear : (fun s ↦ ∫ y, F 0 s y) =ᶠ[𝓝 t] fun s ↦ (heatFlow s g X : ℂ) :=
    (show ∀ᶠ s : ℝ in 𝓝 t, 0 < s from Ioi_mem_nhds (by linarith)).mono fun _ hs ↦ hval hs
  refine ⟨?_, ?_⟩
  · rw [← hNear.iteratedDeriv_eq n, (hEq n).1 (show t ∈ Ioi 1 from ht')]
    exact norm_integral_le_of_norm_le (hI n) (Eventually.of_forall (hB n t ht'))
  · exact (hEq n).2 t ht' |>.congr_of_eventuallyEq (hNear.symm.iteratedDeriv n)

theorem iteratedDeriv_sourceHeatFlow_bound {source : ℝ → ℝ → ℝ} {X U₀ M : ℝ}
    (hU₀ : 0 ≤ U₀) (hM : 0 ≤ M) (hSourceMeas : Measurable (Function.uncurry source))
    (hSupport : ∀ s > 0, ∀ y ∉ Icc 0 U₀, source s y = 0)
    (hSourceBound : ∀ s y, ‖source s y‖ ≤ M * Real.exp s)
    {d : ℝ} (hd : 0 < d)
    (hSep : ∀ᶠ s in atTop, ∀ y, source s y ≠ 0 → d ≤ |X - y|) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t in atTop,
      ‖iteratedDeriv n (fun u : ℝ ↦
        ((∫ s in Ioo (0 : ℝ) u, heatFlow (u - s) (source s) X) : ℂ)) t‖ ≤
        C * Real.exp t ∧
      DifferentiableAt ℝ (iteratedDeriv n (fun u : ℝ ↦
        ((∫ s in Ioo (0 : ℝ) u, heatFlow (u - s) (source s) X) : ℂ))) t := by
  obtain ⟨T, hLarge⟩ := eventually_atTop.mp hSep
  choose C hC hCb using fun n ↦ causalHeatJet_bound_of_time n (ε := 1) zero_lt_one
  choose D hD hDb using fun n ↦ causalHeatJet_bound_of_space n hd
  let B (n : ℕ) := max (C n) (D n) * M
  have hB₀ (n : ℕ) : 0 ≤ B n := mul_nonneg ((hC n).trans (le_max_left _ _)) hM
  refine ⟨B n * U₀ * Real.exp 1, by positivity [hB₀ n, hU₀], ?_⟩
  filter_upwards [eventually_ge_atTop (T + 2), eventually_ge_atTop (2 : ℝ)] with t ht ht₂
  let U := Ioo (t - 1) (t + 1)
  have htU : t ∈ U := ⟨by linarith, by linarith⟩
  have hU : IsOpen U := isOpen_Ioo
  let J := Ioo (0 : ℝ) (t + 1)
  let K := Icc (0 : ℝ) U₀
  let ν := (volume.restrict J).prod (volume.restrict K)
  have hK : IsFiniteMeasure (volume.restrict K) := ⟨by simp [K]⟩
  let F (n : ℕ) (u : ℝ) (q : ℝ × ℝ) :=
    causalHeatJet n (u - q.1) (X - q.2) * (source q.1 q.2 : ℂ)
  have hFn (j : ℕ) (u : ℝ) : Measurable (F j u) := by
    have hprod : Measurable (fun q : ℝ × ℝ ↦ (u - q.1, X - q.2)) := by fun_prop
    have hKern : Measurable fun q : ℝ × ℝ ↦ causalHeatJet j (u - q.1) (X - q.2) :=
      (measurable_causalHeatJet j).comp hprod
    exact hKern.mul (continuous_ofReal.measurable.comp hSourceMeas)
  have hnorm (j : ℕ) (q : ℝ × ℝ) (hq : q ∈ J ×ˢ K) (u : ℝ) (hu : u ∈ U) :
      ‖F j u q‖ ≤ B j * Real.exp q.1 := by
    change ‖causalHeatJet j (u - q.1) (X - q.2) * (source q.1 q.2 : ℂ)‖ ≤ _
    by_cases hs : source q.1 q.2 ≠ 0
    · have hjet : ‖causalHeatJet j (u - q.1) (X - q.2)‖ ≤ max (C j) (D j) := by
        by_cases hqT : T ≤ q.1
        · exact (hDb j _ _ (hLarge q.1 hqT q.2 hs)).trans (le_max_right _ _)
        · have hlag : 1 ≤ u - q.1 := by linarith [hu.1, lt_of_not_ge hqT]
          exact (hCb j _ hlag _).trans (le_max_left _ _)
      rw [norm_mul, norm_real]
      dsimp only [B]
      rw [mul_assoc]
      exact mul_le_mul hjet (hSourceBound q.1 q.2) (norm_nonneg _) ((hC j).trans (le_max_left _ _))
    · rw [not_ne_iff.mp hs, ofReal_zero, mul_zero, norm_zero]
      exact mul_nonneg (hB₀ j) (Real.exp_nonneg _)
  have hdiff (j : ℕ) (q : ℝ × ℝ) (u : ℝ) (hu : u ∈ U) :
      HasDerivAt (fun x ↦ F j x q) (F (j + 1) u q) u := by
    by_cases hs : source q.1 q.2 ≠ 0
    · have hz : u - q.1 = 0 → X - q.2 ≠ 0 := by
        intro htime he
        have htq : T ≤ q.1 := by linarith [hu.1]
        have hsep := hLarge q.1 htq q.2 hs
        rw [he, abs_zero] at hsep
        exact (not_le.mpr hd) hsep
      have harg : HasDerivAt (fun z : ℝ ↦ z - q.1) 1 u := (hasDerivAt_id u).sub_const q.1
      have h := (hasDerivAt_causalHeatJet j (u - q.1) (X - q.2) hz).scomp u harg
      simpa only [F, Function.comp_def, one_smul] using h.mul_const (source q.1 q.2 : ℂ)
    · simpa only [F, not_ne_iff.mp hs, ofReal_zero, mul_zero] using
        hasDerivAt_const u (0 : ℂ)
  have hW : Integrable (fun q : ℝ × ℝ ↦ Real.exp q.1) ν := by
    have hh : IntegrableOn Real.exp J := (Real.continuous_exp.continuousOn.integrableOn_Icc
      (a := 0) (b := t + 1)).mono_set Ioo_subset_Icc_self
    exact hh.comp_fst _
  have hν : ∀ᵐ q ∂ν, q ∈ J ×ˢ K := by
    dsimp only [ν]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)
  have hFint (j : ℕ) {u : ℝ} (hu : u ∈ U) : Integrable (F j u) ν :=
    (hW.const_mul (B j)).mono' (hFn j u).aestronglyMeasurable (hν.mono fun q hq ↦ hnorm j q hq u hu)
  have hEq := iteratedDeriv_integral_eq_of_domination hU (fun j u ↦ (hFn j u).aestronglyMeasurable)
    (fun j ↦ ⟨_, hW.const_mul (B j), hν.mono fun q hq u hu ↦ hnorm j q hq u hu⟩)
    (fun j ↦ Eventually.of_forall fun q u hu ↦ hdiff j q u hu)
  have hval {u : ℝ} (hu : u ∈ U) : (∫ q, F 0 u q ∂ν) =
      ((∫ s in Ioo (0 : ℝ) u, heatFlow (u - s) (source s) X) : ℂ) := by
    dsimp only [ν]
    rw [integral_prod _ (hFint 0 hu)]
    have hcut : (∫ s in Ioo (0 : ℝ) u, ∫ y in K, F 0 u (s, y)) =
        ∫ s in J, ∫ y in K, F 0 u (s, y) := by
      symm
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
        (Ioo_subset_Ioo_right hu.2.le) ?_
      intro s hs
      have hsu : u ≤ s := le_of_not_gt fun h ↦ hs.2 ⟨hs.1.1, h⟩
      simp only [F, causalHeatJet_of_nonpos _ (sub_nonpos.mpr hsu), zero_mul, integral_zero]
    rw [← hcut]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hlag : 0 < u - s := sub_pos.mpr hs.2
    rw [heatFlow, ← integral_complex_ofReal]
    simp only [F, causalHeatJet_zero_of_pos hlag, ofReal_mul]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    rw [hSupport s hs.1 y hy, ofReal_zero, mul_zero]
  have hNU : ∀ᶠ u : ℝ in 𝓝 t, u ∈ U := hU.mem_nhds htU
  have hNear : (fun u ↦ ∫ q, F 0 u q ∂ν) =ᶠ[𝓝 t] fun u : ℝ ↦
      ((∫ s in Ioo (0 : ℝ) u, heatFlow (u - s) (source s) X) : ℂ) :=
    hNU.mono fun _ hu ↦ hval hu
  refine ⟨?_, (hEq n).2 t htU |>.congr_of_eventuallyEq (hNear.symm.iteratedDeriv n)⟩
  rw [← hNear.iteratedDeriv_eq n, (hEq n).1 htU]
  refine (norm_integral_le_of_norm_le (hW.const_mul (B n)) (hν.mono fun q hq ↦
    hnorm n q hq t htU)).trans ?_
  dsimp only [ν]
  rw [integral_const_mul, integral_fun_fst]
  have hK' : (volume.restrict K).real univ = U₀ := by
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, ← Measure.real,
      Real.volume_real_Icc_of_le hU₀, sub_zero]
  rw [hK', smul_eq_mul]
  have hJ' : (∫ s in J, Real.exp s) = Real.exp (t + 1) - 1 := by
    dsimp only [J]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : 0 ≤ t + 1),
      integral_exp, Real.exp_zero]
  rw [hJ', Real.exp_add]
  nlinarith [mul_nonneg (hB₀ n) hU₀]

theorem eventually_iteratedDeriv_sub_mul {f g : ℝ → ℂ} (c : ℂ)
    (hf : ∀ n : ℕ, ∀ᶠ t : ℝ in atTop, DifferentiableAt ℝ (iteratedDeriv n f) t)
    (hg : ∀ n : ℕ, ∀ᶠ t : ℝ in atTop, DifferentiableAt ℝ (iteratedDeriv n g) t) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, iteratedDeriv n (fun s ↦ f s - c * g s) t =
      iteratedDeriv n f t - c * iteratedDeriv n g t := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨T, hT⟩ := eventually_atTop.mp ih
    filter_upwards [eventually_gt_atTop T, hf n, hg n] with t ht hft hgt
    have hN : ∀ᶠ s in 𝓝 t, T < s := Ioi_mem_nhds ht
    have hEq : (iteratedDeriv n (fun s ↦ f s - c * g s)) =ᶠ[𝓝 t]
        fun s ↦ iteratedDeriv n f s - c * iteratedDeriv n g s := hN.mono fun s hs ↦ hT s hs.le
    simp only [iteratedDeriv_succ]
    exact hEq.deriv_eq.trans (hft.hasDerivAt.sub (hgt.hasDerivAt.const_mul c)).deriv

end AmericanPut.Analysis
