import AmericanPut.Analysis.HeatGaussianTimeJets
import AmericanPut.Analysis.OddGapIdentity
import AmericanPut.Analysis.PriceNormalization
import AmericanPut.Analysis.PremiumGapInputs
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Time derivatives of the perpetual-minus-finite price on a tail

Far enough after expiry the strip source lies a fixed positive distance
from the observation stock. Causal Gaussian time derivatives then pass
under the mild heat integrals and satisfy exponential growth bounds.
-/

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

private theorem iteratedDeriv_initialHeatFlow_bound (p : Parameters) (X : ℝ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ 2,
      ‖iteratedDeriv n (fun s : ℝ ↦ (heatFlow s (initialHeatDensity p) X : ℂ)) t‖ ≤ C ∧
      DifferentiableAt ℝ (iteratedDeriv n (fun s : ℝ ↦ (heatFlow s (initialHeatDensity p) X : ℂ))) t := by
  let F (n : ℕ) (t y : ℝ) := causalHeatJet n t (X - y) * (initialHeatDensity p y : ℂ)
  have hinit : Integrable (initialHeatDensity p) := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      (weightedInitialHeat_integrable (p := p) (z := 0) (by norm_num))
  have hm (n : ℕ) (t : ℝ) : AEStronglyMeasurable (F n t) volume := by
    have hxy : Measurable (fun y : ℝ ↦ (t, X - y)) := by fun_prop
    have hK : Measurable (fun y : ℝ ↦ causalHeatJet n t (X - y)) := (measurable_causalHeatJet n).comp hxy
    exact hK.aestronglyMeasurable.mul (continuous_ofReal.aestronglyMeasurable.comp_aemeasurable
      hinit.aemeasurable)
  choose C hC hCb using fun n ↦ causalHeatJet_bound_of_time n (ε := 1) zero_lt_one
  have hB (n : ℕ) (t : ℝ) (ht : 1 < t) (y : ℝ) :
      ‖F n t y‖ ≤ C n * ‖initialHeatDensity p y‖ := by
    dsimp only [F]
    rw [norm_mul, norm_real]
    exact mul_le_mul_of_nonneg_right (hCb n t ht.le (X - y)) (norm_nonneg _)
  have hI (n : ℕ) : Integrable (fun y ↦ C n * ‖initialHeatDensity p y‖) := hinit.norm.const_mul _
  have hEq := iteratedDeriv_integral_eq_of_domination (ν := volume) (U := Ioi 1) isOpen_Ioi hm
    (fun n ↦ ⟨_, hI n, Eventually.of_forall fun y t ht ↦ hB n t ht y⟩)
    (fun n ↦ Eventually.of_forall fun y t ht ↦
      (hasDerivAt_causalHeatJet n t (X - y) (fun h ↦ by linarith [show 1 < t from ht])).mul_const _)
  have hval {t : ℝ} (ht : 0 < t) : (∫ y, F 0 t y) = (heatFlow t (initialHeatDensity p) X : ℂ) := by
    rw [heatFlow, ← integral_complex_ofReal]
    simp only [F, causalHeatJet_zero_of_pos ht, ofReal_mul]
  let B := ∫ y, C n * ‖initialHeatDensity p y‖
  have hB₀ : 0 ≤ B := integral_nonneg fun y ↦ mul_nonneg (hC n) (norm_nonneg _)
  refine ⟨B, hB₀, fun t ht ↦ ?_⟩
  have ht' : 1 < t := by linarith
  have hNear : (fun s ↦ ∫ y, F 0 s y) =ᶠ[𝓝 t] fun s ↦ (heatFlow s (initialHeatDensity p) X : ℂ) :=
    (show ∀ᶠ s : ℝ in 𝓝 t, 0 < s from Ioi_mem_nhds (by linarith)).mono fun _ hs ↦ hval hs
  refine ⟨?_, ?_⟩
  · rw [← hNear.iteratedDeriv_eq n, (hEq n).1 (show t ∈ Ioi 1 from ht')]
    exact norm_integral_le_of_norm_le (hI n) (Eventually.of_forall (hB n t ht'))
  · exact (hEq n).2 t ht' |>.congr_of_eventuallyEq (hNear.symm.iteratedDeriv n)

private theorem stripSource_zero_outside_space {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s y : ℝ} (hy : y ∉ Icc 0 (mu p)) :
    heatStripSource p b s y = 0 := by
  unfold heatStripSource
  have hnot : y ∉ Ioc (mu p - extendedBoundaryGap p b s) (mu p) := by
    intro h
    exact hy ⟨(sub_nonneg.mpr (extendedBoundaryGap_mem_Icc hb s).2).trans h.1.le, h.2⟩
  exact indicator_of_notMem hnot _

private theorem stripSource_norm_bound {p : Parameters} {b : ℝ → ℝ} {s y : ℝ}
    (hy : y ∈ Icc 0 (mu p)) : ‖heatStripSource p b s y‖ ≤ Real.exp (|rho p| * mu p) * Real.exp s := by
  unfold heatStripSource
  by_cases h : y ∈ Ioc (mu p - extendedBoundaryGap p b s) (mu p)
  · rw [indicator_of_mem h, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add,
      Real.exp_le_exp]
    have hρ : rho p * y ≤ |rho p| * mu p :=
      (mul_le_mul_of_nonneg_right (le_abs_self (rho p)) hy.1).trans
        (mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _))
    linarith
  · rw [indicator_of_notMem h, norm_zero]
    positivity

private theorem eventually_gap_lt_of_exponential_bound {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ s in atTop, extendedBoundaryGap p b s < d := by
  obtain ⟨hMass, _⟩ := normalizedGapInputs_of_isExerciseBoundary hb
  obtain ⟨M, _, hdec⟩ := exists_exponential_bound_of_integrable_extendedBoundaryGap hb hMass
  have ht : Tendsto (fun s : ℝ ↦ M * Real.exp (-s)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul M
  filter_upwards [ht.eventually_lt tendsto_const_nhds hd, eventually_gt_atTop (0 : ℝ)] with s hs hs₀
  exact (le_abs_self _).trans_lt ((hdec s hs₀).trans_lt hs)

private theorem iteratedDeriv_stripHeatFlow_bound {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {X : ℝ} (hX : X < mu p) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t in atTop,
      ‖iteratedDeriv n (fun u : ℝ ↦
        ((∫ s in Ioo (0 : ℝ) u, heatFlow (u - s) (heatStripSource p b s) X) : ℂ)) t‖ ≤
        C * Real.exp t ∧
      DifferentiableAt ℝ (iteratedDeriv n (fun u : ℝ ↦
        ((∫ s in Ioo (0 : ℝ) u, heatFlow (u - s) (heatStripSource p b s) X) : ℂ))) t := by
  let d := (mu p - X) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hX)
  obtain ⟨T, hLarge⟩ := eventually_atTop.mp (eventually_gap_lt_of_exponential_bound hb hd)
  choose C hC hCb using fun n ↦ causalHeatJet_bound_of_time n (ε := 1) zero_lt_one
  choose D hD hDb using fun n ↦ causalHeatJet_bound_of_space n hd
  let B (n : ℕ) := max (C n) (D n) * Real.exp (|rho p| * mu p)
  have hB₀ (n : ℕ) : 0 ≤ B n := mul_nonneg ((hC n).trans (le_max_left _ _)) (Real.exp_nonneg _)
  refine ⟨B n * mu p * Real.exp 1, by positivity [hB₀ n, mu_pos p], ?_⟩
  filter_upwards [eventually_ge_atTop (T + 2), eventually_ge_atTop (2 : ℝ)] with t ht ht₂
  let U := Ioo (t - 1) (t + 1)
  have htU : t ∈ U := ⟨by linarith, by linarith⟩
  have hU : IsOpen U := isOpen_Ioo
  let J := Ioo (0 : ℝ) (t + 1)
  let K := Icc (0 : ℝ) (mu p)
  let ν := (volume.restrict J).prod (volume.restrict K)
  have hK : IsFiniteMeasure (volume.restrict K) := ⟨by simp [K]⟩
  let F (n : ℕ) (u : ℝ) (q : ℝ × ℝ) :=
    causalHeatJet n (u - q.1) (X - q.2) * (heatStripSource p b q.1 q.2 : ℂ)
  have hFn (j : ℕ) (u : ℝ) : Measurable (F j u) := by
    have hprod : Measurable (fun q : ℝ × ℝ ↦ (u - q.1, X - q.2)) := by fun_prop
    have hKern : Measurable fun q : ℝ × ℝ ↦ causalHeatJet j (u - q.1) (X - q.2) :=
      (measurable_causalHeatJet j).comp hprod
    exact hKern.mul (continuous_ofReal.measurable.comp (measurable_heatStripSource hb))
  have hnorm (j : ℕ) (q : ℝ × ℝ) (hq : q ∈ J ×ˢ K) (u : ℝ) (hu : u ∈ U) :
      ‖F j u q‖ ≤ B j * Real.exp q.1 := by
    change ‖causalHeatJet j (u - q.1) (X - q.2) * (heatStripSource p b q.1 q.2 : ℂ)‖ ≤ _
    by_cases hs : q.2 ∈ Ioc (mu p - extendedBoundaryGap p b q.1) (mu p)
    · have hjet : ‖causalHeatJet j (u - q.1) (X - q.2)‖ ≤ max (C j) (D j) := by
        by_cases hqT : T ≤ q.1
        · have hsep : d ≤ |X - q.2| := by
            have hg := hLarge q.1 hqT
            have hy := hs.1
            have hh : d ≤ q.2 - X := by dsimp [d] at *; linarith
            exact hh.trans (by rw [← neg_sub]; exact neg_le_abs _)
          exact (hDb j _ _ hsep).trans (le_max_right _ _)
        · have hlag : 1 ≤ u - q.1 := by linarith [hu.1, lt_of_not_ge hqT]
          exact (hCb j _ hlag _).trans (le_max_left _ _)
      rw [norm_mul, norm_real]
      dsimp only [B]
      rw [mul_assoc]
      exact mul_le_mul hjet (stripSource_norm_bound hq.2) (norm_nonneg _) ((hC j).trans (le_max_left _ _))
    · rw [heatStripSource, indicator_of_notMem hs, ofReal_zero, mul_zero, norm_zero]
      exact mul_nonneg (hB₀ j) (Real.exp_nonneg _)
  have hdiff (j : ℕ) (q : ℝ × ℝ) (u : ℝ) (hu : u ∈ U) :
      HasDerivAt (fun x ↦ F j x q) (F (j + 1) u q) u := by
    by_cases hs : q.2 ∈ Ioc (mu p - extendedBoundaryGap p b q.1) (mu p)
    · have hz : u - q.1 = 0 → X - q.2 ≠ 0 := by
        intro htime
        have htq : T ≤ q.1 := by linarith [hu.1]
        have hg := hLarge q.1 htq
        have hy := hs.1
        have hx' : X < q.2 := by dsimp [d] at *; linarith
        exact (sub_neg.mpr hx').ne
      have harg : HasDerivAt (fun z : ℝ ↦ z - q.1) 1 u := (hasDerivAt_id u).sub_const q.1
      have h := (hasDerivAt_causalHeatJet j (u - q.1) (X - q.2) hz).scomp u harg
      simpa only [F, Function.comp_def, one_smul] using h.mul_const (heatStripSource p b q.1 q.2 : ℂ)
    · simpa only [F, heatStripSource, indicator_of_notMem hs, ofReal_zero, mul_zero] using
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
      ((∫ s in Ioo (0 : ℝ) u, heatFlow (u - s) (heatStripSource p b s) X) : ℂ) := by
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
    rw [stripSource_zero_outside_space hb hy, ofReal_zero, mul_zero]
  have hNU : ∀ᶠ u : ℝ in 𝓝 t, u ∈ U := hU.mem_nhds htU
  have hNear : (fun u ↦ ∫ q, F 0 u q ∂ν) =ᶠ[𝓝 t] fun u : ℝ ↦
      ((∫ s in Ioo (0 : ℝ) u, heatFlow (u - s) (heatStripSource p b s) X) : ℂ) :=
    hNU.mono fun _ hu ↦ hval hu
  refine ⟨?_, (hEq n).2 t htU |>.congr_of_eventuallyEq (hNear.symm.iteratedDeriv n)⟩
  rw [← hNear.iteratedDeriv_eq n, (hEq n).1 htU]
  refine (norm_integral_le_of_norm_le (hW.const_mul (B n)) (hν.mono fun q hq ↦
    hnorm n q hq t htU)).trans ?_
  dsimp only [ν]
  rw [integral_const_mul, integral_fun_fst]
  have hK' : (volume.restrict K).real univ = mu p := by
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, ← Measure.real,
      Real.volume_real_Icc_of_le (mu_pos p).le, sub_zero]
  rw [hK', smul_eq_mul]
  have hJ' : (∫ s in J, Real.exp s) = Real.exp (t + 1) - 1 := by
    dsimp only [J]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : 0 ≤ t + 1),
      integral_exp, Real.exp_zero]
  rw [hJ', Real.exp_add]
  nlinarith [mul_nonneg (hB₀ n) (mu_pos p).le]

private theorem eventually_iteratedDeriv_sub_mul {f g : ℝ → ℂ} (c : ℂ)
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

/-- Each time derivative of the normalized perpetual-minus-finite price at a
fixed stock above the perpetual threshold is bounded by a multiple of `exp t`
on a positive-maturity tail. -/
theorem heatPremiumDifference_tail_derivative_bound {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {X : ℝ} (hX : X < mu p) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t in atTop,
      ‖iteratedDeriv n (fun s : ℝ ↦ (heatPremiumDifference p b s X : ℂ)) t‖ ≤ C * Real.exp t := by
  let f := fun s : ℝ ↦ (heatFlow s (initialHeatDensity p) X : ℂ)
  let g := fun u : ℝ ↦ ((∫ s in Ioo (0 : ℝ) u, heatFlow (u - s) (heatStripSource p b s) X) : ℂ)
  let c : ℂ := ((1 - rho p ^ 2 : ℝ) : ℂ)
  let V := fun s : ℝ ↦ (heatPremiumDifference p b s X : ℂ)
  choose A hA hAb using iteratedDeriv_initialHeatFlow_bound p X
  choose B hB hBb using iteratedDeriv_stripHeatFlow_bound hb hX
  have hf (m : ℕ) : ∀ᶠ t in atTop, DifferentiableAt ℝ (iteratedDeriv m f) t :=
    (eventually_ge_atTop (2 : ℝ)).mono fun t ht ↦ (hAb m t ht).2
  have hg (m : ℕ) : ∀ᶠ t in atTop, DifferentiableAt ℝ (iteratedDeriv m g) t :=
    (hBb m).mono fun _ h ↦ h.2
  have hLinear := eventually_iteratedDeriv_sub_mul c hf hg n
  refine ⟨A n + ‖c‖ * B n, add_nonneg (hA n) (mul_nonneg (norm_nonneg c) (hB n)), ?_⟩
  filter_upwards [hLinear, eventually_ge_atTop (2 : ℝ), hBb n] with t hL ht hGt
  have hN : ∀ᶠ s : ℝ in 𝓝 t, 0 < s := Ioi_mem_nhds (by linarith)
  have hNear : V =ᶠ[𝓝 t] fun s ↦ f s - c * g s := by
    filter_upwards [hN] with s hs
    simpa only [V, f, c, g, ofReal_sub, ofReal_mul, ← integral_complex_ofReal] using
      congrArg Complex.ofReal ((heatPremiumDifference_satisfiesMildHeatBalance hb).2 s hs X)
  change ‖iteratedDeriv n V t‖ ≤ _
  rw [hNear.iteratedDeriv_eq n, hL]
  have hE : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr (by linarith)
  calc
    _ ≤ ‖iteratedDeriv n f t‖ + ‖c‖ * ‖iteratedDeriv n g t‖ := by
      rw [← norm_mul]
      exact norm_sub_le _ _
    _ ≤ A n * Real.exp t + ‖c‖ * (B n * Real.exp t) := by
      exact add_le_add ((hAb n t ht).1.trans (le_mul_of_one_le_right (hA n) hE))
        (mul_le_mul_of_nonneg_left hGt.1 (norm_nonneg c))
    _ = _ := by ring

/-- The normalized difference is continuous at all nonnegative maturities. -/
theorem continuousOn_heatPremiumDifference_time {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (X : ℝ) :
    ContinuousOn (fun t : ℝ ↦ (heatPremiumDifference p b t X : ℂ)) (Ici 0) := by
  have hp : ContinuousOn (fun t ↦ heatPremiumPutWithExpiry p b t X) (Ici 0) :=
    (continuousOn_heatPremiumPutWithExpiry hb).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ h ↦ ⟨h, mem_univ _⟩)
  have hInf : Continuous (fun t ↦ heatPerpetualPut p t X) := by unfold heatPerpetualPut; fun_prop
  exact continuous_ofReal.comp_continuousOn (hInf.continuousOn.sub hp)

set_option maxHeartbeats 600000 in
/-- Once the stock is in continuation the fixed-stock heat price difference
inherits analyticity from the premium price. -/
theorem heatPremiumDifference_tail_analytic {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hA : AnalyticOnNhd ℝ b (Ioi 0)) {X : ℝ} (hX : X < mu p) :
    ∀ᶠ t : ℝ in atTop, AnalyticAt ℝ (fun u ↦ heatPremiumDifference p b u X) t := by
  have hS : perpetualBoundary p < heatStock p X := by
    rw [← heatStock_mu p]
    exact heatStock_strictAnti p hX
  have hPrice := analyticOnNhd_premiumPut_continuation hb hA (heatStock p X)
  have htime : Tendsto (fun t : ℝ ↦ t / timeScale p) atTop atTop := by
    refine tendsto_atTop.mpr fun S ↦ ?_
    exact (eventually_ge_atTop (S * timeScale p)).mono fun _ h ↦ (le_div_iff₀ (timeScale_pos p)).mpr h
  filter_upwards [htime.eventually (eventually_mem_continuationMaturities hb hS),
    eventually_gt_atTop (0 : ℝ)] with t ht ht₀
  have hScale : AnalyticAt ℝ (fun t : ℝ ↦ t / timeScale p) t := by fun_prop
  have hp : AnalyticAt ℝ (fun u ↦ premiumPut p b (heatStock p X) (u / timeScale p)) t :=
    (hPrice _ ht).comp (f := fun u : ℝ ↦ u / timeScale p) (g := premiumPut p b (heatStock p X)) hScale
  have hf : AnalyticAt ℝ (fun u ↦ heatPremiumPut p b u X) t := by
    unfold heatPremiumPut
    exact (analyticAt_rexp.comp (analyticAt_id.add analyticAt_const)).mul (hp.div_const (c := p.strike))
  have hg : AnalyticAt ℝ (fun u ↦ heatPerpetualPut p u X) t :=
    analyticAt_rexp.mul analyticAt_const
  refine (hg.sub hf).congr ?_
  filter_upwards [Ioi_mem_nhds ht₀] with u hu
  exact (heatPremiumDifference_of_pos hu X).symm

theorem heatPremiumDifference_tail_smooth {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hA : AnalyticOnNhd ℝ b (Ioi 0)) {X : ℝ} (hX : X < mu p) :
    ∀ᶠ t : ℝ in atTop, ContDiffAt ℝ ∞ (fun u ↦ (heatPremiumDifference p b u X : ℂ)) t :=
  (heatPremiumDifference_tail_analytic hb hA hX).mono fun _ ht ↦
    ((Complex.ofRealCLM.analyticAt _).comp ht).contDiffAt

end AmericanPut.Analysis
