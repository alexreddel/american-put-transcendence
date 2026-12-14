import AmericanPut.Analysis.DirichletHeatInitial
import Mathlib.Analysis.Complex.Liouville

/-!
# Time derivatives of the causal heat kernel

The zero extension of each time derivative is smooth across zero lag at
positive spatial distance. Cauchy estimates control the derivatives when
the lag or the spatial distance is bounded below.
-/

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory Metric Set
open scoped Topology

noncomputable def causalHeatJet (n : ℕ) (t x : ℝ) : ℂ :=
  if 0 < t then iteratedDeriv n (fun z : ℂ ↦ complexHeatGaussian z x) (t : ℂ) else 0

@[simp] theorem causalHeatJet_of_nonpos (n : ℕ) {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    causalHeatJet n t x = 0 := by simp [causalHeatJet, not_lt_of_ge ht]

@[simp] theorem causalHeatJet_zero_of_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    causalHeatJet 0 t x = (heatGaussian t x : ℂ) := by
  simp only [causalHeatJet, ite_eq_left ht, iteratedDeriv_zero, complexHeatGaussian_ofReal ht]

private theorem analyticAt_complexHeatGaussian_ofReal {t : ℝ} (ht : 0 < t) (x : ℝ) :
    AnalyticAt ℂ (fun z : ℂ ↦ complexHeatGaussian z x) (t : ℂ) := by
  apply analyticOnNhd_complexHeatGaussian (t + 1) x
  exact ⟨by simpa, by simp [abs_of_pos ht]⟩

private theorem hasDerivAt_causalHeatJet_of_pos (n : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ causalHeatJet n s x) (causalHeatJet (n + 1) t x) t := by
  have hA := (analyticAt_complexHeatGaussian_ofReal ht x).iterated_deriv n
  rw [← iteratedDeriv_eq_iterate] at hA
  have h := hA.differentiableAt.hasDerivAt.comp_ofReal
  have hEq : (fun s : ℝ ↦ causalHeatJet n s x) =ᶠ[𝓝 t] fun s : ℝ ↦
      iteratedDeriv n (fun z : ℂ ↦ complexHeatGaussian z x) (s : ℂ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact ite_eq_left (show 0 < s from hs)
  simpa only [causalHeatJet, ite_eq_left ht, iteratedDeriv_succ] using h.congr_of_eventuallyEq hEq

private theorem norm_causalHeatJet_positive (n : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ‖causalHeatJet n t x‖ ≤
      n.factorial * ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt (t / 2))⁻¹) /
        (t / 4) ^ n * Real.exp (-(x ^ 2 / (16 * t))) := by
  let r := t / 4
  have hr : 0 < r := by positivity
  have hball : closedBall (t : ℂ) r ⊆ timeSector (2 * t) := by
    intro z hz
    have hzn : ‖z - (t : ℂ)‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hz
    have him : |z.im| ≤ r := by
      simpa only [sub_im, ofReal_im, sub_zero] using (abs_im_le_norm (z - (t : ℂ))).trans hzn
    have hre : |z.re - t| ≤ r := by
      simpa only [sub_re, ofReal_re] using (abs_re_le_norm (z - (t : ℂ))).trans hzn
    rw [abs_le] at hre
    have hz₂ : ‖z‖ ≤ r + t := by
      have H := norm_add_le (z - (t : ℂ)) (t : ℂ)
      rw [sub_add_cancel, norm_real, Real.norm_eq_abs, abs_of_pos ht] at H
      exact H.trans (add_le_add_left hzn _)
    exact ⟨by dsimp [r] at *; linarith [hre.1], by dsimp [r] at *; linarith⟩
  have hA := analyticOnNhd_complexHeatGaussian (2 * t) x
  have hDC : DiffContOnCl ℂ (fun z : ℂ ↦ complexHeatGaussian z x) (ball (t : ℂ) r) :=
    ⟨hA.differentiableOn.mono (ball_subset_closedBall.trans hball),
      hA.continuousOn.mono (closure_ball_subset_closedBall.trans hball)⟩
  have hS (z : ℂ) (hz : z ∈ sphere (t : ℂ) r) :
      ‖complexHeatGaussian z x‖ ≤ ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt (t / 2))⁻¹) *
        Real.exp (-(x ^ 2 / (16 * t))) := by
    have hzn : ‖z - (t : ℂ)‖ ≤ r := (mem_sphere_iff_norm.mp hz).le
    have hlow : t / 2 ≤ ‖z‖ := by
      have H := norm_add_le ((t : ℂ) - z) z
      rw [sub_add_cancel, norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_sub_rev] at H
      dsimp [r] at *
      linarith
    have hhigh : ‖z‖ ≤ 2 * t := (hball (sphere_subset_closedBall hz)).2.le
    refine (norm_complexHeatGaussian_le (hball (sphere_subset_closedBall hz)) x).trans ?_
    refine mul_le_mul ?_ ?_ (Real.exp_nonneg _) (by positivity)
    · exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.mpr (half_pos ht))
        (Real.sqrt_le_sqrt hlow)) (by positivity)
    · apply Real.exp_le_exp.mpr
      have hz₀ : 0 < ‖z‖ := (half_pos ht).trans_le hlow
      have hden : 0 < 8 * ‖z‖ := by positivity
      have hinv := one_div_le_one_div_of_le hden (show 8 * ‖z‖ ≤ 16 * t by linarith)
      calc
        _ ≤ -(1 / (16 * t)) * x ^ 2 := by gcongr
        _ = _ := by ring
  unfold causalHeatJet
  rw [ite_eq_left ht]
  refine (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hDC hS).trans_eq ?_
  ring

/-- Positive time away from zero controls all time jets uniformly in space. -/
theorem causalHeatJet_bound_of_time (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ ε, ∀ x : ℝ, ‖causalHeatJet n t x‖ ≤ C := by
  let C : ℝ := n.factorial * ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt (ε / 2))⁻¹) / (ε / 4) ^ n
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun t ht x ↦ ?_⟩
  have ht₀ := hε.trans_le ht
  have hExp : Real.exp (-(x ^ 2 / (16 * t))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine (norm_causalHeatJet_positive n ht₀ x).trans
    (mul_le_of_le_one_right (by positivity) hExp |>.trans ?_)
  dsimp [C]
  gcongr

private theorem causalHeatJet_small_time (n : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ C ≥ (0 : ℝ), ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : ℝ, d ≤ |x| →
      ‖causalHeatJet n t x‖ ≤ C * t ^ 2 := by
  let a := d ^ 2 / 16
  have ha : 0 < a := by dsimp [a]; positivity
  let c := (Real.sqrt (4 * Real.pi))⁻¹
  let C : ℝ := n.factorial * (c * 2) * 4 ^ n * ((n + 3).factorial / a ^ (n + 3))
  have hC : 0 ≤ C := by dsimp [C, c]; positivity
  refine ⟨C, hC, fun t ht ht₁ x hx ↦ ?_⟩
  have hsqrt : t / 2 ≤ Real.sqrt (t / 2) := (Real.le_sqrt (by positivity) (by positivity)).mpr
    (by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁)])
  have hx₂ : d ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ hd.le hx 2
  have hExp : Real.exp (-(x ^ 2 / (16 * t))) ≤ Real.exp (-(a / t)) := by
    apply Real.exp_le_exp.mpr
    dsimp [a]
    rw [div_div]
    gcongr
  have hTaylor := Real.pow_div_factorial_le_exp (a / t) (div_nonneg ha.le ht.le) (n + 3)
  have hp : 0 < (a / t) ^ (n + 3) / ((n + 3).factorial : ℝ) := by positivity
  have hpow : Real.exp (-(a / t)) ≤ ((n + 3).factorial : ℝ) / a ^ (n + 3) * t ^ (n + 3) := by
    rw [Real.exp_neg]
    refine (inv_anti₀ hp hTaylor).trans_eq ?_
    rw [inv_div, div_pow, div_div_eq_mul_div, div_mul_eq_mul_div]
  calc
    _ ≤ n.factorial * (c * (t / 2)⁻¹) / (t / 4) ^ n *
        (((n + 3).factorial : ℝ) / a ^ (n + 3) * t ^ (n + 3)) := by
      refine (norm_causalHeatJet_positive n ht x).trans ?_
      gcongr
      exact hExp.trans hpow
    _ = C * t ^ 2 := by
      dsimp [C]
      rw [div_pow, pow_add, inv_div]
      field_simp [ht.ne', ha.ne']
      ring

/-- Spatial separation controls the causal kernel at every lag. -/
theorem causalHeatJet_bound_of_space (n : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ C ≥ (0 : ℝ), ∀ t x : ℝ, d ≤ |x| → ‖causalHeatJet n t x‖ ≤ C := by
  obtain ⟨C, hC, hsmall⟩ := causalHeatJet_small_time n hd
  obtain ⟨B, hB, hlarge⟩ := causalHeatJet_bound_of_time n (ε := 1) zero_lt_one
  refine ⟨max C B, hC.trans (le_max_left _ _), fun t x hx ↦ ?_⟩
  rcases le_or_gt t 0 with ht | ht
  · simpa only [causalHeatJet_of_nonpos n ht, norm_zero] using hC.trans (le_max_left C B)
  rcases le_or_gt t 1 with ht₁ | ht₁
  · exact ((hsmall t ht ht₁ x hx).trans
      (mul_le_of_le_one_right hC (pow_le_one₀ ht.le ht₁))).trans (le_max_left _ _)
  · exact (hlarge t ht₁.le x).trans (le_max_right _ _)

/-- A time jet differentiates to the next jet, including at zero lag if the
spatial argument is separated from the evaluation point. -/
theorem hasDerivAt_causalHeatJet (n : ℕ) (t x : ℝ) (h : t = 0 → x ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ causalHeatJet n s x) (causalHeatJet (n + 1) t x) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [causalHeatJet_of_nonpos _ ht.le]
    refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact causalHeatJet_of_nonpos n (show s < 0 from hs).le x
  · obtain ⟨C, hC, hsmall⟩ := causalHeatJet_small_time n (abs_pos.mpr (h rfl))
    rw [causalHeatJet_of_nonpos _ le_rfl, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' (a := fun s : ℝ ↦ C * |s|) ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with s hs
      rw [zero_add, causalHeatJet_of_nonpos _ le_rfl, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs]
      rcases le_or_gt s 0 with hs₀ | hs₀
      · rw [causalHeatJet_of_nonpos _ hs₀, norm_zero, mul_zero]
        positivity
      · rw [abs_of_pos hs₀, ← div_eq_inv_mul, div_le_iff₀ hs₀]
        simpa only [pow_two, mul_assoc] using hsmall s hs₀ hs.le x le_rfl
    · have hh : Continuous (fun s : ℝ ↦ C * |s|) := by fun_prop
      simpa using (hh.continuousAt.tendsto (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
  · exact hasDerivAt_causalHeatJet_of_pos n ht x

/-- Joint measurability follows by taking positive-lag difference quotients. -/
@[fun_prop] theorem measurable_causalHeatJet (n : ℕ) :
    Measurable (fun q : ℝ × ℝ ↦ causalHeatJet n q.1 q.2) := by
  induction n with
  | zero =>
    have he (q : ℝ × ℝ) : causalHeatJet 0 q.1 q.2 =
        if 0 < q.1 then (heatGaussian q.1 q.2 : ℂ) else 0 := by
      split_ifs with ht
      · exact causalHeatJet_zero_of_pos ht q.2
      · exact causalHeatJet_of_nonpos _ (le_of_not_gt ht) q.2
    simp_rw [he]
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
    unfold heatGaussian
    fun_prop
  | succ n ih =>
    let h (k : ℕ) := (1 : ℝ) / (k + 1)
    have hh : Tendsto h atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun k ↦ (by dsimp [h]; positivity : 0 < h k).ne'⟩
    let f (k : ℕ) (q : ℝ × ℝ) := if 0 < q.1 then
      (h k)⁻¹ • (causalHeatJet n (q.1 + h k) q.2 - causalHeatJet n q.1 q.2) else 0
    refine measurable_of_tendsto_metrizable (f := f) (fun k ↦ ?_) (tendsto_pi_nhds.mpr fun q ↦ ?_)
    · apply Measurable.ite (measurableSet_lt measurable_const measurable_fst) _ measurable_const
      have hk : Measurable (fun q : ℝ × ℝ ↦ (q.1 + h k, q.2)) := by fun_prop
      exact (measurable_const (a := (h k)⁻¹)).smul ((ih.comp hk).sub ih)
    · by_cases hq : 0 < q.1
      · simpa only [f, ite_eq_left hq, Function.comp_def] using
          (hasDerivAt_causalHeatJet_of_pos n hq q.2).tendsto_slope_zero.comp hh
      · simp only [f, ite_eq_right hq, causalHeatJet_of_nonpos _ (le_of_not_gt hq)]
        exact tendsto_const_nhds

end AmericanPut.Analysis
