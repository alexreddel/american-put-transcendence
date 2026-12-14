import AmericanPut.Analysis.ContinuationStep
import Mathlib.Analysis.Complex.Liouville

/-!
# Derivative estimates from local complex-time extensions

A complex extension on a fixed disk at each point of a time tail
gives uniform real derivative bounds. The exponential rescaling
costs only its value at the center and a constant depending on the radius.
-/

namespace AmericanPut.Analysis

open Complex Filter Metric Set
open scoped ContDiff Topology

private theorem iteratedDeriv_real_restrict {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (n : ℕ) :
    EqOn (iteratedDeriv n (fun t : ℝ ↦ f (t : ℂ)))
      (fun t : ℝ ↦ iteratedDeriv n f (t : ℂ)) (Complex.ofReal ⁻¹' U) := by
  induction n with
  | zero => exact fun _ _ ↦ rfl
  | succ n ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hOpen : IsOpen (Complex.ofReal ⁻¹' U) := hU.preimage Complex.continuous_ofReal
    have hd := (hf _ ht).iterated_deriv n
    rw [← iteratedDeriv_eq_iterate] at hd
    have he : iteratedDeriv n (fun t : ℝ ↦ f (t : ℂ)) =ᶠ[𝓝 t]
        fun t : ℝ ↦ iteratedDeriv n f (t : ℂ) := by
      filter_upwards [hOpen.mem_nhds ht] with x hx
      exact ih hx
    rw [he.deriv_eq, hd.differentiableAt.hasDerivAt.comp_ofReal.deriv, iteratedDeriv_succ]

/-- Positive-time local extensions give the analyticity used to propagate a
real differential equation along the positive time axis. -/
theorem analyticAt_real_of_complex_extension {u : ℝ → ℝ} {f : ℂ → ℂ} {t r : ℝ}
    (hr : 0 < r) (hf : AnalyticAt ℂ f (t : ℂ))
    (hEq : EqOn (fun x : ℝ ↦ (u x : ℂ)) (fun x ↦ f (x : ℂ)) (Ioo (t - r) (t + r))) :
    AnalyticAt ℝ u t := by
  have heq : u =ᶠ[𝓝 t] fun x ↦ (f (x : ℂ)).re := by
    filter_upwards [Ioo_mem_nhds (show t - r < t by linarith) (show t < t + r by linarith)]
      with x hx
    exact (congrArg Complex.re (hEq hx))
  exact (Complex.reCLM.analyticAt _ |>.comp
    (hf.restrictScalars.comp (Complex.ofRealCLM.analyticAt _))).congr heq.symm

/-- The Cauchy estimate for the exponentially rescaled real restriction of
a complex extension. The radius and bound may be chosen uniformly in time. -/
theorem norm_iteratedDeriv_scaledGap_le_of_extension {u : ℝ → ℝ} {f : ℂ → ℂ} {t r M : ℝ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (ball (t : ℂ) (2 * r)))
    (hM : ∀ z ∈ sphere (t : ℂ) r, ‖f z‖ ≤ M)
    (hEq : EqOn (fun x : ℝ ↦ (u x : ℂ)) (fun x ↦ f (x : ℂ)) (Ioo (t - r) (t + r)))
    (n : ℕ) :
    ‖iteratedDeriv n (scaledGap u) t‖ ≤ (n.factorial * Real.exp r * M / r ^ n) * Real.exp t := by
  let F : ℂ → ℂ := fun z ↦ Complex.exp z * f z
  have hF : AnalyticOnNhd ℂ F (ball (t : ℂ) (2 * r)) :=
    fun z hz ↦ analyticAt_cexp.mul (hf z hz)
  have hB : closedBall (t : ℂ) r ⊆ ball (t : ℂ) (2 * r) :=
    fun _ hz ↦ mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith))
  have he : scaledGap u =ᶠ[𝓝 t] fun x : ℝ ↦ F x := by
    filter_upwards [Ioo_mem_nhds (show t - r < t by linarith) (show t < t + r by linarith)]
      with x hx
    change Complex.exp (x : ℂ) * (u x : ℂ) = Complex.exp (x : ℂ) * f (x : ℂ)
    exact congrArg (Complex.exp (x : ℂ) * ·) (hEq hx)
  rw [he.iteratedDeriv_eq]
  have ht : (t : ℂ) ∈ ball (t : ℂ) (2 * r) := mem_ball_self (by positivity)
  rw [iteratedDeriv_real_restrict isOpen_ball hF n (show t ∈ Complex.ofReal ⁻¹' _ from ht)]
  have hDC : DiffContOnCl ℂ F (ball (t : ℂ) r) :=
    ⟨hF.differentiableOn.mono (ball_subset_closedBall.trans hB),
      hF.continuousOn.mono (closure_ball_subset_closedBall.trans hB)⟩
  have hbound : ∀ z ∈ sphere (t : ℂ) r, ‖F z‖ ≤ Real.exp (t + r) * M := by
    intro z hz
    have hz' : z.re ≤ t + r := by
      have hh := (re_le_norm (z - (t : ℂ))).trans (mem_sphere_iff_norm.mp hz).le
      simpa only [sub_re, ofReal_re, sub_le_iff_le_add, add_comm r t] using hh
    change ‖Complex.exp z * f z‖ ≤ _
    rw [norm_mul, norm_exp]
    exact mul_le_mul (Real.exp_le_exp.mpr hz') (hM z hz) (norm_nonneg _) (Real.exp_pos _).le
  refine (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hDC hbound).trans_eq ?_
  rw [Real.exp_add]
  ring

/-- Uniformly bounded holomorphic extensions on fixed-radius disks along
each positive time tail imply the smoothness and all derivative bounds
used by finite-cut inversion. -/
theorem scaledGap_regular_of_uniform_extensions (u : ℝ → ℝ)
    (hExt : ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∃ M ≥ 0, ∀ t : ℝ, ε ≤ t → ∃ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f (ball (t : ℂ) (2 * r)) ∧
      (∀ z ∈ sphere (t : ℂ) r, ‖f z‖ ≤ M) ∧
      EqOn (fun x : ℝ ↦ (u x : ℂ)) (fun x ↦ f (x : ℂ)) (Ioo (t - r) (t + r))) :
    AnalyticOnNhd ℝ u (Ioi 0) ∧
    (∀ t > 0, ContDiffAt ℝ ∞ (scaledGap u) t) ∧
    ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ t ≥ 1, ‖iteratedDeriv n (scaledGap u) t‖ ≤ N * Real.exp t := by
  have hu : AnalyticOnNhd ℝ u (Ioi 0) := by
    intro t ht
    obtain ⟨r, hr, M, hM, g⟩ := hExt t ht
    obtain ⟨f, hf, _, heq⟩ := g t le_rfl
    exact analyticAt_real_of_complex_extension hr (hf _ (mem_ball_self (by positivity))) heq
  refine ⟨hu, fun t ht ↦ ?_, fun n ↦ ?_⟩
  · have h : AnalyticAt ℝ (scaledGap u) t :=
      (analyticAt_cexp.restrictScalars.comp (Complex.ofRealCLM.analyticAt t)).mul
        ((Complex.ofRealCLM.analyticAt _).comp (hu t ht))
    exact h.contDiffAt
  · obtain ⟨r, hr, M, hM, g⟩ := hExt 1 zero_lt_one
    refine ⟨n.factorial * Real.exp r * M / r ^ n, by positivity, ?_⟩
    intro t ht
    obtain ⟨f, hf, hbound, hEq⟩ := g t ht
    exact norm_iteratedDeriv_scaledGap_le_of_extension hr hf hbound hEq n

/-- The log-normalized gap determines analyticity of the exercise level
at every positive original maturity. -/
theorem analyticOnNhd_boundary_of_extendedBoundaryGap {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hu : AnalyticOnNhd ℝ (extendedBoundaryGap p b) (Ioi 0)) :
    AnalyticOnNhd ℝ b (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  have hscale : AnalyticAt ℝ (fun s : ℝ ↦ timeScale p * s) t :=
    (analyticAt_const (v := timeScale p)).mul analyticAt_id
  have hgap : AnalyticAt ℝ (extendedBoundaryGap p b) (timeScale p * t) :=
    hu _ (mul_pos (timeScale_pos p) ht')
  have hA : AnalyticAt ℝ (fun s ↦ extendedBoundaryGap p b (timeScale p * s)) t :=
    hgap.comp hscale
  have h := analyticAt_const (v := perpetualBoundary p) |>.mul
    (analyticAt_rexp.comp (analyticAt_const (v := 1 + rho p) |>.mul hA))
  refine h.congr ?_
  filter_upwards [Ioi_mem_nhds ht'] with s hs
  have hs' : 0 < s := hs
  change perpetualBoundary p * Real.exp ((1 + rho p) *
    extendedBoundaryGap p b (timeScale p * s)) = b s
  rw [extendedBoundaryGap_eq (mul_nonneg (timeScale_pos p).le hs'.le)]
  exact (boundary_eq_exp_gap p b (hb.interior s hs').1).symm

end AmericanPut.Analysis
