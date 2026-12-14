import AmericanPut.Analysis.FourierSmoothing
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation on the smoothed Fourier line

At fixed positive scale every polynomially weighted Fourier integrand is integrable.
Differentiation under the integral multiplies each frequency by the corresponding
Laplace variable. The result applies to the smoothing of an integrable damped input.
-/

open Complex Filter MeasureTheory Set
open scoped Topology

namespace AmericanPut

/-- The spectral weight carrying `m` differentiations on the vertical line. -/
noncomputable def smoothedSpectralWeight (f : ℝ → ℂ) (q m : ℕ) (c h ξ : ℝ) : ℂ :=
  (laplaceFrequency c ξ) ^ m * (oneSidedLaplace f (laplaceFrequency c ξ) *
    smoothingMultiplier (momentKernel q) ((h : ℂ) * laplaceFrequency c ξ))

/-- The smoothed vertical integral with the `m`th power of the Laplace variable inserted. -/
noncomputable def smoothedSpectralIntegral (f : ℝ → ℂ) (q m : ℕ) (c h t : ℝ) : ℂ :=
  ∫ ξ : ℝ, Complex.exp (laplaceFrequency c ξ * t) * smoothedSpectralWeight f q m c h ξ

private theorem norm_exp_laplaceFrequency (c ξ t : ℝ) :
    ‖Complex.exp (laplaceFrequency c ξ * t)‖ = Real.exp (c * t) := by
  rw [norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  simp [laplaceFrequency, mul_re]

private theorem integrable_smoothedSpectralIntegrand {f : ℝ → ℂ} (q m : ℕ) (c h t : ℝ)
    (hh : 0 < h) (hf : Integrable (dampedPositive f c)) :
    Integrable (fun ξ : ℝ ↦ Complex.exp (laplaceFrequency c ξ * t) * smoothedSpectralWeight f q m c h ξ) := by
  have hi : Integrable (smoothedSpectralWeight f q m c h) :=
    integrable_smoothingSpectralWeight q m c h hh hf
  have hcont : Continuous (fun ξ : ℝ ↦ Complex.exp (laplaceFrequency c ξ * t)) := by
    unfold laplaceFrequency
    fun_prop
  exact hi.bdd_mul (c := Real.exp (c * t)) hcont.aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ (norm_exp_laplaceFrequency c ξ t).le)

/-- Fixed-scale differentiation under the vertical integral. -/
theorem hasDerivAt_smoothedSpectralIntegral {f : ℝ → ℂ} (q m : ℕ) (c h t : ℝ)
    (hh : 0 < h) (hf : Integrable (dampedPositive f c)) :
    HasDerivAt (smoothedSpectralIntegral f q m c h) (smoothedSpectralIntegral f q (m + 1) c h t) t := by
  let G (k : ℕ) (x ξ : ℝ) := Complex.exp (laplaceFrequency c ξ * x) * smoothedSpectralWeight f q k c h ξ
  let C := Real.exp (|c| * (|t| + 1))
  have hi (k : ℕ) (x : ℝ) : Integrable (G k x) := integrable_smoothedSpectralIntegrand q k c h x hh hf
  have hw : Integrable (smoothedSpectralWeight f q (m + 1) c h) :=
    integrable_smoothingSpectralWeight q (m + 1) c h hh hf
  have hd (x ξ : ℝ) : HasDerivAt (fun x ↦ G m x ξ) (G (m + 1) x ξ) x := by
    have hphase : HasDerivAt (fun v : ℝ ↦ Complex.exp (laplaceFrequency c ξ * (v : ℂ)))
        (Complex.exp (laplaceFrequency c ξ * x) * laplaceFrequency c ξ) x := by
      simpa only [ofReal_one, mul_one, id_eq] using
        ((hasDerivAt_id x).ofReal_comp.const_mul (laplaceFrequency c ξ)).cexp
    convert hphase.mul_const (smoothedSpectralWeight f q m c h ξ) using 1
    unfold G smoothedSpectralWeight
    rw [pow_succ]
    ring
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G m) (F' := G (m + 1)) (bound := fun ξ ↦ C * ‖smoothedSpectralWeight f q (m + 1) c h ξ‖)
    (Metric.ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun x ↦ (hi m x).aestronglyMeasurable) (hi m t)
    (hi (m + 1) t).aestronglyMeasurable ?_ (hw.norm.const_mul C)
    (Eventually.of_forall fun ξ x _ ↦ hd x ξ)).2
  apply Eventually.of_forall
  intro ξ x hx
  have hx' : |x - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  have habsx : |x| ≤ |t| + 1 := by
    have htriangle := abs_add_le (x - t) t
    rw [sub_add_cancel] at htriangle
    linarith
  have hcxt : c * x ≤ |c| * (|t| + 1) := by
    calc
      _ ≤ |c * x| := le_abs_self _
      _ = |c| * |x| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left habsx (abs_nonneg _)
  unfold G
  rw [norm_mul, norm_exp_laplaceFrequency]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcxt) (norm_nonneg _)

/-- The `m`th derivative of the basic smoothed vertical integral equals the weight-`m`
vertical integral. -/
theorem iteratedDeriv_smoothedSpectralIntegral {f : ℝ → ℂ} (q m : ℕ) (c h : ℝ)
    (hh : 0 < h) (hf : Integrable (dampedPositive f c)) :
    iteratedDeriv m (smoothedSpectralIntegral f q 0 c h) = smoothedSpectralIntegral f q m c h := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    exact (hasDerivAt_smoothedSpectralIntegral q m c h t hh hf).deriv

/-- All derivatives of the fixed-scale smoothed average are represented by the same vertical
integral with the appropriate power of the Laplace variable. -/
theorem iteratedDeriv_smoothed_average {f : ℝ → ℂ} (q m : ℕ) (c h t : ℝ)
    (hh : 0 < h) (ht : h < t) (hf : Integrable (dampedPositive f c)) :
    iteratedDeriv m (fun t : ℝ ↦ ∫ v : ℝ, (momentKernel q v : ℂ) * f (t + h * v)) t =
      smoothedSpectralIntegral f q m c h t := by
  have heq : (fun t : ℝ ↦ ∫ v : ℝ, (momentKernel q v : ℂ) * f (t + h * v)) =ᶠ[𝓝 t]
      smoothedSpectralIntegral f q 0 c h := by
    filter_upwards [isOpen_Ioi.eventually_mem ht] with x hx
    simpa only [smoothedSpectralIntegral, smoothedSpectralWeight, pow_zero, one_mul] using
      smoothed_laplace_fourier f q c h x hh hx hf
  calc
    _ = iteratedDeriv m (smoothedSpectralIntegral f q 0 c h) t := heq.iteratedDeriv_eq m
    _ = _ := congrFun (iteratedDeriv_smoothedSpectralIntegral q m c h hh hf) t

private theorem integral_momentKernel_restrict (f : ℝ → ℂ) (q : ℕ) :
    (∫ v : ℝ, (momentKernel q v : ℂ) * f v) =
      ∫ v in Icc (-1 : ℝ) 1, (momentKernel q v : ℂ) * f v := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : v ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem hv]
  · rw [indicator_of_notMem hv]
    have hη : momentKernel q v = 0 := by
      apply Function.notMem_support.mp
      intro hmem
      have habs : |v| ≤ 1 / 2 := by
        simpa [Metric.mem_closedBall, Real.dist_eq] using (momentKernel_support q hmem)
      apply hv
      rw [mem_Icc, abs_le] at *
      constructor <;> linarith
    simp [hη]

private theorem hasDerivAt_momentKernel_average {f f' : ℝ → ℂ} (q : ℕ) (h t : ℝ)
    (hh : 0 < h) (ht : h < t) (hf : ∀ x > 0, HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Ioi 0)) :
    HasDerivAt (fun x : ℝ ↦ ∫ v : ℝ, (momentKernel q v : ℂ) * f (x + h * v))
      (∫ v : ℝ, (momentKernel q v : ℂ) * f' (t + h * v)) t := by
  simp_rw [integral_momentKernel_restrict _ q]
  let r := (t - h) / 2
  let K := Icc (t - r - h) (t + r + h)
  let J := Icc (-1 : ℝ) 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hKpos : K ⊆ Ioi 0 := by
    intro y hy
    exact (show 0 < t - r - h from by dsimp [r]; linarith).trans_le (mem_Icc.mp hy).1
  have hmem (x v : ℝ) (hx : x ∈ Metric.ball t r) (hv : v ∈ J) : x + h * v ∈ K := by
    have hx' : |x - t| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    rw [abs_lt] at hx'
    have hv' := mem_Icc.mp hv
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hv'.1 hh.le,
      mul_le_mul_of_nonneg_left hv'.2 hh.le]
  have hη := (contDiff_momentKernel q (n := 0)).continuous
  have hcontf : ContinuousOn f (Ioi 0) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf'.mono hKpos)
  have hcomp {g : ℝ → ℂ} (hg : ContinuousOn g (Ioi 0)) (x : ℝ) (hx : x ∈ Metric.ball t r) :
      ContinuousOn (fun v : ℝ ↦ (momentKernel q v : ℂ) * g (x + h * v)) J := by
    apply (Complex.continuous_ofReal.comp hη).continuousOn.mul
    exact hg.comp (f := fun v : ℝ ↦ x + h * v) (by fun_prop)
      (fun v hv ↦ hKpos (hmem x v hx hv))
  have htmem := Metric.mem_ball_self hr (x := t)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict J) (F := fun x v : ℝ ↦ (momentKernel q v : ℂ) * f (x + h * v))
    (F' := fun x v : ℝ ↦ (momentKernel q v : ℂ) * f' (x + h * v))
    (bound := fun v ↦ ‖momentKernel q v‖ * B) (Metric.ball_mem_nhds t hr) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds t hr] with x hx
    exact (hcomp hcontf x hx).aestronglyMeasurable measurableSet_Icc
  · exact (hcomp hcontf t htmem).integrableOn_compact isCompact_Icc
  · exact (hcomp hf' t htmem).aestronglyMeasurable measurableSet_Icc
  · filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Icc] with v hv x hx
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hB (x + h * v) (hmem x v hx hv)) (norm_nonneg _)
  · have hηi := hη.integrable_of_hasCompactSupport (μ := volume) (hasCompactSupport_momentKernel q)
    exact (hηi.norm.mul_const B).integrableOn
  · filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Icc] with v hv x hx
    have harg : HasDerivAt (fun y : ℝ ↦ y + h * v) 1 x := (hasDerivAt_id x).add_const _
    have hcomp' := (hf (x + h * v) (hKpos (hmem x v hx hv))).scomp x harg
    simpa only [one_smul, Function.comp_apply] using hcomp'.const_mul (momentKernel q v : ℂ)

/-- Differentiating the smoothed average is the same as smoothing the derivative on the
positive time interval reached by its kernel. -/
theorem iteratedDeriv_momentKernel_average {f : ℝ → ℂ} (q m : ℕ) (h t : ℝ)
    (hh : 0 < h) (ht : h < t)
    (hf : ∀ n x, 0 < x → DifferentiableAt ℝ (iteratedDeriv n f) x) :
    iteratedDeriv m (fun x : ℝ ↦ ∫ v : ℝ, (momentKernel q v : ℂ) * f (x + h * v)) t =
      ∫ v : ℝ, (momentKernel q v : ℂ) * iteratedDeriv m f (t + h * v) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have heq : (iteratedDeriv m (fun x : ℝ ↦ ∫ v : ℝ, (momentKernel q v : ℂ) * f (x + h * v))) =ᶠ[𝓝 t]
        fun x : ℝ ↦ ∫ v : ℝ, (momentKernel q v : ℂ) * iteratedDeriv m f (x + h * v) := by
      filter_upwards [isOpen_Ioi.eventually_mem ht] with x hx
      exact ih x hx
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hm (x : ℝ) (hx : 0 < x) : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
      rw [iteratedDeriv_succ]
      exact (hf m x hx).hasDerivAt
    exact (hasDerivAt_momentKernel_average q h t hh ht hm
      (fun x hx ↦ (hf (m + 1) x hx).continuousAt.continuousWithinAt)).deriv

/-- The fixed-scale smoothing identity for every derivative in manuscript Section 4. -/
theorem smoothed_laplace_fourier_iteratedDeriv {f : ℝ → ℂ} (q m : ℕ) (c h t : ℝ)
    (hh : 0 < h) (ht : h < t) (hf : Integrable (dampedPositive f c))
    (hreg : ∀ n x, 0 < x → DifferentiableAt ℝ (iteratedDeriv n f) x) :
    (∫ v : ℝ, (momentKernel q v : ℂ) * iteratedDeriv m f (t + h * v)) =
      smoothedSpectralIntegral f q m c h t := by
  rw [← iteratedDeriv_momentKernel_average q m h t hh ht hreg]
  exact iteratedDeriv_smoothed_average q m c h t hh ht hf

end AmericanPut
