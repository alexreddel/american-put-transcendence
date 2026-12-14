import AmericanPut.Analysis.DirichletHeatInitial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integration by parts for the real Dirichlet heat kernel

The kernel and the Dirichlet profile both vanish at the finite boundary.
This permits moving two spatial derivatives to the reflected kernel.
-/

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology

/-- The real-time heat kernel on the positive half-line. -/
noncomputable def realDirichletKernel (t x y : ℝ) : ℂ :=
  ((heatGaussian t (x - y) - heatGaussian t (x + y) : ℝ) : ℂ)

private noncomputable def heatDx (t x : ℝ) : ℝ :=
  -(x / (2 * t)) * heatGaussian t x

private noncomputable def heatDxx (t x : ℝ) : ℝ :=
  (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatGaussian t x

private noncomputable def kernelDy (t x y : ℝ) : ℂ :=
  ((-heatDx t (x - y) - heatDx t (x + y) : ℝ) : ℂ)

/-- Two derivatives in the integration variable of the reflected kernel. -/
noncomputable def realDirichletKernelDyy (t x y : ℝ) : ℂ :=
  ((heatDxx t (x - y) - heatDxx t (x + y) : ℝ) : ℂ)

private theorem hasDerivAt_kernel_space (t x y : ℝ) :
    HasDerivAt (realDirichletKernel t x) (kernelDy t x y) y := by
  change HasDerivAt (fun u : ℝ ↦ ((heatGaussian t (x - u) - heatGaussian t (x + u) : ℝ) : ℂ)) _ y
  have hl := (hasDerivAt_heatGaussian_space t (x - y)).comp y
    ((hasDerivAt_id y).const_sub x)
  have hr := (hasDerivAt_heatGaussian_space t (x + y)).comp y
    ((hasDerivAt_id y).const_add x)
  simpa [realDirichletKernel, kernelDy, heatDx, mul_neg] using (hl.sub hr).ofReal_comp

private theorem hasDerivAt_kernel_space₂ (t x y : ℝ) :
    HasDerivAt (kernelDy t x) (realDirichletKernelDyy t x y) y := by
  change HasDerivAt (fun u : ℝ ↦ ((-heatDx t (x - u) - heatDx t (x + u) : ℝ) : ℂ)) _ y
  have he : heatDx t = deriv (heatGaussian t) :=
    funext fun v ↦ (hasDerivAt_heatGaussian_space t v).deriv.symm
  have h (v : ℝ) : HasDerivAt (heatDx t) (heatDxx t v) v := he ▸ hasDerivAt_heatGaussian_space₂ t v
  have hl := (h (x - y)).comp y ((hasDerivAt_id y).const_sub x)
  have hr := (h (x + y)).comp y ((hasDerivAt_id y).const_add x)
  simpa [kernelDy, realDirichletKernelDyy] using (hl.neg.sub hr).ofReal_comp

theorem hasDerivAt_realDirichletKernel_time {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun h ↦ realDirichletKernel h x y) (realDirichletKernelDyy t x y) t := by
  exact ((hasDerivAt_heatGaussian_time ht (x - y)).sub
    (hasDerivAt_heatGaussian_time ht (x + y))).ofReal_comp

set_option maxHeartbeats 600000 in
private theorem integrable_heatDerivatives {t : ℝ} (ht : 0 < t) :
    Integrable (heatGaussian t) ∧ Integrable (heatDx t) ∧ Integrable (heatDxx t) := by
  let A := (Real.sqrt (4 * Real.pi * t))⁻¹
  let b := 1 / (4 * t)
  have hb : 0 < b := by positivity
  have h₀ := integrable_exp_neg_mul_sq hb
  have h₁ := integrable_mul_exp_neg_mul_sq hb
  have h₂ : Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-b * y ^ 2)) := by
    simpa only [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  have hG (y : ℝ) : heatGaussian t y = A * Real.exp (-b * y ^ 2) := by
    unfold heatGaussian A b
    rw [show -(y ^ 2) / (4 * t) = -(1 / (4 * t)) * y ^ 2 by ring]
  have e₁ : heatDx t = fun y ↦ (-(A / (2 * t))) * (y * Real.exp (-b * y ^ 2)) := by
    funext y
    rw [heatDx, hG]
    ring
  have e₂ : heatDxx t = fun y ↦ (A / (4 * t ^ 2)) * (y ^ 2 * Real.exp (-b * y ^ 2)) -
        (A / (2 * t)) * Real.exp (-b * y ^ 2) := by
    funext y
    rw [heatDxx, hG]
    ring
  refine ⟨by simp only [funext hG]; exact h₀.const_mul A, ?_, ?_⟩
  · rw [e₁]
    exact h₁.const_mul _
  · rw [e₂]
    exact (h₂.const_mul _).sub (h₀.const_mul _)

private theorem integrable_kernelDerivatives {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (realDirichletKernel t x) ∧ Integrable (kernelDy t x) ∧
      Integrable (realDirichletKernelDyy t x) := by
  obtain ⟨hG, hD, hD₂⟩ := integrable_heatDerivatives ht
  refine ⟨?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.integrable_comp ((hG.comp_sub_left x).sub (hG.comp_add_left x))
  · exact Complex.ofRealCLM.integrable_comp ((hD.comp_sub_left x).neg.sub (hD.comp_add_left x))
  · exact Complex.ofRealCLM.integrable_comp ((hD₂.comp_sub_left x).sub (hD₂.comp_add_left x))

theorem integrable_realDirichletKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (realDirichletKernel t x) :=
  (integrable_kernelDerivatives ht x).1

theorem integrable_realDirichletKernelDyy {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (realDirichletKernelDyy t x) :=
  (integrable_kernelDerivatives ht x).2.2

private theorem integrable_mul_bcf {K : ℝ → ℂ} (hK : Integrable K) (f : ℝ →ᵇ ℂ) :
    Integrable (K * (f : ℝ → ℂ)) := by
  refine (hK.norm.mul_const ‖f‖).mono' (hK.aestronglyMeasurable.mul
    f.continuous.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (norm_nonneg _)

private theorem tendsto_mul_bcf_atTop {K : ℝ → ℂ} (hK : Tendsto K atTop (𝓝 0))
    (f : ℝ →ᵇ ℂ) : Tendsto (K * (f : ℝ → ℂ)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (g := fun y ↦ ‖K y‖ * ‖f‖)
    (fun _ ↦ norm_nonneg _)
    (fun y ↦ ?_) ?_)
  · rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
  · simpa only [norm_zero, zero_mul] using hK.norm.mul_const ‖f‖

private theorem integral_realDirichletKernel_mul_first {t : ℝ} (ht : 0 < t) (x : ℝ)
    (w : DirichletProfile) :
    (∫ y in Ioi (0 : ℝ), realDirichletKernel t x y * w.val.2 y) =
      -(∫ y in Ioi (0 : ℝ), kernelDy t x y * w.val.1 y) := by
  obtain ⟨hB, hD, _⟩ := integrable_kernelDerivatives ht x
  have hK : Tendsto (realDirichletKernel t x) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun y _ ↦ hasDerivAt_kernel_space t x y) hD.integrableOn hB.integrableOn
  have hz : Tendsto (realDirichletKernel t x * (w.val.1 : ℝ → ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc := ((hasDerivAt_kernel_space t x 0).continuousAt.mul w.val.1.continuous.continuousAt)
    simpa [realDirichletKernel] using hc.continuousWithinAt.tendsto (s := Ioi (0 : ℝ))
  have h := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun y _ ↦ hasDerivAt_kernel_space t x y) (fun y _ ↦ w.property.2 y)
    (integrable_mul_bcf hB w.val.2).integrableOn (integrable_mul_bcf hD w.val.1).integrableOn
    hz (tendsto_mul_bcf_atTop hK _)
  simpa only [sub_self, zero_sub] using h

set_option maxHeartbeats 600000 in
/-- The second derivative of an odd Dirichlet profile can be transferred to
the kernel in the real heat integral. -/
theorem integral_realDirichletKernel_mul_second {t : ℝ} (ht : 0 < t) (x : ℝ)
    (w : DirichletProfile) {w₂ : ℝ → ℂ}
    (hw₂ : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt w.val.2 (w₂ y) y)
    (hi₂ : IntegrableOn (realDirichletKernel t x * w₂) (Ioi (0 : ℝ))) :
    (∫ y in Ioi (0 : ℝ), realDirichletKernel t x y * w₂ y) =
      ∫ y in Ioi (0 : ℝ), realDirichletKernelDyy t x y * w.val.1 y := by
  obtain ⟨hB, hD, hD₂⟩ := integrable_kernelDerivatives ht x
  have hI₁ := (integrable_mul_bcf hD w.val.2).integrableOn (s := Ioi (0 : ℝ))
  have hI₂ := (integrable_mul_bcf hD₂ w.val.1).integrableOn (s := Ioi (0 : ℝ))
  have hz₁ : Tendsto (realDirichletKernel t x * (w.val.2 : ℝ → ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc := ((hasDerivAt_kernel_space t x 0).continuousAt.mul w.val.2.continuous.continuousAt)
    simpa [realDirichletKernel] using hc.continuousWithinAt.tendsto (s := Ioi (0 : ℝ))
  have hz₂ : Tendsto (kernelDy t x * (w.val.1 : ℝ → ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc := ((hasDerivAt_kernel_space₂ t x 0).continuousAt.mul w.val.1.continuous.continuousAt)
    simpa using hc.continuousWithinAt.tendsto (s := Ioi (0 : ℝ))
  have hK₀ : Tendsto (realDirichletKernel t x) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun y _ ↦ hasDerivAt_kernel_space t x y) hD.integrableOn hB.integrableOn
  have hK₁ : Tendsto (kernelDy t x) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun y _ ↦ hasDerivAt_kernel_space₂ t x y) hD₂.integrableOn hD.integrableOn
  have h₁ := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun y _ ↦ hasDerivAt_kernel_space t x y) hw₂ hi₂ hI₁ hz₁ (tendsto_mul_bcf_atTop hK₀ _)
  have h₂ := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun y _ ↦ hasDerivAt_kernel_space₂ t x y) (fun y _ ↦ w.property.2 y) hI₁ hI₂ hz₂
    (tendsto_mul_bcf_atTop hK₁ _)
  rw [h₁, h₂]
  simp

/-- Evaluation of the heat operator at positive real time in terms of the
real reflected kernel. -/
theorem dirichletHeat_real_value {t : ℝ} (ht : 0 < t) (f : HalfLineForcing) (x : ℝ) :
    (dirichletHeat (t : ℂ) f).val.1 x =
      ∫ y in Ioi (0 : ℝ), realDirichletKernel t x y * halfLineExtension f y := by
  have hz : (t : ℂ) ∈ timeSector (t + 1) :=
    ⟨by simpa using ht, by simp [norm_real, Real.norm_eq_abs, abs_of_pos ht]⟩
  rw [dirichletHeat_value hz]
  simp only [reflectedConvolution, realDirichletKernel, complexHeatGaussian_ofReal ht, ofReal_sub]

/-- Transfer the forcing's spatial derivative onto the kernel. The
resulting expression is the odd reflection of whole-line forcing. -/
theorem dirichletHeat_real_forcing_value {t : ℝ} (ht : 0 < t) (w : DirichletProfile)
    (d k : ℂ) (x : ℝ) :
    (dirichletHeat (t : ℂ) (d • dirichletDerivative w - k • dirichletValue w)).val.1 x =
      ∫ y in Ioi (0 : ℝ),
        (d * ((deriv (heatGaussian t) (x - y) + deriv (heatGaussian t) (x + y) : ℝ) : ℂ) -
          k * realDirichletKernel t x y) * w.val.1 y := by
  let K := realDirichletKernel t x
  let D := kernelDy t x
  have h := integral_realDirichletKernel_mul_first ht x w
  have hD (y : ℝ) : -D y =
      ((deriv (heatGaussian t) (x - y) + deriv (heatGaussian t) (x + y) : ℝ) : ℂ) := by
    simp only [D, kernelDy, (hasDerivAt_heatGaussian_space t _).deriv,
      heatDx, ofReal_add, ofReal_neg, ofReal_sub, neg_sub]
    ring
  obtain ⟨hK, hI, _⟩ := integrable_kernelDerivatives ht x
  have hK₁ := (integrable_mul_bcf hK w.val.1).integrableOn (s := Ioi (0 : ℝ))
  have hK₂ := (integrable_mul_bcf hK w.val.2).integrableOn (s := Ioi (0 : ℝ))
  have hD₁ := (integrable_mul_bcf hI w.val.1).integrableOn (s := Ioi (0 : ℝ))
  rw [dirichletHeat_real_value ht]
  have hLeft : (∫ y in Ioi (0 : ℝ),
      K y * halfLineExtension (d • dirichletDerivative w - k • dirichletValue w) y) =
      ∫ y in Ioi (0 : ℝ), d * (K y * w.val.2 y) - k * (K y * w.val.1 y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy₀ : 0 ≤ y := (show 0 < y from hy).le
    simp only [halfLineExtension, max_eq_left hy₀, sub_apply,
      smul_apply, smul_eq_mul, dirichletDerivative_apply, dirichletValue_apply]
    ring
  change (∫ y in Ioi (0 : ℝ), K y * _) = _
  rw [hLeft]
  change (∫ y in Ioi (0 : ℝ), d * (realDirichletKernel t x * (w.val.2 : ℝ → ℂ)) y -
      k * (realDirichletKernel t x * (w.val.1 : ℝ → ℂ)) y) = _
  rw [integral_sub (hK₂.const_mul d) (hK₁.const_mul k), integral_const_mul, integral_const_mul]
  change d * (∫ y in Ioi (0 : ℝ), realDirichletKernel t x y * w.val.2 y) -
      k * (∫ y in Ioi (0 : ℝ), realDirichletKernel t x y * w.val.1 y) = _
  rw [h]
  have hRight : (∫ y in Ioi (0 : ℝ),
      (d * ((deriv (heatGaussian t) (x - y) + deriv (heatGaussian t) (x + y) : ℝ) : ℂ) -
        k * K y) * w.val.1 y) =
      ∫ y in Ioi (0 : ℝ), (-d) * (D y * w.val.1 y) - k * (K y * w.val.1 y) := by
    apply integral_congr_ae
    refine Eventually.of_forall fun y ↦ ?_
    dsimp only
    rw [← hD y]
    ring
  rw [hRight]
  change _ = ∫ y in Ioi (0 : ℝ), (-d) * (kernelDy t x * (w.val.1 : ℝ → ℂ)) y -
    k * (realDirichletKernel t x * (w.val.1 : ℝ → ℂ)) y
  rw [integral_sub (hD₁.const_mul (-d)) (hK₁.const_mul k), integral_const_mul, integral_const_mul]
  simp only [Pi.mul_apply]
  ring

private theorem exists_heatDxx_majorant {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ h ∈ Icc m M, ∀ y, |heatDxx h y| ≤ g y := by
  let A := (Real.sqrt (4 * Real.pi * m))⁻¹
  let b := 1 / (4 * M)
  have hb : 0 < b := by positivity
  let g := fun y : ℝ ↦ A * ((y ^ 2 / (4 * m ^ 2) + 1 / (2 * m)) * Real.exp (-b * y ^ 2))
  have h₀ := integrable_exp_neg_mul_sq hb
  have h₂ : Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-b * y ^ 2)) := by
    simpa only [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  have hI : Integrable g := by
    have he : g = fun y ↦ (A / (4 * m ^ 2)) * (y ^ 2 * Real.exp (-b * y ^ 2)) +
        (A / (2 * m)) * Real.exp (-b * y ^ 2) := by
      funext y
      dsimp [g]
      ring
    rw [he]
    exact (h₂.const_mul _).add (h₀.const_mul _)
  refine ⟨g, hI, ?_⟩
  intro h hh y
  have hp := hm.trans_le hh.1
  have hD : y ^ 2 / (4 * h ^ 2) ≤ y ^ 2 / (4 * m ^ 2) := by
    apply div_le_div_of_nonneg_left (sq_nonneg y) (by positivity)
    gcongr
    exact hh.1
  have hD' : 1 / (2 * h) ≤ 1 / (2 * m) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [hh.1])
  have hG : heatGaussian h y ≤ A * Real.exp (-b * y ^ 2) := by
    unfold heatGaussian
    apply mul_le_mul
    · apply inv_anti₀ (Real.sqrt_pos.2 (by positivity))
      gcongr
      exact hh.1
    · apply Real.exp_le_exp.mpr
      rw [show -(y ^ 2) / (4 * h) = -(1 / (4 * h)) * y ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        (neg_le_neg (one_div_le_one_div_of_le (by positivity) (by linarith [hh.2]))) (sq_nonneg y)
    · exact (Real.exp_pos _).le
    · positivity
  have hA' : |y ^ 2 / (4 * h ^ 2) - 1 / (2 * h)| ≤ y ^ 2 / (4 * m ^ 2) + 1 / (2 * m) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ y ^ 2 / (4 * h ^ 2)),
      abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * h))]
    exact add_le_add hD hD'
  rw [heatDxx, abs_mul, abs_of_nonneg (heatGaussian_nonneg _ _)]
  refine (mul_le_mul hA' hG (heatGaussian_nonneg _ _) (by positivity)).trans_eq ?_
  dsimp [g]
  ring

set_option maxHeartbeats 600000 in
/-- Differentiation in real time of the reflected Gaussian acting on a
fixed bounded continuous forcing profile. -/
theorem hasDerivAt_dirichletHeat_real_value {t : ℝ} (ht : 0 < t) (f : HalfLineForcing) (x : ℝ) :
    HasDerivAt (fun h : ℝ ↦ (dirichletHeat (h : ℂ) f).val.1 x)
      (∫ y in Ioi (0 : ℝ), realDirichletKernelDyy t x y * halfLineExtension f y) t := by
  obtain ⟨g, hIg, hg⟩ := exists_heatDxx_majorant (half_pos ht) (show 0 < t + 1 by linarith)
  let s := Ioo (t / 2) (t + 1)
  have hs : s ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  let K (h y : ℝ) := realDirichletKernel h x y * halfLineExtension f y
  let K' (h y : ℝ) := realDirichletKernelDyy h x y * halfLineExtension f y
  have hf := continuous_halfLineExtension f
  have hmeas (h : ℝ) : AEStronglyMeasurable (K h) (volume.restrict (Ioi 0)) := by
    refine (((continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_kernel_space h x y).continuousAt).mul hf).aestronglyMeasurable)
  have hmeas' : AEStronglyMeasurable (K' t) (volume.restrict (Ioi 0)) := by
    unfold K' realDirichletKernelDyy heatDxx heatGaussian
    exact (show Continuous (fun y : ℝ ↦
      ((_: ℝ) : ℂ) * halfLineExtension f y) by fun_prop).aestronglyMeasurable
  have hI : IntegrableOn (K t) (Ioi 0) := by
    refine ((integrable_realDirichletKernel ht x).norm.mul_const ‖f‖).integrableOn.mono'
      (hmeas t) (Eventually.of_forall fun y ↦ ?_)
    exact norm_mul (realDirichletKernel t x y) (halfLineExtension f y) ▸
      mul_le_mul_of_nonneg_left (norm_halfLineExtension_le f y) (norm_nonneg _)
  have hb : IntegrableOn (fun y ↦ (g (x - y) + g (x + y)) * ‖f‖) (Ioi 0) :=
    (((hIg.comp_sub_left x).add (hIg.comp_add_left x)).mul_const _).integrableOn
  have hdom : ∀ᵐ y ∂volume.restrict (Ioi 0), ∀ h ∈ s, ‖K' h y‖ ≤ (g (x - y) + g (x + y)) * ‖f‖ := by
    refine Eventually.of_forall fun y h hh ↦ ?_
    have hh' : h ∈ Icc (t / 2) (t + 1) := Ioo_subset_Icc_self hh
    have hg₁ := hg h hh' (x - y)
    have hg₂ := hg h hh' (x + y)
    dsimp only [K']
    rw [norm_mul, realDirichletKernelDyy, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add hg₁ hg₂))
      (norm_halfLineExtension_le f y) (norm_nonneg _)
      (add_nonneg ((abs_nonneg _).trans hg₁) ((abs_nonneg _).trans hg₂))
  have hderiv : ∀ᵐ y ∂volume.restrict (Ioi 0), ∀ h ∈ s, HasDerivAt (fun v ↦ K v y) (K' h y) h := by
    refine Eventually.of_forall fun y h hh ↦ ?_
    exact (hasDerivAt_realDirichletKernel_time ((half_pos ht).trans hh.1) x y).mul_const _
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hs (Eventually.of_forall hmeas)
    hI hmeas' hdom hb hderiv).2).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with h hh
  exact dirichletHeat_real_value hh f x

end AmericanPut.Analysis
