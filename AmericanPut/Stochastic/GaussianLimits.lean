import AmericanPut.Stochastic.GaussianAdjoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Time endpoints of the adjoint Gaussian

Changing the spatial integration variable to a fixed Gaussian scale gives
dominated convergence both at terminal time and at expiry.
-/

namespace AmericanPut.Stochastic

open Filter MeasureTheory Set
open scoped Topology Interval

private theorem scaledPutKernel_tendsto (k x T u : ℝ)
    {P : ℝ → ℝ → ℝ} {C : ℝ} {l : Filter ℝ} [l.IsCountablyGenerated]
    (hP : Continuous (fun z : ℝ × ℝ ↦ P z.1 z.2))
    (hbound : ∀ y t : ℝ, 0 ≤ t → ‖P y t‖ ≤ C)
    (htu : Tendsto id l (𝓝 u)) (htnonneg : ∀ᶠ t : ℝ in l, 0 ≤ t) :
    Tendsto (fun t : ℝ ↦ Real.exp (-k * (T - t)) *
      (∫ z : ℝ, P (x + (k - 1) * (T - t) + Real.sqrt (T - t) * z) t * heatGaussian 1 z))
      l (𝓝 (Real.exp (-k * (T - u)) *
        (∫ z : ℝ, P (x + (k - 1) * (T - u) + Real.sqrt (T - u) * z) u * heatGaussian 1 z))) := by
  let F (t z : ℝ) := P (x + (k - 1) * (T - t) + Real.sqrt (T - t) * z) t * heatGaussian 1 z
  have hgaussCont : Continuous (heatGaussian 1) := by unfold heatGaussian; fun_prop
  have hgaussInt : Integrable (heatGaussian 1) := by
    simpa only [zero_mul, Real.exp_zero, one_mul, sub_zero] using
      integrable_exp_mul_heatGaussian (show (0 : ℝ) < 1 by norm_num) 0 0
  have hFmeas : ∀ᶠ t : ℝ in l, AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t ↦ ((hP.comp (f := fun z : ℝ ↦
      (x + (k - 1) * (T - t) + Real.sqrt (T - t) * z, t)) (by fun_prop)).mul
      hgaussCont).aestronglyMeasurable
  have hFbound : ∀ᶠ t : ℝ in l, ∀ᵐ z : ℝ ∂volume, ‖F t z‖ ≤ C * heatGaussian 1 z :=
    htnonneg.mono fun t ht ↦ Eventually.of_forall fun z ↦ by
      dsimp only [F]
      rw [norm_mul, Real.norm_of_nonneg (heatGaussian_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (hbound _ _ ht) (heatGaussian_nonneg _ _)
  have hFlim : ∀ᵐ z : ℝ ∂volume, Tendsto (fun t : ℝ ↦ F t z) l (𝓝 (F u z)) :=
    Eventually.of_forall fun z ↦ by
      have hcont : Continuous (fun t : ℝ ↦ F t z) := by
        unfold F
        exact (hP.comp (f := fun t : ℝ ↦
          (x + (k - 1) * (T - t) + Real.sqrt (T - t) * z, t)) (by fun_prop)).mul continuous_const
      exact hcont.continuousAt.tendsto.comp htu
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ ↦ C * heatGaussian 1 z) hFmeas hFbound (hgaussInt.const_mul C) hFlim
  have hdiscount : Continuous (fun t : ℝ ↦ Real.exp (-k * (T - t))) := by fun_prop
  exact (hdiscount.continuousAt.tendsto.comp htu).mul hlim

/-- At terminal time the adjoint Gaussian recovers the value at its centre. -/
theorem adjointPutKernel_tendsto_terminal {k x T C : ℝ} {P : ℝ → ℝ → ℝ}
    (hP : Continuous (fun z : ℝ × ℝ ↦ P z.1 z.2))
    (hbound : ∀ y t : ℝ, 0 ≤ t → ‖P y t‖ ≤ C) (hT : 0 < T) :
    Tendsto (fun t : ℝ ↦ ∫ y : ℝ, P y t * adjointPutKernel k x T y t)
      (𝓝[<] T) (𝓝 (P x T)) := by
  have htpos : ∀ᶠ t : ℝ in 𝓝[<] T, t ∈ Ioi (0 : ℝ) :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hT)
  have hlim := scaledPutKernel_tendsto k x T T hP hbound
    (l := 𝓝[<] T) nhdsWithin_le_nhds (htpos.mono fun _ ht ↦ (mem_Ioi.mp ht).le)
  have hmass : (∫ z : ℝ, heatGaussian 1 z) = 1 := by
    simpa only [sub_zero] using integral_heatGaussian (show (0 : ℝ) < 1 by norm_num) 0
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, Real.sqrt_zero, zero_mul,
    add_zero, integral_const_mul, hmass, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (adjointPutKernel_integral k x T ht (fun y ↦ P y t)).symm

/-- At expiry the adjoint pairing converges to the Gaussian evolution of the payoff. -/
theorem adjointPutKernel_tendsto_initial {k x T C : ℝ} {P : ℝ → ℝ → ℝ}
    (hP : Continuous (fun z : ℝ × ℝ ↦ P z.1 z.2))
    (hbound : ∀ y t : ℝ, 0 ≤ t → ‖P y t‖ ≤ C) (hT : 0 < T) :
    Tendsto (fun t : ℝ ↦ ∫ y : ℝ, P y t * adjointPutKernel k x T y t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ y : ℝ, P y 0 * adjointPutKernel k x T y 0)) := by
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hlim := scaledPutKernel_tendsto k x T 0 hP hbound
    (l := 𝓝[>] (0 : ℝ)) nhdsWithin_le_nhds (htpos.mono fun _ ht ↦ (mem_Ioi.mp ht).le)
  rw [← adjointPutKernel_integral k x T hT (fun y ↦ P y 0)] at hlim
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hT)] with t ht
  exact (adjointPutKernel_integral k x T ht (fun y ↦ P y t)).symm

/-- The source integral over inner time intervals tends to the full integral. -/
theorem tendsto_intervalIntegral_subinterval {ι : Type*} {l : Filter ι} {T : ℝ}
    {F : ℝ → ℝ} {a b : ι → ℝ} (hF : IntervalIntegrable F volume 0 T)
    (hT : 0 ≤ T) (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 T))
    (has : ∀ᶠ s in l, a s ∈ Icc 0 T) (hbs : ∀ᶠ s in l, b s ∈ Icc 0 T) :
    Tendsto (fun s ↦ ∫ t in a s..b s, F t) l (𝓝 (∫ t in (0 : ℝ)..T, F t)) := by
  have hcont := intervalIntegral.continuousOn_primitive_interval' hF left_mem_uIcc
  rw [uIcc_of_le hT] at hcont
  have ha' : Tendsto (fun s ↦ ∫ t in (0 : ℝ)..a s, F t) l (𝓝 0) := by
    simpa only [Function.comp_def, intervalIntegral.integral_same] using
      (hcont 0 ⟨le_rfl, hT⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨ha, has⟩)
  have hb' : Tendsto (fun s ↦ ∫ t in (0 : ℝ)..b s, F t) l (𝓝 (∫ t in (0 : ℝ)..T, F t)) :=
    (hcont T ⟨hT, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hb, hbs⟩)
  have hlim := hb'.sub ha'
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [has, hbs] with s hs₁ hs₂
  have heq := intervalIntegral.integral_add_adjacent_intervals
    (hF.mono_set (by rw [uIcc_of_le hs₁.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hs₁.2))
    (hF.mono_set (by rw [uIcc_of_le hT]; exact uIcc_subset_Icc hs₁ hs₂))
  linarith only [heq]

end AmericanPut.Stochastic
