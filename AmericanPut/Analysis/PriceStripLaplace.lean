import AmericanPut.Analysis.PriceTransform
import AmericanPut.Analysis.ImproperAnalytic

/-! # Laplace transforms of a shrinking spatial strip -/

namespace AmericanPut

open Complex MeasureTheory Set

noncomputable def priceStripLaplaceIntegrand (u : ℝ → ℝ) (K : ℂ → ℝ → ℂ)
    (z : ℂ) (t : ℝ) : ℂ :=
  laplaceWeight (z ^ 2) t * ∫ v in (0 : ℝ)..u t, K z v

/-- The square-root coordinate is useful for kernels that are entire before
composition with the principal root of the Laplace variable. -/
noncomputable def priceStripLaplace (u : ℝ → ℝ) (K : ℂ → ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), priceStripLaplaceIntegrand u K z t

private theorem continuous_priceStripLaplaceIntegrand {u : ℝ → ℝ}
    (hu : Continuous u) {K : ℂ → ℝ → ℂ} (hK : Continuous (Function.uncurry K)) :
    Continuous (Function.uncurry (priceStripLaplaceIntegrand u K)) := by
  have hsegment (z : ℂ) (t : ℝ) :
      (∫ v in (0 : ℝ)..u t, K z v) = (u t : ℂ) * ∫ w in (0 : ℝ)..1, K z (u t * w) := by
    simpa only [mul_zero, zero_add, add_zero, mul_one, Complex.real_smul] using
      (intervalIntegral.smul_integral_comp_mul_add (f := K z) (a := 0) (b := 1) (u t) 0).symm
  unfold Function.uncurry priceStripLaplaceIntegrand
  simp_rw [hsegment]
  apply Continuous.mul
  · unfold laplaceWeight
    fun_prop
  apply Continuous.mul (continuous_ofReal.comp (hu.comp continuous_snd))
  apply continuousOn_univ.mp
  apply continuousOn_intervalIntegral_closed isClosed_univ
  exact (hK.comp (by fun_prop : Continuous
    (fun a : (ℂ × ℝ) × ℝ ↦ (a.1.1, u a.1.2 * a.2)))).continuousOn

private theorem norm_priceStripLaplaceIntegrand_le {u : ℝ → ℝ} {K : ℂ → ℝ → ℂ}
    {U M B : ℝ} (_hM : 0 ≤ M) (hB : 0 ≤ B) {z : ℂ}
    (hK : ∀ v ∈ Icc (0 : ℝ) U, ‖K z v‖ ≤ B * v)
    {t : ℝ} (hu : u t ∈ Icc (0 : ℝ) U) (hdec : u t ≤ M * Real.exp (-t)) :
    ‖priceStripLaplaceIntegrand u K z t‖ ≤
      B * M ^ 2 * Real.exp (-((z ^ 2).re + 1) * t) := by
  have hKbound : ‖∫ v in (0 : ℝ)..u t, K z v‖ ≤ B * u t ^ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := B * u t)
      (a := 0) (b := u t) (f := K z) (fun v hv ↦ by
        rw [uIoc_of_le hu.1] at hv
        exact (hK v ⟨hv.1.le, hv.2.trans hu.2⟩).trans
          (mul_le_mul_of_nonneg_left hv.2 hB))
    simpa only [sub_zero, abs_of_nonneg hu.1, mul_assoc, pow_two] using h
  rw [priceStripLaplaceIntegrand, norm_mul]
  have ht : ‖laplaceWeight (z ^ 2) t‖ = Real.exp (-((z ^ 2).re - 1) * t) := by
    simp [laplaceWeight, Complex.norm_exp, Complex.mul_re]
  rw [ht]
  calc
    _ ≤ Real.exp (-((z ^ 2).re - 1) * t) * (B * u t ^ 2) := by gcongr
    _ ≤ Real.exp (-((z ^ 2).re - 1) * t) * (B * (M * Real.exp (-t)) ^ 2) := by
      gcongr
      exact hu.1
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul,
        show -((z ^ 2).re + 1) * t = -((z ^ 2).re - 1) * t + 2 * -t by ring,
        Real.exp_add]
      push_cast
      ring

theorem integrableOn_priceStripLaplaceIntegrand {u : ℝ → ℝ} (hu : Continuous u)
    {K : ℂ → ℝ → ℂ} (hK : Continuous (Function.uncurry K)) {U M B : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U) (huD : ∀ t > 0, u t ≤ M * Real.exp (-t))
    {z : ℂ} (hz : -1 < (z ^ 2).re) (hKb : ∀ v ∈ Icc (0 : ℝ) U, ‖K z v‖ ≤ B * v) :
    IntegrableOn (priceStripLaplaceIntegrand u K z) (Ioi 0) := by
  have hi := (integrableOn_exp_mul_Ioi (a := -((z ^ 2).re + 1)) (by linarith) 0).const_mul
    (B * M ^ 2)
  apply hi.mono'
  · exact ((continuous_priceStripLaplaceIntegrand hu hK).comp
      (by fun_prop : Continuous (fun t : ℝ ↦ (z, t)))).measurable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact norm_priceStripLaplaceIntegrand_le hM hB hKb (huU t ht) (huD t ht)

theorem analyticOnNhd_priceStripLaplace {u : ℝ → ℝ} (hu : Continuous u)
    {K : ℂ → ℝ → ℂ} (hK : Continuous (Function.uncurry K))
    (hKa : ∀ v, AnalyticOnNhd ℂ (fun z ↦ K z v) univ) {U M : ℝ} (hM : 0 ≤ M)
    (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U) (huD : ∀ t > 0, u t ≤ M * Real.exp (-t))
    (hKb : ∀ Q : Set ℂ, IsCompact Q → ∃ B ≥ 0, ∀ z ∈ Q, ∀ v ∈ Icc (0 : ℝ) U,
      ‖K z v‖ ≤ B * v) :
    AnalyticOnNhd ℂ (priceStripLaplace u K) {z | -1 < (z ^ 2).re} := by
  let V := {z : ℂ | -1 < (z ^ 2).re}
  have hV : IsOpen V := isOpen_lt continuous_const (by fun_prop)
  apply analyticOnNhd_integral_Ioi_of_local_bound hV
  · exact (continuous_priceStripLaplaceIntegrand hu hK).continuousOn
  · intro t ht z hz
    apply AnalyticAt.mul
    · unfold laplaceWeight
      fun_prop
    · exact analyticOnNhd_intervalIntegral isOpen_univ hK.continuousOn
        (fun v _ w _ ↦ hKa v w (mem_univ _)) z (mem_univ _)
  · intro Q hQV hQ
    obtain ⟨B, hB, hBound⟩ := hKb Q hQ
    by_cases hnonempty : Q.Nonempty
    · obtain ⟨z₀, hz₀, hzmin⟩ := hQ.exists_isMinOn hnonempty
        (f := fun z : ℂ ↦ (z ^ 2).re + 1) (by fun_prop)
      let δ := (z₀ ^ 2).re + 1
      have hδ : 0 < δ := by have h : -1 < (z₀ ^ 2).re := hQV hz₀; dsimp [δ]; linarith
      refine ⟨fun t ↦ B * M ^ 2 * Real.exp (-δ * t),
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).const_mul _, ?_⟩
      intro z hz t ht
      have hmin : δ ≤ (z ^ 2).re + 1 := hzmin hz
      exact (norm_priceStripLaplaceIntegrand_le hM hB (hBound z hz) (huU t ht) (huD t ht)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg hmin) ht.le)) (by positivity))
    · exact ⟨0, integrable_zero _ _ _, fun z hz ↦ (hnonempty ⟨z, hz⟩).elim⟩

theorem norm_priceStripLaplace_le {u : ℝ → ℝ} {K : ℂ → ℝ → ℂ} {U M B L : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hL : L < 1)
    (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U) (huD : ∀ t > 0, u t ≤ M * Real.exp (-t))
    {z : ℂ} (hz : -L ≤ (z ^ 2).re) (hKb : ∀ v ∈ Icc (0 : ℝ) U, ‖K z v‖ ≤ B * v) :
    ‖priceStripLaplace u K z‖ ≤ B * M ^ 2 / (1 - L) := by
  have hδ : 0 < 1 - L := sub_pos.mpr hL
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).const_mul (B * M ^ 2)
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), (B * M ^ 2) * Real.exp (-(1 - L) * t) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      exact (norm_priceStripLaplaceIntegrand_le hM hB hKb (huU t ht) (huD t ht)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith) ht.le)) (by positivity))
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hδ)]
      simp only [mul_zero, Real.exp_zero, div_eq_mul_inv, inv_neg]
      ring

end AmericanPut
