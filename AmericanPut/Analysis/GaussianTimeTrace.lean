import AmericanPut.Analysis.StefanGaussian

/-!
# Gaussian time weights and boundary traces

The elapsed-time derivative of the Gaussian is an approximate identity at zero.
The coefficient may also depend on the approaching spatial argument.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Interval Topology

private theorem norm_intervalIntegral_le_of_bound {f D : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : Measurable f) (hD : IntervalIntegrable D volume a b)
    (hb : ∀ h ∈ Ioo a b, ‖f h‖ ≤ D h) :
    IntervalIntegrable f volume a b ∧ ‖∫ h in a..b, f h‖ ≤ ∫ h in a..b, D h := by
  have hi : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hD ⊢
    refine hD.mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
    exact hb h hh
  exact ⟨hi, (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo hab hi.norm hD hb)⟩

private theorem gaussianTimeWeight_le_linear {y δ h : ℝ} (hy : 0 ≤ y) (hδ : 0 < δ) (hh : δ ≤ h) :
    gaussianTimeWeight y h ≤ y * ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt δ)⁻¹ / (2 * δ)) := by
  have hG : heatGaussian h y ≤ (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt δ)⁻¹ := by
    simpa [stefanGaussian, add_assoc] using stefanGaussian_le_of_time_le (k := 0) (y + h) le_rfl hδ hh
  unfold gaussianTimeWeight
  calc
    _ ≤ (y / (2 * δ)) * ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt δ)⁻¹) := by
      apply mul_le_mul _ hG (heatGaussian_nonneg _ _) (by positivity)
      exact div_le_div_of_nonneg_left hy (by positivity) (by gcongr)
    _ = _ := by ring

/-- The Gaussian time-weight approximate identity with an arbitrary approaching
parameter. Its spatial argument tends to zero from above. -/
theorem tendsto_integral_gaussianTimeWeight_mul_filter {ι : Type*} {l : Filter ι}
    {s L : ℝ} {y : ι → ℝ} {F : ι → ℝ → ℝ} {D : ℝ → ℝ}
    (hs : 0 < s) (hy : Tendsto y l (𝓝[>] 0)) (hF : ∀ q, Measurable (F q))
    (hD : IntervalIntegrable D volume 0 s)
    (hdom : ∀ᶠ q in l, ∀ h ∈ Ioo 0 s, |F q h - L| ≤ D h)
    (hnear : ∀ ε > 0, ∃ δ ∈ Ioc 0 s, ∀ᶠ q in l, ∀ h ∈ Ioo 0 δ, |F q h - L| ≤ ε) :
    Tendsto (fun q ↦ ∫ h in (0 : ℝ)..s, gaussianTimeWeight (y q) h * F q h)
      l (𝓝 (L / 2)) := by
  let E := fun q h ↦ gaussianTimeWeight (y q) h * (F q h - L)
  have hEm (q : ι) : Measurable (E q) := by
    have hy := hF q
    unfold E gaussianTimeWeight heatGaussian
    fun_prop
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hnear (ε / 4) (by positivity)
  let C := (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt δ)⁻¹ / (2 * δ)
  have hC : 0 ≤ C := by have := hδ.1; dsimp [C]; positivity
  have hCF : Tendsto (fun y : ℝ ↦ (y * C) * ∫ h in δ..s, D h) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ ↦ (y * C) * ∫ h in δ..s, D h) := by fun_prop
    simpa using (hc.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
  have hL := ((tendsto_integral_gaussianTimeWeight hs).const_mul L).comp hy
  rw [show L * (1 / 2) = L / 2 by ring, Metric.tendsto_nhds] at hL
  filter_upwards [hy self_mem_nhdsWithin, hdom, hbound,
    (hCF.comp hy) (Iio_mem_nhds (show 0 < ε / 4 by positivity)),
    hL (ε / 2) (by positivity)] with q hpos hdom' hbound' hyC hyL
  have hy₀ : 0 < y q := hpos
  have hI := (gaussianTimeWeight_integral_le hy₀ hδ.1.le).1
  have hN := norm_intervalIntegral_le_of_bound hδ.1.le (hEm q) (hI.const_mul (ε / 4))
    (fun h hh ↦ by
      simp only [E, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianTimeWeight_nonneg hy₀.le hh.1.le)]
      rw [mul_comm (ε / 4)]
      exact mul_le_mul_of_nonneg_left (hbound' h hh)
        (gaussianTimeWeight_nonneg hy₀.le hh.1.le))
  have hDI : IntervalIntegrable D volume δ s := hD.mono_set
    (uIcc_subset_uIcc_right (by rw [uIcc_of_le hs.le]; exact ⟨hδ.1.le, hδ.2⟩))
  have hR := norm_intervalIntegral_le_of_bound hδ.2 (hEm q) (hDI.const_mul (y q * C)) (fun h hh ↦ by
    have hh' : h ∈ Ioo 0 s := ⟨hδ.1.trans hh.1, hh.2⟩
    have hW := gaussianTimeWeight_nonneg hy₀.le hh'.1.le
    simp only [E, Real.norm_eq_abs, abs_mul, abs_of_nonneg hW]
    exact mul_le_mul (gaussianTimeWeight_le_linear hy₀.le hδ.1 hh.1.le) (hdom' h hh')
      (abs_nonneg _) (mul_nonneg hy₀.le hC))
  have hN' : ‖∫ h in (0 : ℝ)..δ, E q h‖ ≤ ε / 4 := hN.2.trans (by
    rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (gaussianTimeWeight_integral_le hy₀ hδ.1.le).2
      (show 0 ≤ ε / 4 by positivity)).trans_eq (mul_one _))
  have hR' := hR.2
  rw [intervalIntegral.integral_const_mul] at hR'
  have hnorm : ‖∫ h in (0 : ℝ)..s, E q h‖ < ε / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hN.1 hR.1]
    calc
      _ ≤ ‖∫ h in (0 : ℝ)..δ, E q h‖ + ‖∫ h in δ..s, E q h‖ := norm_add_le _ _
      _ < ε / 4 + ε / 4 := add_lt_add_of_le_of_lt hN' (hR'.trans_lt hyC)
      _ = _ := by ring
  have hdecomp : (∫ h in (0 : ℝ)..s, gaussianTimeWeight (y q) h * F q h) =
      (∫ h in (0 : ℝ)..s, E q h) + L * ∫ h in (0 : ℝ)..s, gaussianTimeWeight (y q) h := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hN.1.trans hR.1)
      ((gaussianTimeWeight_integral_eq hy₀ hs).1.const_mul L)]
    apply intervalIntegral.integral_congr
    intro h _
    dsimp [E]
    ring
  change dist (∫ h in (0 : ℝ)..s, gaussianTimeWeight (y q) h * F q h) (L / 2) < ε
  rw [hdecomp, Real.dist_eq, add_sub_assoc, ← Real.norm_eq_abs]
  rw [Function.comp_apply, Real.dist_eq, ← Real.norm_eq_abs] at hyL
  exact (norm_add_le _ _).trans_lt (by linarith [hnorm, hyL])

/-- The singular Gaussian part of the velocity derivative selects the limiting coefficient
at zero elapsed time. Away from zero an integrable bound is sufficient. -/
theorem tendsto_integral_gaussianTimeWeight_mul {s L : ℝ} {F : ℝ → ℝ → ℝ} {D : ℝ → ℝ}
    (hs : 0 < s) (hF : ∀ y, Measurable (F y)) (hD : IntervalIntegrable D volume 0 s)
    (hdom : ∀ y ∈ Ioo 0 1, ∀ h ∈ Ioo 0 s, |F y h - L| ≤ D h)
    (hnear : ∀ ε > 0, ∃ δ ∈ Ioc 0 s, ∃ η > 0,
      ∀ y ∈ Ioo 0 η, ∀ h ∈ Ioo 0 δ, |F y h - L| ≤ ε) :
    Tendsto (fun y : ℝ ↦ ∫ h in (0 : ℝ)..s, gaussianTimeWeight y h * F y h)
      (𝓝[>] 0) (𝓝 (L / 2)) := by
  refine tendsto_integral_gaussianTimeWeight_mul_filter hs (show Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝[>] 0) from tendsto_id) hF hD ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with y hy hy₁
    exact hdom y ⟨hy, hy₁⟩
  · intro ε hε
    obtain ⟨δ, hδ, η, hη, hbound⟩ := hnear ε hε
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hη)] with y hy hyη
    exact hbound y ⟨hy, hyη⟩

end AmericanPut
