import AmericanPut.Analysis.InversionError
import AmericanPut.Analysis.SmoothedCut
import AmericanPut.Analysis.TaylorSmoothingError

/-!
# Finite-cut error after contour deformation

This combines the fixed-width contour decomposition and vertical bound
with control of the two smoothing errors. The decomposition is stated
explicitly as the input to this estimate.
-/

namespace AmericanPut

open Complex MeasureTheory Set
open scoped Interval

/-- The quantitative conclusion of (6) from the exact smoothed decomposition.
The function `f` may itself be an iterated derivative. -/
theorem finiteCut_error_of_smoothed_decomposition {f D : ℝ → ℂ} {L ε : ℝ}
    (hL : 0 ≤ L) (hε : 0 < ε) (m B : ℕ) (hf : Measurable f)
    (hD : ContinuousOn D (Icc 0 L))
    (hreg : ∀ (q : ℕ) (x : ℝ), 0 < x → ContDiffAt ℝ (q + 1 : ℕ) f x)
    (hderiv : ∀ q : ℕ, ∃ A ≥ (0 : ℝ), ∀ x ≥ 1,
      ‖iteratedDeriv (q + 1) f x‖ ≤ A * Real.exp x)
    (hdeform : ∀ q : ℕ, ∃ K ≥ (0 : ℝ), ∀ t ≥ 2, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ V : ℂ, (∫ v : ℝ, (momentKernel q v : ℂ) * f (t + h * v)) =
        smoothedFiniteCutIntegral D q m L h t + V ∧
        ‖V‖ ≤ K * (Real.exp (-L * t) / h ^ B)) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ 2,
      ‖f t - finiteCutIntegral D m L t‖ ≤ C * Real.exp (-(L - ε) * t) := by
  obtain ⟨δ, hδ, q, hδB, hQ⟩ := exists_inversion_smoothing_parameters L B ε hε
  obtain ⟨A, hA, hA'⟩ := hderiv q
  obtain ⟨K, hK, hK'⟩ := hdeform q
  let C₁ := (∫ v : ℝ, |momentKernel q v|) * (A * Real.exp 1 / (q.factorial : ℝ))
  let C₂ := (∫ x in (0 : ℝ)..L, ‖D x‖) * L ^ m *
    (∫ v : ℝ, ‖momentKernel q v‖) * (L ^ (q + 1) * Real.exp L)
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]
    have h := integral_nonneg (μ := volume) (f := fun v : ℝ ↦ |momentKernel q v|) (fun _ ↦ abs_nonneg _)
    positivity
  have hC₂ : 0 ≤ C₂ := by
    dsimp [C₂]
    have h := intervalIntegral.integral_nonneg (μ := volume) hL (f := fun x ↦ ‖D x‖) (fun _ _ ↦ norm_nonneg _)
    have h' := integral_nonneg (μ := volume) (f := fun v : ℝ ↦ ‖momentKernel q v‖) (fun _ ↦ norm_nonneg _)
    positivity
  refine ⟨C₁ + C₂ + K, by positivity, fun t ht ↦ ?_⟩
  let h := Real.exp (-δ * t)
  have hh : 0 < h := Real.exp_pos _
  have ht₀ : 0 ≤ t := by linarith
  have hh' : h ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ht₀)
  obtain ⟨V, hInv, hV⟩ := hK' t ht h hh hh'
  apply norm_finiteCut_error_le (δ := δ) (q := q) (B := (B : ℝ)) hε hδB hQ ht₀
    hC₁ hC₂ hK hInv
  · rw [norm_sub_rev]
    have hder (x : ℝ) (hx : x ∈ Icc (t - h) (t + h)) :
        ‖iteratedDeriv (q + 1) f x‖ ≤ A * Real.exp (t + 1) := by
      refine (hA' x (by linarith [hx.1])).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hx.2])) hA
    have he := norm_smoothed_average_sub_le q hh hf
      (fun x hx ↦ hreg q x (by linarith [hx.1])) hder
    refine he.trans_eq ?_
    dsimp [C₁, h]
    rw [Real.exp_add]
    ring
  · exact norm_smoothedFiniteCutIntegral_sub_le hL hh.le hh' ht₀ hD q m
  · refine hV.trans_eq ?_
    dsimp [h]
    rw [← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring

end AmericanPut
