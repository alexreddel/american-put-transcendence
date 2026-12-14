import AmericanPut.Analysis.JumpRecursion

/-!
# Holomorphic continuations of shifted coefficients

Segment convolution supplies the analytic continuation of each coefficient in the
jump recursion. The predicate below records a holomorphic function and its actual
continuous trace on the nonnegative ray.
-/

open Set MeasureTheory
open scoped Interval BigOperators

namespace AmericanPut

/-- A trace that extends continuously to the closed quadrant and holomorphically to its interior. -/
def HasQuadrantContinuation (f : ℝ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F upperRightQuadrant ∧
    ContinuousOn F closedUpperRightQuadrant ∧ ∀ x : ℝ, 0 ≤ x → F (x : ℂ) = f x

namespace HasQuadrantContinuation

protected theorem zero : HasQuadrantContinuation (0 : ℝ → ℂ) :=
  ⟨fun _ ↦ 0, analyticOnNhd_const, continuousOn_const, fun _ _ ↦ rfl⟩

protected theorem add {f g : ℝ → ℂ} (hf : HasQuadrantContinuation f)
    (hg : HasQuadrantContinuation g) : HasQuadrantContinuation (f + g) := by
  obtain ⟨F, hFa, hFc, hF⟩ := hf
  obtain ⟨G, hGa, hGc, hG⟩ := hg
  exact ⟨F + G, hFa.add hGa, hFc.add hGc, fun x hx ↦ by simp [hF x hx, hG x hx]⟩

protected theorem sub {f g : ℝ → ℂ} (hf : HasQuadrantContinuation f)
    (hg : HasQuadrantContinuation g) : HasQuadrantContinuation (f - g) := by
  obtain ⟨F, hFa, hFc, hF⟩ := hf
  obtain ⟨G, hGa, hGc, hG⟩ := hg
  exact ⟨F - G, hFa.sub hGa, hFc.sub hGc, fun x hx ↦ by simp [hF x hx, hG x hx]⟩

protected theorem mul {f g : ℝ → ℂ} (hf : HasQuadrantContinuation f)
    (hg : HasQuadrantContinuation g) : HasQuadrantContinuation (f * g) := by
  obtain ⟨F, hFa, hFc, hF⟩ := hf
  obtain ⟨G, hGa, hGc, hG⟩ := hg
  exact ⟨F * G, hFa.mul hGa, hFc.mul hGc, fun x hx ↦ by simp [hF x hx, hG x hx]⟩

protected theorem finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, HasQuadrantContinuation (f i)) :
    HasQuadrantContinuation (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasQuadrantContinuation.zero
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

protected theorem rayConvolution {f g : ℝ → ℂ} (hf : HasQuadrantContinuation f)
    (hg : HasQuadrantContinuation g) : HasQuadrantContinuation (rayConvolution f g) := by
  obtain ⟨F, hFa, hFc, hF⟩ := hf
  obtain ⟨G, hGa, hGc, hG⟩ := hg
  refine ⟨segmentConvolution F G, analyticOnNhd_segmentConvolution hFa hGa hFc hGc,
    continuousOn_segmentConvolution hFc hGc, fun x hx ↦ ?_⟩
  rcases hx.eq_or_lt with rfl | hx'
  · simp [segmentConvolution]
  rw [segmentConvolution_ofReal hx']
  simp only [rayConvolution, posConvolution, indicator_of_mem (mem_Ioi.mpr hx'),
    ContinuousLinearMap.mul_apply']
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hx'.le] at ht
  simp only [hF t ht.1, hG (x - t) (sub_nonneg.mpr ht.2)]

end HasQuadrantContinuation

/-- Coefficients of convolution powers preserve holomorphic continuation. -/
theorem hasQuadrantContinuation_shiftConvolutionPower {f : ℕ → ℝ → ℂ}
    (hf : ∀ n, HasQuadrantContinuation (f n)) (k n : ℕ) :
    HasQuadrantContinuation (shiftConvolutionPower f k n) := by
  induction k generalizing n with
  | zero => exact hf n
  | succ k ih =>
    simp only [shiftConvolutionPower]
    exact HasQuadrantContinuation.finset_sum _ fun p _ ↦ (hf p.1).rayConvolution (ih p.2)

/-- Each delayed jump coefficient is holomorphic if the shifted kernels and the input
coefficients have the same property. -/
theorem hasQuadrantContinuation_jumpCoefficient {C f : ℕ → ℝ → ℂ}
    (hC : ∀ s n, s ≤ n → HasQuadrantContinuation (fun y ↦ C s (y + n)))
    (hf : ∀ n, HasQuadrantContinuation (f n)) (n : ℕ) :
    HasQuadrantContinuation (jumpCoefficient C f n) := by
  unfold jumpCoefficient
  apply HasQuadrantContinuation.finset_sum
  intro p hp
  have hp' := Finset.mem_antidiagonal.mp hp
  exact (hC p.1 n (by omega)).mul (hasQuadrantContinuation_shiftConvolutionPower hf p.1 p.2)

/-- The recursively defined shifted coefficients `Uₙ` have holomorphic continuations. -/
theorem hasQuadrantContinuation_jumpShiftFamily {C : ℕ → ℝ → ℂ}
    (hC : ∀ s n, s ≤ n → HasQuadrantContinuation (fun y ↦ C s (y + n)))
    {Y : ℝ → ℂ} (hY : HasQuadrantContinuation Y) (n : ℕ) :
    HasQuadrantContinuation (jumpShiftFamily C Y n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [jumpShiftFamily]
    apply HasQuadrantContinuation.add
    · split
      · exact hY
      · exact HasQuadrantContinuation.zero
    · apply hasQuadrantContinuation_jumpCoefficient hC
      intro m
      by_cases hm : m < n
      · rw [dite_eq_left hm]
        exact ih m hm
      · rw [dite_eq_right hm]
        exact HasQuadrantContinuation.zero

/-- The shifted coefficients `Wₙ` of the opposite-bank trace have holomorphic continuations. -/
theorem hasQuadrantContinuation_oppositeTraceFamily {Cplus Cminus : ℕ → ℝ → ℂ}
    (hCplus : ∀ s n, s ≤ n → HasQuadrantContinuation (fun y ↦ Cplus s (y + n)))
    (hCminus : ∀ s n, s ≤ n → HasQuadrantContinuation (fun y ↦ Cminus s (y + n)))
    {Y : ℝ → ℂ} (hY : HasQuadrantContinuation Y) (n : ℕ) :
    HasQuadrantContinuation (oppositeTraceFamily Cplus Cminus Y n) := by
  unfold oppositeTraceFamily
  apply HasQuadrantContinuation.add
  · split
    · exact hY
    · exact HasQuadrantContinuation.zero
  · exact hasQuadrantContinuation_jumpCoefficient
      (fun s n hsn ↦ (hCplus s n hsn).sub (hCminus s n hsn))
      (hasQuadrantContinuation_jumpShiftFamily hCplus hY) n

end AmericanPut
