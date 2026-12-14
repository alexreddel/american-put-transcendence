import AmericanPut.Analysis.MovingHeatBoundary

/-!
# Heat comparison to the left of a moving boundary
-/

namespace AmericanPut.Analysis

open Filter Set
open scoped Topology

/-- Spatial reflection transfers the maximum principle to the left of a
bounded-above continuous moving boundary. -/
theorem heat_nonpos_of_moving_left_boundary {a : ℝ → ℝ} {u : ℝ × ℝ → ℝ} {M T : ℝ}
    (ha : ContinuousOn a (Ici 0)) (haM : ∀ t ≥ 0, a t ≤ M)
    (hu : ContinuousOn u {z | 0 ≤ z.1 ∧ z.2 ≤ a z.1})
    (htime : ∀ x ≤ a 0, u (0, x) ≤ 0)
    (hboundary : ∀ t ∈ Icc 0 T, u (t, a t) ≤ 0)
    (hgrowth : ∀ T ≥ 0, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x ≤ a t, u (t, x) ≤ C * Real.exp (-x))
    (hheat : ∀ t > 0, ∀ x < a t, ∃ A B : ℝ,
      HasDerivAt (fun s ↦ u (s, x)) B t ∧
      HasDerivAt (fun y ↦ u (t, y)) A x ∧
      HasDerivAt (deriv (fun y ↦ u (t, y))) B x)
    {t x : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hx : x ≤ a t) : u (t, x) ≤ 0 := by
  let b := fun t ↦ M - a t
  let v := fun z : ℝ × ℝ ↦ u (z.1, M - z.2)
  have hf : Continuous (fun z : ℝ × ℝ ↦ (z.1, M - z.2)) := by fun_prop
  have hv : ContinuousOn v (movingHeatDomain b) :=
    hu.comp hf.continuousOn (fun z hz ↦ ⟨hz.1, by linarith [hz.2]⟩)
  have hb : ContinuousOn b (Ici 0) := continuousOn_const.sub ha
  have hnonneg t (ht : 0 ≤ t) : 0 ≤ b t := sub_nonneg.mpr (haM t ht)
  have hinit x (hx : b 0 ≤ x) : v (0, x) ≤ 0 := htime _ (by unfold b at hx; linarith)
  have hedge t (ht : t ∈ Icc 0 T) : v (t, b t) ≤ 0 := by simpa [v, b] using hboundary t ht
  have hgrowth' T (hT : 0 ≤ T) : ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x ≥ b t,
      v (t, x) ≤ C * Real.exp x := by
    obtain ⟨C, hC⟩ := hgrowth T hT
    refine ⟨C * Real.exp (-M), fun t ht x hx ↦ ?_⟩
    have hh := hC t ht (M - x) (by unfold b at hx; linarith)
    rw [mul_assoc, ← Real.exp_add, show -M + x = -(M - x) by ring]
    exact hh
  have hheat' t (ht : 0 < t) x (hx : b t < x) : ∃ A B : ℝ,
      HasDerivAt (fun s ↦ v (s, x)) B t ∧
      HasDerivAt (fun y ↦ v (t, y)) A x ∧
      HasDerivAt (deriv (fun y ↦ v (t, y))) B x := by
    have hx' : M - x < a t := by unfold b at hx; linarith
    obtain ⟨A, B, hB, hA, hBB⟩ := hheat t ht _ hx'
    have hr z : HasDerivAt (fun y : ℝ ↦ M - y) (-1) z := (hasDerivAt_id z).const_sub _
    have hAx : HasDerivAt (fun y ↦ v (t, y)) (-A) x := by
      simpa [v, Function.comp_def] using hA.comp x (hr x)
    have he : deriv (fun y ↦ v (t, y)) =ᶠ[𝓝 x] fun y ↦ -deriv (fun z ↦ u (t, z)) (M - y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have hy' : b t < y := hy
      obtain ⟨C, _, _, hyC, _⟩ := hheat t ht (M - y) (by unfold b at hy'; linarith)
      have hh := (hyC.comp y (hr y)).deriv
      simpa [v, Function.comp_def, hyC.deriv] using hh
    refine ⟨-A, B, hB, hAx, he.hasDerivAt_iff.mpr ?_⟩
    simpa [Function.comp_def, Pi.neg_def] using (hBB.comp x (hr x)).neg
  have h := heat_nonpos_of_moving_boundary_until hb hnonneg hv hinit hedge hgrowth' hheat'
    ht htT (show b t ≤ M - x by unfold b; linarith)
  simpa [v] using h

end AmericanPut.Analysis
