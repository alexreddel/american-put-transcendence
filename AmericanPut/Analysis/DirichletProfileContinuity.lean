import AmericanPut.Analysis.DirichletReflection
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform-norm continuity of the reflected profile

Joint continuity gives uniform continuity on compact spatial intervals.
Uniform spatial decay gives the corresponding estimate on their complement.
-/

namespace AmericanPut.Analysis

open Filter Metric Set
open scoped BoundedContinuousFunction Topology

/-- Local-in-time uniform tails upgrade joint continuity of half-line
profiles to continuity in the supremum norm. -/
theorem continuousOn_halfLineForcing_of_joint_of_tail (f : ℝ → HalfLineForcing)
    (hjoint : ContinuousOn (fun z : ℝ × Ici (0 : ℝ) ↦ f z.1 z.2) (Ioi 0 ×ˢ univ))
    (htail : ∀ a b : ℝ, 0 < a → ∀ ε > 0, ∃ R : ℝ, ∀ t ∈ Icc a b,
      ∀ y : Ici (0 : ℝ), R ≤ y.val → ‖f t y‖ ≤ ε) :
    ContinuousOn f (Ioi 0) := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  let a := s / 2
  let b := s + 1
  have ha : 0 < a := half_pos hs
  have hs₁ : a < s := by dsimp [a]; linarith only [show 0 < s from hs]
  have hs₂ : s < b := lt_add_of_pos_right _ zero_lt_one
  have hsK : s ∈ Icc a b := ⟨hs₁.le, hs₂.le⟩
  obtain ⟨R, hR⟩ := htail a b ha (ε / 4) (by positivity)
  let Y₀ : Ici (0 : ℝ) := ⟨0, self_mem_Ici⟩
  let Y₁ : Ici (0 : ℝ) := ⟨max 0 R, mem_Ici.mpr (le_max_left 0 R)⟩
  let K := Icc a b ×ˢ Icc Y₀ Y₁
  have hKY : IsCompact (Icc Y₀ Y₁) := by
    apply isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_iff.mpr
    have he : Subtype.val '' Icc Y₀ Y₁ = Icc (0 : ℝ) (max 0 R) := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        rw [← hyx]
        exact hy
      · intro hx
        exact ⟨⟨x, hx.1⟩, hx, rfl⟩
    rw [he]
    exact isCompact_Icc
  have hD : ContinuousOn (fun z : ℝ × Ici (0 : ℝ) ↦ f z.1 z.2) K :=
    hjoint.mono fun z hz ↦ ⟨ha.trans_le hz.1.1, mem_univ _⟩
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hKY).uniformContinuousOn_of_continuous hD) (ε / 2) (half_pos hε)
  obtain ⟨d, hd, hds⟩ := Metric.mem_nhds_iff.mp (Icc_mem_nhds hs₁ hs₂)
  refine ⟨min d δ, lt_min hd hδ, fun t ht ↦ ?_⟩
  have htK := hds (show t ∈ ball s d from ht.trans_le (min_le_left _ _))
  have htδ := ht.trans_le (min_le_right _ _)
  refine ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr (fun y ↦ ?_)).trans_lt (half_lt_self hε)
  by_cases hy : y ≤ Y₁
  · have hy' : y ∈ Icc Y₀ Y₁ := ⟨y.2, hy⟩
    have hdist : dist ((t, y) : ℝ × Ici (0 : ℝ)) (s, y) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact htδ
    exact (hU (t, y) ⟨htK, hy'⟩ (s, y) ⟨hsK, hy'⟩ hdist).le
  · have hy' : R ≤ y.val := (le_max_right 0 R).trans (le_of_not_ge hy)
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hR t htK y hy', hR s hsK y hy'])

/-- Reflection preserves continuity of the two components in their
supremum norms. -/
theorem continuousOn_dirichletProfileOfHalfLine {s : Set ℝ} {f df : ℝ → HalfLineForcing}
    (w : ℝ → DirichletProfile)
    (hf : ContinuousOn f s) (hdf : ContinuousOn df s)
    (h0 : ∀ t ∈ s, f t ⟨0, self_mem_Ici⟩ = 0)
    (hx : ∀ t ∈ s, ∀ x : Ici (0 : ℝ), HasDerivWithinAt (halfLineExtension (f t)) (df t x) (Ici 0) x)
    (hw : ∀ t (ht : t ∈ s), w t = dirichletProfileOfHalfLine (f t) (df t) (h0 t ht) (hx t ht)) :
    ContinuousOn w s := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hF := (tendsto_iff_norm_sub_tendsto_zero.mp (hf t ht).tendsto).max
    (tendsto_iff_norm_sub_tendsto_zero.mp (hdf t ht).tendsto)
  rw [max_self] at hF
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hF
  filter_upwards [self_mem_nhdsWithin (s := s)] with u hu
  rw [hw u hu, hw t ht]
  exact norm_sub_dirichletProfileOfHalfLine_le _ _ _ _ (h0 u hu) (h0 t ht) (hx u hu) (hx t ht)

end AmericanPut.Analysis
