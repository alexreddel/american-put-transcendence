import AmericanPut.Stochastic.PerpetualBridge
import Mathlib.Probability.Process.Adapted
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-! # Closed downcrossing in a continuous adapted process -/

namespace AmericanPut.Stochastic

open MeasureTheory Set TopologicalSpace
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {X : ℝ≥0 → Ω → ℝ}

private def downcrossings (X : ℝ≥0 → Ω → ℝ) (level : ℝ) (t : ℝ≥0) (ω : Ω) : Set ℝ≥0 :=
  Icc 0 t ∩ (X · ω) ⁻¹' Iic level

private theorem downcrossings_mem_sInf (Xc : ∀ ω, Continuous (X · ω)) {level : ℝ}
    {t : ℝ≥0} {ω : Ω} (h : (downcrossings X level t ω).Nonempty) :
    sInf (downcrossings X level t ω) ∈ downcrossings X level t ω :=
  (isClosed_Icc.inter (isClosed_Iic.preimage (Xc ω))).csInf_mem h
    ⟨0, fun _ _ ↦ zero_le⟩

private theorem measurableSet_downcrossings_nonempty (Xa : Adapted F X)
    (Xc : ∀ ω, Continuous (X · ω)) (level : ℝ) (t : ℝ≥0) :
    MeasurableSet[F t] {ω | (downcrossings X level t ω).Nonempty} := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa [downcrossings, Set.nonempty_def] using
      measurableSet_le (Xa 0) (measurable_const (a := level))
  obtain ⟨D, hDcount, hD⟩ := exists_countable_dense ℝ≥0
  let C : Set ℝ≥0 := Ioo 0 t ∩ D
  have hC : Icc 0 t ⊆ closure C := by
    rw [← closure_Ioo ht.symm]
    exact closure_minimal (hD.open_subset_closure_inter isOpen_Ioo) isClosed_closure
  have hcount : Countable C := (hDcount.mono (inter_subset_right : C ⊆ D)).to_subtype
  have heq : {ω | (downcrossings X level t ω).Nonempty} =
      ⋂ n : ℕ, ⋃ s : C, {ω | X s ω < level + 1 / (n + 1 : ℝ)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨s, hst, hsl⟩ n
      by_contra! hnone
      have hclosed : IsClosed {s | level + 1 / (n + 1 : ℝ) ≤ X s ω} :=
        isClosed_Ici.preimage (Xc ω)
      have hs := closure_minimal (fun y hy ↦ hnone ⟨y, hy⟩) hclosed (hC hst)
      have hpos : 0 < 1 / (n + 1 : ℝ) := by positivity
      exact (not_le_of_gt (lt_add_of_pos_right level hpos)) ((show _ ≤ X s ω from hs).trans hsl)
    · intro h
      obtain ⟨s, hst, hsmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn
        ⟨0, ⟨le_rfl, zero_le⟩⟩ (Xc ω).continuousOn
      refine ⟨s, hst, ?_⟩
      change X s ω ≤ level
      by_contra! hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      obtain ⟨z, hz⟩ := h n
      have hsz := hsmin (show (z : ℝ≥0) ∈ Icc 0 t from ⟨zero_le, z.2.1.2.le⟩)
      exact (not_lt_of_ge hsz) (hz.trans (by linarith))
  rw [heq]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun s ↦
    measurableSet_lt ((Xa s).mono (F.mono s.2.1.2.le) le_rfl) measurable_const

/-- A continuous adapted process can stop at its first downcrossing of a closed level,
or at the horizon if it has not crossed. -/
theorem exists_bounded_first_downcrossing (Xa : Adapted F X) (Xc : ∀ ω, Continuous (X · ω))
    (level : ℝ) (T : ℝ≥0) :
    ∃ i : BoundedStoppingRule F T, ∀ ω, level < X 0 ω →
      X (i.time ω) ω = level ∨ (i.time ω = T ∧ level ≤ X T ω) := by
  classical
  let U (ω : Ω) := downcrossings X level T ω
  let τ (ω : Ω) := if (U ω).Nonempty then sInf (U ω) else T
  have hT (ω : Ω) : τ ω ≤ T := by
    by_cases h : (U ω).Nonempty
    · rw [show τ ω = sInf (U ω) from if_pos h]
      exact (downcrossings_mem_sInf Xc h).1.2
    · rw [show τ ω = T from if_neg h]
  have hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
    intro t
    by_cases h : T ≤ t
    · convert (MeasurableSet.univ : MeasurableSet[F t] (Set.univ : Set Ω)) using 1
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true, WithTop.coe_le_coe]
      exact (hT ω).trans h
    · push_neg at h
      convert measurableSet_downcrossings_nonempty Xa Xc level t using 1
      ext ω
      simp only [mem_ofPred_eq, WithTop.coe_le_coe]
      constructor
      · intro hω
        have hne : (U ω).Nonempty := by
          by_contra hne
          rw [show τ ω = T from if_neg hne] at hω
          exact h.not_ge hω
        rw [show τ ω = sInf (U ω) from if_pos hne] at hω
        have hm := downcrossings_mem_sInf Xc hne
        exact ⟨_, ⟨hm.1.1, hω⟩, hm.2⟩
      · rintro ⟨s, hst, hs⟩
        have hm : s ∈ U ω := ⟨⟨hst.1, hst.2.trans h.le⟩, hs⟩
        rw [show τ ω = sInf (U ω) from if_pos ⟨s, hm⟩]
        exact (csInf_le ⟨0, fun _ _ ↦ zero_le⟩ hm).trans hst.2
  refine ⟨⟨τ, hτ, hT⟩, fun ω h₀ ↦ ?_⟩
  by_cases hne : (U ω).Nonempty
  · left
    change X (τ ω) ω = level
    rw [show τ ω = sInf (U ω) from if_pos hne]
    have hm := downcrossings_mem_sInf Xc hne
    obtain ⟨s, hs, heq⟩ := intermediate_value_Icc' hm.1.1 (Xc ω).continuousOn
      (show level ∈ Icc (X (sInf (U ω)) ω) (X 0 ω) from ⟨hm.2, h₀.le⟩)
    have hs' : s ∈ U ω := ⟨⟨hs.1, hs.2.trans hm.1.2⟩, heq.le⟩
    rwa [le_antisymm hs.2 (csInf_le ⟨0, fun _ _ ↦ zero_le⟩ hs')] at heq
  · right
    refine ⟨if_neg hne, ?_⟩
    by_contra! hlt
    exact hne ⟨T, ⟨zero_le, le_rfl⟩, hlt.le⟩

end AmericanPut.Stochastic
