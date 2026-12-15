import AmericanPut.Analysis.DirichletProfileContinuity
import AmericanPut.Dividends.StefanDirichlet
import AmericanPut.Dividends.StefanSpatialTail

/-! # Supremum-norm continuity of the dividend Dirichlet velocity -/

namespace AmericanPut.Dividends

open Analysis Filter Set
open scoped BoundedContinuousFunction NNReal Topology

set_option maxHeartbeats 1400000 in
theorem continuousOn_dividendStefanDirichletFlow (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hexercise : ∀ stock > 0, ∀ t > 0, stock ≤ b t → premiumPut p b stock t = p.strike - stock)
    (hLip : ∀ ε > 0, ∃ C : ℝ≥0, LipschitzOnWith C (normalizedBoundaryGap p b) (Ici ε))
    (hderiv : ContinuousOn (deriv (normalizedBoundaryGap p b)) (Ioi 0))
    (hDiff : ∀ s > 0, DifferentiableAt ℝ (normalizedBoundaryGap p b) s) :
    ContinuousOn (dividendStefanDirichletFlow p hb hexercise hLip hderiv hDiff) (Ioi 0) := by
  let f (t : ℝ) : HalfLineForcing :=
    if ht : 0 < t then dividendStefanHalfLine p hb hexercise hLip hderiv hDiff ht else 0
  let df (t : ℝ) : HalfLineForcing :=
    if ht : 0 < t then dividendStefanHalfLineDerivative p hb hexercise hLip hderiv hDiff ht else 0
  let Q (q : ℝ × Ici (0 : ℝ)) : ℝ × ℝ := (q.1, q.2)
  have hQ : Continuous Q := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hV : ContinuousOn (fun q : ℝ × ℝ ↦ dividendStefanProfile p b q.1 q.2) (Ioi 0 ×ˢ univ) :=
    fun q hq ↦ (continuousAt_dividendStefanProfile p hb hderiv hq.1 q.2).continuousWithinAt
  have hf : ContinuousOn f (Ioi 0) := by
    refine continuousOn_halfLineForcing_of_joint_of_tail f ?_ ?_
    · have hC := Complex.continuous_ofReal.comp_continuousOn
        (hV.comp hQ.continuousOn (fun q hq ↦ ⟨hq.1, mem_univ _⟩ :
          MapsTo Q (Ioi 0 ×ˢ univ) (Ioi 0 ×ˢ univ)))
      apply hC.congr
      intro q hq
      simp only [f, dite_eq_left (show 0 < q.1 from hq.1)]
      rfl
    · intro a T ha η hη
      by_cases hT : 0 < T
      · obtain ⟨R, _, hTail⟩ := uniform_dividendStefanProfile_spatial_tail p hb hDiff hT hη
        refine ⟨R, fun t ht y hy ↦ ?_⟩
        have ht' := ha.trans_le ht.1
        simp only [f, dite_eq_left ht']
        change ‖(dividendStefanProfile p b t y : ℂ)‖ ≤ η
        rw [Complex.norm_real]
        exact (hTail t ht' ht.2 y hy).1.le
      · exact ⟨0, fun t ht _ _ ↦ (hT (ha.trans_le (ht.1.trans ht.2))).elim⟩
  have hdf : ContinuousOn df (Ioi 0) := by
    refine continuousOn_halfLineForcing_of_joint_of_tail df ?_ ?_
    · have hC := Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_dividendStefanInwardDerivative_joint p hb hexercise hLip hderiv).comp hQ.continuousOn
          (fun q hq ↦ ⟨hq.1, q.2.2⟩ : MapsTo Q (Ioi 0 ×ˢ univ) (Ioi 0 ×ˢ Ici 0)))
      apply hC.congr
      intro q hq
      simp only [df, dite_eq_left (show 0 < q.1 from hq.1)]
      rfl
    · intro a T ha η hη
      by_cases hT : 0 < T
      · obtain ⟨R, hR, hTail⟩ := uniform_dividendStefanProfile_spatial_tail p hb hDiff hT hη
        refine ⟨R, fun t ht y hy ↦ ?_⟩
        have ht' := ha.trans_le ht.1
        simp only [df, dite_eq_left ht']
        change ‖(dividendStefanInwardDerivative p b t y : ℂ)‖ ≤ η
        rw [Complex.norm_real, dividendStefanInwardDerivative_of_pos _ _ _ (hR.trans_le hy)]
        exact (hTail t ht' ht.2 y hy).2.le
      · exact ⟨0, fun t ht _ _ ↦ (hT (ha.trans_le (ht.1.trans ht.2))).elim⟩
  have hzero (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : f t ⟨0, self_mem_Ici⟩ = 0 := by
    simp only [f, dite_eq_left (show 0 < t from ht)]
    change (dividendStefanProfile p b t 0 : ℂ) = 0
    rw [(dividendStefanProfile_inward_trace p hb hexercise hLip hderiv ht).1, Complex.ofReal_zero]
  have hder (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) (y : Ici (0 : ℝ)) :
      HasDerivWithinAt (halfLineExtension (f t)) (df t y) (Ici 0) y := by
    simp only [f, df, dite_eq_left (show 0 < t from ht)]
    exact dividendStefanHalfLine_hasDerivWithinAt p hb hexercise hLip hderiv hDiff ht y
  refine continuousOn_dirichletProfileOfHalfLine (f := f) (df := df)
    (dividendStefanDirichletFlow p hb hexercise hLip hderiv hDiff) hf hdf hzero hder ?_
  intro t ht
  rw [dividendStefanDirichletFlow, dite_eq_left (show 0 < t from ht), dividendStefanDirichletProfile]
  simp only [f, df, dite_eq_left (show 0 < t from ht)]

end AmericanPut.Dividends
