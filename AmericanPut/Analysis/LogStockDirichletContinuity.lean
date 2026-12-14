import AmericanPut.Analysis.DirichletProfileContinuity
import AmericanPut.Analysis.DirichletNonlinearity
import AmericanPut.Analysis.LogStockDirichletProfile
import AmericanPut.Analysis.StefanJointTrace
import AmericanPut.Analysis.StefanProfileDerivativeContinuity

/-!
# Supremum-norm continuity of the log-stock Dirichlet profile

Joint regularity on the closed half-line and the uniform spatial tails
give continuity of both reflected components in the Dirichlet norm.
-/

namespace AmericanPut

open Analysis Filter Set
open scoped BoundedContinuousFunction Topology

private theorem logStockStefanProfile_inwardDerivative_eq_derivWithin
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    {s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) :
    logStockStefanProfile_inwardDerivative p b s y =
      derivWithin (logStockStefanProfile p b (diffusionDiscountRate p) s) (Ici 0) y := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [logStockStefanProfile_inwardDerivative_zero]
    exact ((logStockStefanProfile_inward_trace_of_isExerciseBoundary hb hs).2.2.derivWithin
      (uniqueDiffWithinAt_Ici 0)).symm
  · rw [logStockStefanProfile_inwardDerivative_of_pos hy, derivWithin_of_mem_nhds (Ici_mem_nhds hy)]

/-- The inward derivative is jointly continuous on the positive-time
closed continuation half-line. -/
theorem continuousOn_logStockStefanProfile_inwardDerivative_joint
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b) :
    ContinuousOn (fun q : ℝ × ℝ ↦ logStockStefanProfile_inwardDerivative p b q.1 q.2)
      (Ioi 0 ×ˢ Ici 0) := by
  rintro ⟨s, y⟩ ⟨hs, hy⟩
  rcases (show 0 ≤ y from hy).eq_or_lt with rfl | hy
  · have h := (continuousWithinAt_logStockStefanProfile_derivWithin_at_interface hb hs).mono
      (fun q hq ↦ ⟨mem_univ _, hq.2⟩ : Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ) ⊆ univ ×ˢ Ici 0)
    exact h.congr
      (fun q hq ↦ logStockStefanProfile_inwardDerivative_eq_derivWithin hb hq.1 hq.2)
      (logStockStefanProfile_inwardDerivative_eq_derivWithin hb hs le_rfl)
  · have hreg := logStockBoundary_regular_of_isExerciseBoundary hb
    have hk : 0 ≤ diffusionDiscountRate p := (div_pos p.rate_pos (diffusionTimeScale_pos p)).le
    have h := continuousAt_deriv_logStockStefanProfile_interior hb hreg.1 hk hs hy
    apply ContinuousAt.continuousWithinAt
    apply h.congr
    filter_upwards [continuousAt_const.eventually_lt continuous_snd.continuousAt hy] with q hq
    exact (logStockStefanProfile_inwardDerivative_of_pos hq).symm

private noncomputable def logStockHalfLineFlow {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (s : ℝ) : HalfLineForcing :=
  if hs : 0 < s then
    logStockHalfLineVelocity hb (logStockBoundary_regular_of_isExerciseBoundary hb).1
      (logStockBoundary_regular_of_isExerciseBoundary hb).2 hs
  else 0

private noncomputable def logStockHalfLineDerivativeFlow {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (s : ℝ) : HalfLineForcing :=
  if hs : 0 < s then
    logStockHalfLineVelocityDerivative hb (logStockBoundary_regular_of_isExerciseBoundary hb).1
      (logStockBoundary_regular_of_isExerciseBoundary hb).2 hs
  else 0

/-- The exact Dirichlet velocity profile at positive diffusion times. -/
noncomputable def logStockDirichletFlow {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (s : ℝ) : DirichletProfile :=
  if hs : 0 < s then
    logStockDirichletProfile hb (logStockBoundary_regular_of_isExerciseBoundary hb).1
      (logStockBoundary_regular_of_isExerciseBoundary hb).2 hs
  else 0

theorem logStockDirichletFlow_of_pos {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 0 < s) :
    logStockDirichletFlow hb s =
      logStockDirichletProfile hb (logStockBoundary_regular_of_isExerciseBoundary hb).1
        (logStockBoundary_regular_of_isExerciseBoundary hb).2 hs := by
  exact dite_eq_left hs

theorem logStockDirichletFlow_value {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 0 < s) (x : Ici (0 : ℝ)) :
    dirichletValue (logStockDirichletFlow hb s) x =
      (logStockStefanProfile p b (diffusionDiscountRate p) s x : ℂ) := by
  rw [logStockDirichletFlow_of_pos hb hs, logStockDirichletProfile_value]

theorem logStockDirichletFlow_deriv_at_zero {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 0 < s) :
    dirichletDerivative (logStockDirichletFlow hb s) ⟨0, self_mem_Ici⟩ =
      ((-diffusionDiscountRate p * deriv (logStockBoundary p b) s : ℝ) : ℂ) := by
  rw [logStockDirichletFlow_of_pos hb hs, logStockDirichletProfile_deriv_at_zero]

/-- The Dirichlet boundary derivative determines the log-stock velocity. -/
theorem hasDerivAt_logStockBoundary_dirichletFlow {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x : ℝ ↦ (logStockBoundary p b x : ℂ))
      (-(diffusionDiscountRate p : ℂ)⁻¹ * dirichletBoundaryDerivative (logStockDirichletFlow hb s)) s := by
  have hd := differentiableAt_logStockBoundary_of_stock hb
    (logStockBoundary_regular_of_isExerciseBoundary hb).1 hs
  have hk : (diffusionDiscountRate p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos p.rate_pos (diffusionTimeScale_pos p)).ne'
  have he : dirichletBoundaryDerivative (logStockDirichletFlow hb s) =
      ((-diffusionDiscountRate p * deriv (logStockBoundary p b) s : ℝ) : ℂ) :=
    logStockDirichletFlow_deriv_at_zero hb hs
  refine hd.hasDerivAt.ofReal_comp.congr_deriv ?_
  rw [he, Complex.ofReal_mul, Complex.ofReal_neg]
  field_simp [hk]

theorem uniform_logStockDirichletFlow_norm {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ s ≥ 2 * ε, ‖logStockDirichletFlow hb s‖ ≤ C := by
  obtain ⟨C, hC, hB⟩ := uniform_logStockDirichletProfile_norm hb
    (logStockBoundary_regular_of_isExerciseBoundary hb).1
    (logStockBoundary_regular_of_isExerciseBoundary hb).2 hε
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  have hs' : 0 < s := by linarith
  rw [logStockDirichletFlow_of_pos hb hs']
  exact hB s hs' hs

set_option maxHeartbeats 3000000 in
/-- The actual Dirichlet profile is continuous in its value-and-derivative
supremum norm at every positive diffusion time. -/
theorem continuousOn_logStockDirichletFlow {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : ContinuousOn (logStockDirichletFlow hb) (Ioi 0) := by
  let f := logStockHalfLineFlow hb
  let df := logStockHalfLineDerivativeFlow hb
  let k := diffusionDiscountRate p
  have hreg := logStockBoundary_regular_of_isExerciseBoundary hb
  have hk : 0 ≤ k := (div_pos p.rate_pos (diffusionTimeScale_pos p)).le
  let Q (q : ℝ × Ici (0 : ℝ)) : ℝ × ℝ := (q.1, q.2)
  have hQ : Continuous Q := by unfold Q; fun_prop
  have hV : ContinuousOn (fun q : ℝ × ℝ ↦ logStockStefanProfile p b k q.1 q.2) (Ioi 0 ×ˢ univ) :=
    fun q hq ↦ (continuousAt_logStockStefanProfile hb hreg.1 hreg.2 hq.1 q.2).continuousWithinAt
  have hf : ContinuousOn f (Ioi 0) := by
    refine continuousOn_halfLineForcing_of_joint_of_tail f ?_ ?_
    · have hC := Complex.continuous_ofReal.comp_continuousOn
        (hV.comp hQ.continuousOn (fun q hq ↦ ⟨hq.1, mem_univ _⟩ :
          MapsTo Q (Ioi 0 ×ˢ univ) (Ioi 0 ×ˢ univ)))
      apply hC.congr
      intro q hq
      simp only [f, logStockHalfLineFlow, dite_eq_left (show 0 < q.1 from hq.1)]
      rfl
    · intro a T ha ε hε
      by_cases hb' : 0 < T
      · obtain ⟨R, _, hTail⟩ := logStockStefanProfile_uniform_spatial_tail hb hreg.1 hk hb' hε
        refine ⟨R, fun t ht x hx ↦ ?_⟩
        have ht' := ha.trans_le ht.1
        have h := hTail t ⟨ht', ht.2⟩ x (by rwa [abs_of_nonneg x.2])
        simp only [f, logStockHalfLineFlow, dite_eq_left ht']
        change ‖(logStockStefanProfile p b k t x : ℂ)‖ ≤ ε
        simpa only [Complex.norm_real] using h
      · exact ⟨0, fun t ht _ _ ↦ (hb' (ha.trans_le (ht.1.trans ht.2))).elim⟩
  have hdf : ContinuousOn df (Ioi 0) := by
    refine continuousOn_halfLineForcing_of_joint_of_tail df ?_ ?_
    · have hC := Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_logStockStefanProfile_inwardDerivative_joint hb).comp hQ.continuousOn
          (fun q hq ↦ ⟨hq.1, q.2.2⟩ : MapsTo Q (Ioi 0 ×ˢ univ) (Ioi 0 ×ˢ Ici 0)))
      apply hC.congr
      intro q hq
      simp only [df, logStockHalfLineDerivativeFlow, dite_eq_left (show 0 < q.1 from hq.1)]
      rfl
    · intro a T ha ε hε
      by_cases hb' : 0 < T
      · obtain ⟨R, hR, hTail⟩ := logStockStefanProfile_derivative_uniform_spatial_tail hb hreg.1 hk hb' hε
        refine ⟨R, fun t ht x hx ↦ ?_⟩
        have ht' := ha.trans_le ht.1
        have h := hTail t ⟨ht', ht.2⟩ x hx
        simp only [df, logStockHalfLineDerivativeFlow, dite_eq_left ht']
        change ‖(logStockStefanProfile_inwardDerivative p b t x : ℂ)‖ ≤ ε
        rwa [Complex.norm_real, logStockStefanProfile_inwardDerivative_of_pos (hR.trans_le hx)]
      · exact ⟨0, fun t ht _ _ ↦ (hb' (ha.trans_le (ht.1.trans ht.2))).elim⟩
  have hzero (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : f t ⟨0, self_mem_Ici⟩ = 0 := by
    simp only [f, logStockHalfLineFlow, dite_eq_left (show 0 < t from ht)]
    exact logStockHalfLineVelocity_zero hb hreg.1 hreg.2 ht
  have hder (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) (x : Ici (0 : ℝ)) :
      HasDerivWithinAt (halfLineExtension (f t)) (df t x) (Ici 0) x := by
    simp only [f, df, logStockHalfLineFlow, logStockHalfLineDerivativeFlow, dite_eq_left (show 0 < t from ht)]
    exact logStockHalfLineVelocity_hasDerivWithinAt hb hreg.1 hreg.2 ht x
  refine continuousOn_dirichletProfileOfHalfLine (f := f) (df := df) (logStockDirichletFlow hb)
    hf hdf hzero hder ?_
  intro t ht
  rw [logStockDirichletFlow_of_pos hb ht, logStockDirichletProfile]
  simp only [f, df, logStockHalfLineFlow, logStockHalfLineDerivativeFlow, dite_eq_left (show 0 < t from ht)]

end AmericanPut
