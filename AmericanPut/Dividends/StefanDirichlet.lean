import AmericanPut.Analysis.DirichletReflection
import AmericanPut.Dividends.StefanInterior
import AmericanPut.Dividends.StefanProfileBounds
import AmericanPut.Dividends.StefanProfileRegularity

/-! # The normalized dividend velocity as a Dirichlet profile -/

namespace AmericanPut.Dividends

open Analysis Filter Set
open scoped BoundedContinuousFunction NNReal Topology

noncomputable def dividendStefanInwardDerivative (p : Parameters) (b : ℝ → ℝ) (t : ℝ) : ℝ → ℝ :=
  Function.update (deriv (dividendStefanProfile p b t)) 0 (-dividendStefanDensity p b t)

@[simp] theorem dividendStefanInwardDerivative_zero (p : Parameters) (b : ℝ → ℝ) (t : ℝ) :
    dividendStefanInwardDerivative p b t 0 = -dividendStefanDensity p b t := by
  simp [dividendStefanInwardDerivative]

theorem dividendStefanInwardDerivative_of_pos (p : Parameters) (b : ℝ → ℝ) (t : ℝ) {y : ℝ} (hy : 0 < y) :
    dividendStefanInwardDerivative p b t y = deriv (dividendStefanProfile p b t) y :=
  Function.update_of_ne hy.ne' ..

variable (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
  (hexercise : ∀ stock > 0, ∀ t > 0, stock ≤ b t → premiumPut p b stock t = p.strike - stock)
  (hLip : ∀ ε > 0, ∃ C : ℝ≥0, LipschitzOnWith C (normalizedBoundaryGap p b) (Ici ε))
  (hderiv : ContinuousOn (deriv (normalizedBoundaryGap p b)) (Ioi 0))

include hb hderiv

private theorem continuousAt_dividendStefanProfile_space {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ContinuousAt (dividendStefanProfile p b t) y := by
  have hm : Continuous (fun z : ℝ ↦ (t, z)) := continuous_const.prodMk continuous_id
  change ContinuousAt ((fun q : ℝ × ℝ ↦ dividendStefanProfile p b q.1 q.2) ∘ (fun z : ℝ ↦ (t, z))) y
  exact (continuousAt_dividendStefanProfile p hb hderiv ht y).comp_of_eq hm.continuousAt rfl

include hexercise hLip

theorem continuousOn_dividendStefanInwardDerivative {t : ℝ} (ht : 0 < t) :
    ContinuousOn (dividendStefanInwardDerivative p b t) (Ici 0) := by
  rw [dividendStefanInwardDerivative, continuousOn_update_iff, Ici_sdiff_left]
  refine ⟨fun y hy ↦ ?_, fun _ ↦ (dividendStefanProfile_inward_trace p hb hexercise hLip hderiv ht).2.1⟩
  have hm : Continuous (fun z : ℝ ↦ (t, z)) := continuous_const.prodMk continuous_id
  change ContinuousWithinAt ((fun q : ℝ × ℝ ↦ deriv (dividendStefanProfile p b q.1) q.2) ∘
    (fun z : ℝ ↦ (t, z))) (Ioi 0) y
  exact ((continuousAt_deriv_dividendStefanProfile_interior p hb ht hy).comp_of_eq
    hm.continuousAt rfl).continuousWithinAt

variable (hDiff : ∀ s > 0, DifferentiableAt ℝ (normalizedBoundaryGap p b) s)

theorem continuousOn_dividendStefanInwardDerivative_joint :
    ContinuousOn (fun q : ℝ × ℝ ↦ dividendStefanInwardDerivative p b q.1 q.2) (Ioi 0 ×ˢ Ici 0) := by
  let F (q : ℝ × ℝ) := dividendStefanInwardDerivative p b q.1 q.2
  let W (q : ℝ × ℝ) := -dividendStefanDensity p b q.1
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  change ContinuousWithinAt F _ (t, y)
  rcases (show 0 ≤ y from hy).eq_or_lt with rfl | hy
  · have hsets : (univ : Set ℝ) ×ˢ Ici (0 : ℝ) =
        (univ ×ˢ Ioi (0 : ℝ)) ∪ (univ ×ˢ {(0 : ℝ)}) := by
      ext q
      simp only [mem_prod, mem_univ, true_and, mem_Ici, mem_union, mem_Ioi, mem_singleton_iff]
      exact ⟨fun h ↦ h.lt_or_eq.imp_right Eq.symm, fun h ↦ h.elim le_of_lt (fun e ↦ by simp [e])⟩
    refine ContinuousWithinAt.mono (s := Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ))
      (t := (univ : Set ℝ) ×ˢ Ici (0 : ℝ)) ?_ (fun q hq ↦ ⟨mem_univ _, hq.2⟩)
    rw [hsets, continuousWithinAt_union, ContinuousWithinAt, ContinuousWithinAt,
      show F (t, 0) = W (t, 0) from dividendStefanInwardDerivative_zero p b t]
    constructor
    · apply (tendsto_dividendStefanProfile_deriv_at_interface p hb hexercise hLip hderiv ht).congr'
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (dividendStefanInwardDerivative_of_pos p b q.1 hq.2).symm
    · have hG := ((continuousOn_dividendStefanDensity p hb hderiv t ht).continuousAt (Ioi_mem_nhds ht)).neg
      have hW : ContinuousAt W (t, 0) := hG.comp_of_eq continuous_fst.continuousAt rfl
      apply (hW.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq₂ : q.2 = 0 := hq.2
      simp [F, W, hq₂]
  · apply ContinuousAt.continuousWithinAt
    apply (continuousAt_deriv_dividendStefanProfile_interior p hb ht hy).congr
    filter_upwards [continuousAt_const.eventually_lt continuous_snd.continuousAt hy] with q hq
    exact (dividendStefanInwardDerivative_of_pos p b q.1 hq).symm

include hDiff

private theorem dividendStefanHalfLine_bound {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, ∀ y : Ici (0 : ℝ), ‖(dividendStefanProfile p b t y : ℂ)‖ ≤ C := by
  obtain ⟨C, hC, hB⟩ := uniform_dividendStefanProfile_bounds p hb hLip hDiff (half_pos ht)
  refine ⟨C, fun y ↦ ?_⟩
  rw [Complex.norm_real]
  rcases (show 0 ≤ (y : ℝ) from y.2).eq_or_lt with hy | hy
  · rw [← hy, (dividendStefanProfile_inward_trace p hb hexercise hLip hderiv ht).1, norm_zero]
    exact hC
  · exact (hB t (by linarith) y hy).1

omit hexercise hderiv in
private theorem dividendStefanHalfLineDerivative_bound {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, ∀ y : Ici (0 : ℝ), ‖(dividendStefanInwardDerivative p b t y : ℂ)‖ ≤ C := by
  obtain ⟨C, _, hB⟩ := uniform_dividendStefanProfile_bounds p hb hLip hDiff (half_pos ht)
  refine ⟨max C |-dividendStefanDensity p b t|, fun y ↦ ?_⟩
  rw [Complex.norm_real]
  rcases (show 0 ≤ (y : ℝ) from y.2).eq_or_lt with hy | hy
  · rw [← hy, dividendStefanInwardDerivative_zero, Real.norm_eq_abs]
    exact le_max_right _ _
  · rw [dividendStefanInwardDerivative_of_pos _ _ _ hy]
    exact (hB t (by linarith) y hy).2.2.trans (le_max_left _ _)

noncomputable def dividendStefanHalfLine {t : ℝ} (ht : 0 < t) : HalfLineForcing :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y : Ici (0 : ℝ) ↦ (dividendStefanProfile p b t y : ℂ))
    (Complex.continuous_ofReal.comp
      ((continuous_iff_continuousAt.mpr (continuousAt_dividendStefanProfile_space p hb hderiv ht)).continuousOn.domRestrict))
    (Classical.choose (dividendStefanHalfLine_bound p hb hexercise hLip hderiv hDiff ht))
    (Classical.choose_spec (dividendStefanHalfLine_bound p hb hexercise hLip hderiv hDiff ht))

noncomputable def dividendStefanHalfLineDerivative {t : ℝ} (ht : 0 < t) : HalfLineForcing :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y : Ici (0 : ℝ) ↦ (dividendStefanInwardDerivative p b t y : ℂ))
    (Complex.continuous_ofReal.comp
      ((continuousOn_dividendStefanInwardDerivative p hb hexercise hLip hderiv ht).domRestrict))
    (Classical.choose (dividendStefanHalfLineDerivative_bound p hb hLip hDiff ht))
    (Classical.choose_spec (dividendStefanHalfLineDerivative_bound p hb hLip hDiff ht))

theorem dividendStefanHalfLine_zero {t : ℝ} (ht : 0 < t) :
    dividendStefanHalfLine p hb hexercise hLip hderiv hDiff ht ⟨0, self_mem_Ici⟩ = 0 := by
  change (dividendStefanProfile p b t 0 : ℂ) = 0
  rw [(dividendStefanProfile_inward_trace p hb hexercise hLip hderiv ht).1, Complex.ofReal_zero]

theorem dividendStefanHalfLine_hasDerivWithinAt {t : ℝ} (ht : 0 < t) (y : Ici (0 : ℝ)) :
    HasDerivWithinAt (halfLineExtension (dividendStefanHalfLine p hb hexercise hLip hderiv hDiff ht))
      (dividendStefanHalfLineDerivative p hb hexercise hLip hderiv hDiff ht y) (Ici 0) y := by
  have hd : HasDerivWithinAt (dividendStefanProfile p b t) (dividendStefanInwardDerivative p b t y) (Ici 0) y := by
    rcases (show 0 ≤ (y : ℝ) from y.2).eq_or_lt with hy | hy
    · rw [← hy, dividendStefanInwardDerivative_zero]
      exact (dividendStefanProfile_inward_trace p hb hexercise hLip hderiv ht).2.2
    · rw [dividendStefanInwardDerivative_of_pos _ _ _ hy]
      obtain ⟨_, _, hB⟩ := uniform_dividendStefanProfile_bounds p hb hLip hDiff (half_pos ht)
      exact (hB _ (by linarith) _ hy).2.1.hasDerivAt.hasDerivWithinAt
  apply hd.ofReal_comp.congr_of_mem _ y.2
  intro x hx
  change (dividendStefanProfile p b t (max x 0) : ℂ) = (dividendStefanProfile p b t x : ℂ)
  rw [max_eq_left hx]

/-- The odd Dirichlet profile defined by the normalized real premium velocity. -/
noncomputable def dividendStefanDirichletProfile {t : ℝ} (ht : 0 < t) : DirichletProfile :=
  dirichletProfileOfHalfLine (dividendStefanHalfLine p hb hexercise hLip hderiv hDiff ht)
    (dividendStefanHalfLineDerivative p hb hexercise hLip hderiv hDiff ht)
    (dividendStefanHalfLine_zero p hb hexercise hLip hderiv hDiff ht)
    (dividendStefanHalfLine_hasDerivWithinAt p hb hexercise hLip hderiv hDiff ht)

theorem dividendStefanDirichletProfile_value {t : ℝ} (ht : 0 < t) (y : Ici (0 : ℝ)) :
    dirichletValue (dividendStefanDirichletProfile p hb hexercise hLip hderiv hDiff ht) y =
      (dividendStefanProfile p b t y : ℂ) := by
  rw [dividendStefanDirichletProfile, dirichletValue_profileOfHalfLine]
  rfl

theorem dividendStefanDirichletProfile_derivative {t : ℝ} (ht : 0 < t) (y : Ici (0 : ℝ)) :
    dirichletDerivative (dividendStefanDirichletProfile p hb hexercise hLip hderiv hDiff ht) y =
      (dividendStefanInwardDerivative p b t y : ℂ) := by
  rw [dividendStefanDirichletProfile, dirichletDerivative_profileOfHalfLine]
  rfl

noncomputable def dividendStefanDirichletFlow (t : ℝ) : DirichletProfile :=
  if h : 0 < t then dividendStefanDirichletProfile p hb hexercise hLip hderiv hDiff h else 0

theorem dividendStefanDirichletFlow_value {t : ℝ} (ht : 0 < t) (y : Ici (0 : ℝ)) :
    dirichletValue (dividendStefanDirichletFlow p hb hexercise hLip hderiv hDiff t) y =
      (dividendStefanProfile p b t y : ℂ) := by
  rw [dividendStefanDirichletFlow, dite_eq_left ht, dividendStefanDirichletProfile_value]

theorem dividendStefanDirichletFlow_derivative {t : ℝ} (ht : 0 < t) (y : Ici (0 : ℝ)) :
    dirichletDerivative (dividendStefanDirichletFlow p hb hexercise hLip hderiv hDiff t) y =
      (dividendStefanInwardDerivative p b t y : ℂ) := by
  rw [dividendStefanDirichletFlow, dite_eq_left ht, dividendStefanDirichletProfile_derivative]

theorem uniform_dividendStefanDirichletFlow_norm {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ t ≥ 2 * ε, ‖dividendStefanDirichletFlow p hb hexercise hLip hderiv hDiff t‖ ≤ C := by
  obtain ⟨C, hC, hBound⟩ := uniform_dividendStefanProfile_bounds p hb hLip hDiff hε
  obtain ⟨W, hW, hWeight⟩ := dividendStefanDensity_bound_on_tail p hb hLip hε
  let B := max C W
  have hB : 0 ≤ B := hC.trans (le_max_left _ _)
  refine ⟨B, hB, fun t ht ↦ ?_⟩
  have ht₀ : 0 < t := by linarith
  have htε : ε ≤ t := by linarith
  have h₁ : ‖dividendStefanHalfLine p hb hexercise hLip hderiv hDiff ht₀‖ ≤ B := by
    rw [BoundedContinuousFunction.norm_le hB]
    intro y
    change ‖(dividendStefanProfile p b t y : ℂ)‖ ≤ B
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases (show 0 ≤ (y : ℝ) from y.2).eq_or_lt with hy | hy
    · rw [← hy, (dividendStefanProfile_inward_trace p hb hexercise hLip hderiv ht₀).1, abs_zero]
      exact hB
    · exact (hBound t ht y hy).1.trans (le_max_left _ _)
  have h₂ : ‖dividendStefanHalfLineDerivative p hb hexercise hLip hderiv hDiff ht₀‖ ≤ B := by
    rw [BoundedContinuousFunction.norm_le hB]
    intro y
    change ‖(dividendStefanInwardDerivative p b t y : ℂ)‖ ≤ B
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases (show 0 ≤ (y : ℝ) from y.2).eq_or_lt with hy | hy
    · rw [← hy, dividendStefanInwardDerivative_zero, abs_neg]
      exact (hWeight t htε).trans (le_max_right _ _)
    · rw [dividendStefanInwardDerivative_of_pos _ _ _ hy]
      exact (hBound t ht y hy).2.2.trans (le_max_left _ _)
  rw [dividendStefanDirichletFlow, dite_eq_left ht₀, dividendStefanDirichletProfile]
  exact (norm_dirichletProfileOfHalfLine_le _ _ _ _).trans (max_le h₁ h₂)

end AmericanPut.Dividends
