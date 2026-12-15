import AmericanPut.Dividends.DividendWallDuhamel
import AmericanPut.Dividends.MovingWall

/-!
# Complex extensions from the real premium velocity profile
-/

namespace AmericanPut.Dividends

open Analysis Filter MeasureTheory Set
open scoped NNReal

set_option maxHeartbeats 1200000 in
/-- A reflected Dirichlet profile for the premium velocity yields uniform
complex extensions of the exercise gap through the flattened wall system. -/
theorem uniform_extensions_of_dividendStefanProfile (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hexercise : ∀ stock > 0, ∀ t > 0, stock ≤ b t → premiumPut p b stock t = p.strike - stock)
    (hLip : ∀ ε > 0, ∃ C : ℝ≥0, LipschitzOnWith C (normalizedBoundaryGap p b) (Ici ε))
    (w : ℝ → DirichletProfile) (hw : ContinuousOn w (Ioi 0))
    (hbounded : ∀ ε > 0, ∃ B ≥ 0, ∀ t ≥ ε, ‖w t‖ ≤ B)
    (hvalue : ∀ t > 0, ∀ x ≥ 0, (w t).val.1 x = (dividendStefanProfile p b t x : ℂ)) :
    HasUniformGapExtensions (normalizedBoundaryGap p b) := by
  let u := normalizedBoundaryGap p b
  rcases normalizedBoundaryGap_contDiff_of_lipschitz p hb hexercise hLip with ⟨hDiff, hd⟩
  have hcontact t (ht : 0 < t) : premiumPut p b (b t) t = p.strike - b t :=
    hexercise (b t) (hb.interior t ht).1 t ht le_rfl
  have htrace t (ht : 0 < t) :
      dirichletBoundaryDerivative (w t) = ((-dividendStefanDensity p b t : ℝ) : ℂ) := by
    have hreal := (dividendStefanProfile_inward_trace p hb hexercise hLip hd ht).2.2
    have hc : HasDerivWithinAt ((w t).val.1 : ℝ → ℂ)
        ((-dividendStefanDensity p b t : ℝ) : ℂ) (Ici 0) 0 :=
      hreal.ofReal_comp.congr_of_mem (fun x hx ↦ hvalue t ht x hx) (mem_Ici.mpr (show (0 : ℝ) ≤ 0 from le_rfl))
    have he := ((w t).property.2 0).hasDerivWithinAt (s := Ici (0 : ℝ))
    rw [dirichletBoundaryDerivative_apply, ← he.derivWithin (uniqueDiffWithinAt_Ici 0),
      hc.derivWithin (uniqueDiffWithinAt_Ici 0)]
  have hVelocity t (ht : 0 < t) :
      wallVelocity (wallTrajectory p 0 u w t) = ((deriv u t : ℝ) : ℂ) := by
    have hω : (heatSourceWeight p (u t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (heatSourceWeight_pos_below_boundary_of_premium_contact
        p hb hcontact ht le_rfl).ne'
    rw [wallVelocity_of_undiscounted_weight, htrace t ht]
    unfold dividendStefanDensity
    push_cast
    change -((heatSourceWeight p (u t) : ℂ)⁻¹) * (-((heatSourceWeight p (u t) : ℂ) *
      ((deriv u t : ℝ) : ℂ))) = _
    field_simp [hω]
  refine uniform_extensions_of_flattened_premium_wall p hb (κ := 0) le_rfl hcontact w hw hbounded
    (fun t ht ↦ (hDiff t ht).hasDerivAt.ofReal_comp.congr_deriv (hVelocity t ht).symm) ?_
  intro s hs t ht
  rw [dividendStefanProfile_real_dirichlet_duhamel p hb hexercise hLip w hw hvalue hs ht]
  unfold sectorDuhamel
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with q hq
  have hqre : ((q : ℂ) * (t : ℂ)).re = q * t := by simp [Complex.mul_re]
  have hPos : 0 < s + ((q : ℂ) * (t : ℂ)).re := by
    rw [hqre]
    exact add_pos hs (mul_pos hq.1 ht)
  have hV := hVelocity _ hPos
  dsimp only [u] at hV
  simp only [flattenedWallForcing, id_eq, Complex.ofReal_one, Complex.ofReal_zero, zero_add,
    neg_smul, one_smul, hV, sub_eq_add_neg]

end AmericanPut.Dividends
