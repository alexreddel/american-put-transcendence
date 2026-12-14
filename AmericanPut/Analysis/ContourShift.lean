import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.LinearCombination

/-!
# Shifting a vertical contour across a cut

Apply the unbounded rectangle theorem to the upper bank and to the lower
bank after the holomorphic rotation `s ↦ -s`.
-/

namespace AmericanPut

open Complex Filter MeasureTheory Set
open scoped Topology Interval

/-- An upward vertical contour integral, with the lower bank reflected. -/
noncomputable def bankVertical (upper reflectedLower : ℂ → ℂ) (x : ℝ) : ℂ :=
  I * ((∫ y in Ioi (0 : ℝ), upper (x + y * I)) +
    (∫ y in Ioi (0 : ℝ), reflectedLower (-x + y * I)))

/-- The difference of vertical contour integrals equals the integral of
the lower-minus-upper trace. -/
theorem bankVertical_sub_eq_integral_jump {upper reflectedLower : ℂ → ℂ}
    {a b : ℝ} (hab : a ≤ b)
    (hUc : ContinuousOn upper ([[a, b]] ×ℂ Ici 0))
    (hLc : ContinuousOn reflectedLower ([[-b, -a]] ×ℂ Ici 0))
    (hUd : ∀ z ∈ (Ioo a b ×ℂ Ioi 0), DifferentiableAt ℂ upper z)
    (hLd : ∀ z ∈ (Ioo (-b) (-a) ×ℂ Ioi 0), DifferentiableAt ℂ reflectedLower z)
    (hUa : IntegrableOn (fun y : ℝ ↦ upper (a + y * I)) (Ioi (0 : ℝ)))
    (hUb : IntegrableOn (fun y : ℝ ↦ upper (b + y * I)) (Ioi (0 : ℝ)))
    (hLa : IntegrableOn (fun y : ℝ ↦ reflectedLower (-a + y * I)) (Ioi (0 : ℝ)))
    (hLb : IntegrableOn (fun y : ℝ ↦ reflectedLower (-b + y * I)) (Ioi (0 : ℝ)))
    (hUtail : Tendsto upper (comap im atTop ⊓ 𝓟 ([[a, b]] ×ℂ univ)) (𝓝 0))
    (hLtail : Tendsto reflectedLower (comap im atTop ⊓ 𝓟 ([[-b, -a]] ×ℂ univ)) (𝓝 0)) :
    bankVertical upper reflectedLower b - bankVertical upper reflectedLower a =
      ∫ x in a..b, reflectedLower (-(x : ℂ)) - upper x := by
  have hba := neg_le_neg hab
  have hU := integral_boundary_unbounded_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
    0 hUc ∅ countable_empty
    (by simpa only [sdiff_empty, min_eq_left hab, max_eq_right hab] using hUd) hUa hUb hUtail
  have hL := integral_boundary_unbounded_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
    0 hLc ∅ countable_empty
    (by simpa only [sdiff_empty, min_eq_left hba, max_eq_right hba] using hLd) hLb hLa hLtail
  have hl : (∫ t in -b..(-a), reflectedLower (t : ℂ)) =
      ∫ t in a..b, reflectedLower (-(t : ℂ)) := by
    symm
    simpa only [ofReal_neg] using
      (intervalIntegral.integral_comp_neg (f := fun t : ℝ ↦ reflectedLower (t : ℂ))
        (a := a) (b := b))
  have hucont : ContinuousOn (fun x : ℝ ↦ upper (x : ℂ)) [[a, b]] :=
    hUc.comp continuous_ofReal.continuousOn (fun x hx ↦ by simpa [mem_reProdIm] using hx)
  have hlcont : ContinuousOn (fun x : ℝ ↦ reflectedLower (-(x : ℂ))) [[a, b]] :=
    hLc.comp continuous_ofReal.neg.continuousOn (fun x hx ↦ by
      rw [uIcc_of_le hab] at hx
      simp only [mem_reProdIm, neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, mem_Ici,
        le_refl, and_true, uIcc_of_le hba, mem_Icc]
      exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩)
  rw [intervalIntegral.integral_sub hlcont.intervalIntegrable hucont.intervalIntegrable]
  simp only [ofReal_zero, zero_mul, add_zero, smul_eq_mul, ofReal_neg] at hU hL
  rw [hl] at hL
  unfold bankVertical
  linear_combination hU - hL

end AmericanPut
