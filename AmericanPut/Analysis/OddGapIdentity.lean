import AmericanPut.Analysis.BoundaryMass

/-!
# The odd part of the first square-root continuation

Subtracting the real continuation at the two opposite square-root arguments
expresses the result through a hyperbolic sine moment of the same gap mass.
-/

namespace AmericanPut

open MeasureTheory Set

private theorem exp_sub_opposite_shifts (ρ z v : ℝ) :
    Real.exp (-(ρ - z) * v) - Real.exp (-(ρ + z) * v) =
      2 * Real.exp (-ρ * v) * Real.sinh (z * v) := by
  rw [show -(ρ - z) * v = -ρ * v + z * v by ring,
    show -(ρ + z) * v = -ρ * v + -(z * v) by ring,
    Real.exp_add, Real.exp_add, Real.sinh_eq]
  ring

private theorem gapMass_sub_opposite_shifts (ρ z b : ℝ) :
    gapMass (ρ + z) b - gapMass (ρ - z) b = -2 * gapSinhMass ρ z b := by
  rw [gapMass, gapMass, gapSinhMass,
    ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  linarith only [exp_sub_opposite_shifts ρ z v]

private theorem integrableOn_weighted_gap {u : ℝ → ℝ} {w : ℝ} (hw : w ≤ 1)
    (hu : Measurable u) (hu0 : ∀ t > 0, 0 ≤ u t)
    (hint : IntegrableOn (fun t ↦ Real.exp t * u t) (Ioi (0 : ℝ))) :
    IntegrableOn (fun t ↦ Real.exp (w * t) * u t) (Ioi (0 : ℝ)) := by
  apply hint.mono'
  · exact ((by fun_prop : Measurable (fun t : ℝ ↦ Real.exp (w * t))).mul hu).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hu0 t ht')]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_of_le_one_left ht'.le hw)) (hu0 t ht')

/-- The exact odd difference of the real square-root continuation after
substituting the mass balance at zero. -/
theorem initialGapInRoot_odd_mass (p : Parameters) {u : ℝ → ℝ}
    (hu : Measurable u) (hub : ∀ t > 0, u t ∈ Icc 0 (mu p))
    (hint : IntegrableOn (fun t ↦ Real.exp t * u t) (Ioi (0 : ℝ)))
    (hbalance : gapMass (rho p) (mu p) +
        (∫ t in Ioi (0 : ℝ), Real.exp t * gapMass (rho p) (u t)) =
      Real.exp (-rho p * mu p) / (1 - rho p))
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hminus : rho p - z ≠ 0) (hplus : rho p + z ≠ 0) :
    (1 - z ^ 2) * ((initialGapInRoot p u ((-z : ℝ) : ℂ)).re -
      (initialGapInRoot p u (z : ℂ)).re) / 2 =
      Real.sinh (z * mu p) * (gapMass (rho p) (mu p) +
        ∫ t in Ioi (0 : ℝ), Real.exp t * gapMass (rho p) (u t)) -
        gapSinhMass (rho p) z (mu p) -
        (1 - z ^ 2) * (∫ t in Ioi (0 : ℝ),
          Real.exp ((1 - z ^ 2) * t) * gapSinhMass (rho p) z (u t)) := by
  let ρ := rho p
  let μ := mu p
  let W : ℝ → ℝ := fun t ↦ Real.exp ((1 - z ^ 2) * t)
  let J : ℝ → ℝ := fun a ↦ ∫ t in Ioi (0 : ℝ), W t * (u t - gapMass a (u t))
  have hw : 1 - z ^ 2 ≤ 1 := by nlinarith [sq_nonneg z]
  have hi (a : ℝ) : IntegrableOn (fun t ↦ W t * (u t - gapMass a (u t))) (Ioi (0 : ℝ)) := by
    rw [show (fun t ↦ W t * (u t - gapMass a (u t))) =
        (fun t ↦ W t * u t) - (fun t ↦ W t * gapMass a (u t)) by
      funext t
      exact mul_sub _ _ _]
    exact (integrableOn_weighted_gap hw hu (fun t ht ↦ (hub t ht).1) hint).sub
      (integrableOn_weighted_gapMass hu (a := a) hw hub hint)
  have hJ : J (ρ - z) - J (ρ + z) =
      -2 * (∫ t in Ioi (0 : ℝ), W t * gapSinhMass ρ z (u t)) := by
    dsimp only [J]
    rw [← integral_sub (hi _) (hi _), ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    have hv := congrArg (W t * ·) (gapMass_sub_opposite_shifts ρ z (u t))
    linarith only [hv]
  have hplus' : (initialGapInRoot p u (z : ℂ)).re =
      (gapMass (ρ + z) μ - Real.exp (-(ρ + z) * μ) / (1 - ρ)) / (z ^ 2 - 1) +
        J (ρ + z) := by
    have h := congrArg Complex.re (initialGapInRoot_eq_real p u hz.2.ne hplus)
    simpa only [Complex.ofReal_re] using h
  have hminus' : (initialGapInRoot p u ((-z : ℝ) : ℂ)).re =
      (gapMass (ρ - z) μ - Real.exp (-(ρ - z) * μ) / (1 - ρ)) / (z ^ 2 - 1) +
        J (ρ - z) := by
    have hz' : -z ≠ 1 := by linarith [hz.1]
    have h := congrArg Complex.re
      (initialGapInRoot_eq_real p u hz' (by simpa only [← sub_eq_add_neg] using hminus))
    simpa only [Complex.ofReal_re, ← sub_eq_add_neg, neg_sq] using h
  have hden : z ^ 2 - 1 ≠ 0 := by
    nlinarith [mul_pos (sub_pos.mpr hz.2) (show 0 < 1 + z by linarith [hz.1])]
  have hexp : Real.exp (-(ρ - z) * μ) / (1 - ρ) -
      Real.exp (-(ρ + z) * μ) / (1 - ρ) =
        2 * Real.sinh (z * μ) * (Real.exp (-ρ * μ) / (1 - ρ)) := by
    rw [← sub_div, exp_sub_opposite_shifts]
    simp only [div_eq_mul_inv]
    ring
  change _ = Real.sinh (z * μ) * (gapMass ρ μ +
    ∫ t in Ioi (0 : ℝ), Real.exp t * gapMass ρ (u t)) - gapSinhMass ρ z μ -
    (1 - z ^ 2) * (∫ t in Ioi (0 : ℝ), W t * gapSinhMass ρ z (u t))
  calc
    _ = (gapMass (ρ + z) μ - gapMass (ρ - z) μ) / 2 +
        (Real.exp (-(ρ - z) * μ) / (1 - ρ) - Real.exp (-(ρ + z) * μ) / (1 - ρ)) / 2 +
        (1 - z ^ 2) * (J (ρ - z) - J (ρ + z)) / 2 := by
      rw [hminus', hplus']
      field_simp [hden]
      ring
    _ = _ := by
      rw [gapMass_sub_opposite_shifts, hexp, hJ]
      change gapMass ρ μ + (∫ t in Ioi (0 : ℝ), Real.exp t * gapMass ρ (u t)) =
        Real.exp (-ρ * μ) / (1 - ρ) at hbalance
      rw [hbalance]
      ring

/-- The derivative of the first continuation in the square-root variable
has strictly negative real part. -/
theorem initialGapInRoot_deriv_re_neg (p : Parameters) {u : ℝ → ℝ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hub : ∀ t > 0, u t ∈ Icc 0 (mu p))
    (hint : IntegrableOn (fun t ↦ Real.exp t * u t) (Ioi (0 : ℝ)))
    (hEq : SatisfiesGapEquation p u) :
    (deriv (initialGapInRoot p u) 0).re < 0 := by
  let G : ℝ → ℝ := fun x ↦ (initialGapInRoot p u (x : ℂ)).re
  have hd : HasDerivAt (initialGapInRoot p u) (deriv (initialGapInRoot p u) 0) 0 :=
    (analyticAt_initialGapInRoot p hu hM hdecay (z := 0)
      (by norm_num) (by norm_num)).differentiableAt.hasDerivAt
  have hg : HasDerivAt G (deriv (initialGapInRoot p u) 0).re 0 :=
    HasDerivAt.real_of_complex (by simpa only [Complex.ofReal_zero] using hd)
  have hmass : IntegrableOn (fun t ↦ Real.exp t * gapMass (rho p) (u t)) (Ioi (0 : ℝ)) := by
    simpa only [one_mul] using integrableOn_weighted_gapMass humeas (a := rho p) le_rfl hub hint
  have hbalance := initialGap_mass_balance p humeas hu hM hdecay hub hint hEq
  let r : ℝ := if rho p = 0 then 1 else min 1 |rho p|
  have hr : 0 < r := by
    dsimp only [r]
    split_ifs with hρ
    · norm_num
    · exact lt_min zero_lt_one (abs_pos.mpr hρ)
  have hr₁ : r ≤ 1 := by
    dsimp only [r]
    split_ifs
    · rfl
    · exact min_le_left _ _
  have h := neg_deriv_pos_of_odd_mass (mu_pos p) hr hr₁ humeas hub hg hmass
    (fun z hz ↦ by
      have hz₁ : z ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, hz.2.trans_le hr₁⟩
      apply initialGapInRoot_odd_mass p humeas hub hint hbalance hz₁
      · by_cases hρ : rho p = 0
        · simpa [hρ] using hz.1.ne'
        · have hlt : z < |rho p| := hz.2.trans_le (by simp [r, hρ])
          intro h
          rw [sub_eq_zero.mp h, abs_of_pos hz.1] at hlt
          exact (lt_irrefl _ hlt)
      · by_cases hρ : rho p = 0
        · simpa [hρ] using hz.1.ne'
        · have hlt : z < |rho p| := hz.2.trans_le (by simp [r, hρ])
          intro h
          have hneg : rho p = -z := eq_neg_of_add_eq_zero_left h
          rw [hneg, abs_neg, abs_of_pos hz.1] at hlt
          exact (lt_irrefl _ hlt))
  exact neg_pos.mp h

/-- The signed jump has a strictly positive leading coefficient. -/
theorem initialJumpPullback_deriv_re_pos (p : Parameters) {u : ℝ → ℝ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hub : ∀ t > 0, u t ∈ Icc 0 (mu p))
    (hint : IntegrableOn (fun t ↦ Real.exp t * u t) (Ioi (0 : ℝ)))
    (hEq : SatisfiesGapEquation p u) :
    0 < (deriv (initialJumpPullback p u) 0).re := by
  let F := initialGapInRoot p u
  let d := deriv F 0
  have hd : HasDerivAt F d 0 :=
    (analyticAt_initialGapInRoot p hu hM hdecay (z := 0)
      (by norm_num) (by norm_num)).differentiableAt.hasDerivAt
  have hs (c : ℂ) : HasDerivAt (fun w : ℂ ↦ F (c * w)) (d * c) 0 := by
    have hc : HasDerivAt (fun w : ℂ ↦ c * w) c 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
    have hd' : HasDerivAt F d (c * 0) := by simpa using hd
    exact hd'.comp 0 hc
  have hp : HasDerivAt (initialJumpPullback p u)
      ((d * (-Complex.I) - d * Complex.I) / (2 * (Real.pi : ℂ) * Complex.I)) 0 :=
    ((hs (-Complex.I)).sub (hs Complex.I)).div_const _
  have hquot : (d * (-Complex.I) - d * Complex.I) / (2 * (Real.pi : ℂ) * Complex.I) =
      -d / (Real.pi : ℂ) := by
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  have hnegative : d.re < 0 := initialGapInRoot_deriv_re_neg p humeas hu hM hdecay hub hint hEq
  rw [hp.deriv, hquot, Complex.div_ofReal_re, Complex.neg_re]
  exact div_pos (neg_pos.mpr hnegative) Real.pi_pos

/-- Finite rescaled gap mass bounds the extended gap at positive times. -/
theorem exists_exponential_bound_of_integrable_extendedBoundaryGap
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hmass : IntegrableOn (rescaledGap p b) (Ioi 0)) :
    ∃ M ≥ 0, ∀ t > 0, |extendedBoundaryGap p b t| ≤ M * Real.exp (-t) := by
  obtain ⟨M, hM, hbound⟩ := exists_exponential_bound_of_integrable_rescaledGap hb hmass
  refine ⟨M, hM, fun t ht ↦ ?_⟩
  rw [extendedBoundaryGap_eq ht.le]
  exact hbound t ht

/-- Leading jump positivity for the normalized exercise boundary given the
transformed equation and finite exponential mass. -/
theorem extendedBoundaryGap_initialJump_deriv_re_pos {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hint : IntegrableOn (rescaledGap p b) (Ioi (0 : ℝ)))
    (hEq : SatisfiesGapEquation p (extendedBoundaryGap p b)) :
    0 < (deriv (initialJumpPullback p (extendedBoundaryGap p b)) 0).re := by
  obtain ⟨M, hM, hd⟩ := exists_exponential_bound_of_integrable_extendedBoundaryGap hb hint
  have hu := continuous_extendedBoundaryGap hb
  refine initialJumpPullback_deriv_re_pos p hu.measurable hu.continuousOn hM hd
    (fun t _ ↦ extendedBoundaryGap_mem_Icc hb t) ?_ hEq
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  rw [extendedBoundaryGap_eq (show 0 < t from ht).le]
  rfl

/-- The first half-power coefficient of the boundary jump is nonzero. -/
theorem extendedBoundaryGap_initialJump_deriv_ne_zero
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hmass : IntegrableOn (rescaledGap p b) (Ioi 0))
    (hEq : SatisfiesGapEquation p (extendedBoundaryGap p b)) :
    deriv (initialJumpPullback p (extendedBoundaryGap p b)) 0 ≠ 0 := by
  have hpos := extendedBoundaryGap_initialJump_deriv_re_pos hb hmass hEq
  intro hzero
  simp [hzero] at hpos

end AmericanPut
