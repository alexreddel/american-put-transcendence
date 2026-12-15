import AmericanPut.Analysis.DirichletHeatAnalytic

/-!
# The sector Duhamel integral at positive real time

Evaluating the segment integral at a spatial point and changing variables
recovers the ordinary real-time integral of the heat evolution.
-/

namespace AmericanPut.Analysis

open Complex MeasureTheory Set
open scoped BoundedContinuousFunction

private noncomputable def profileValueAt (x : ℝ) : DirichletProfile →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ x).comp
    ((ContinuousLinearMap.fst ℂ (ℝ →ᵇ ℂ) (ℝ →ᵇ ℂ)).comp dirichletProfiles.subtypeL)

private theorem dirichletProfile_eq_of_nonneg_value_eq {v w : DirichletProfile}
    (h : ∀ x ≥ 0, v.val.1 x = w.val.1 x) : v = w := by
  have hv : v.val.1 = w.val.1 := by
    apply BoundedContinuousFunction.ext
    intro x
    by_cases hx : 0 ≤ x
    · exact h x hx
    · have he := h (-x) (neg_nonneg.mpr (le_of_not_ge hx))
      rw [v.property.1, w.property.1, neg_inj] at he
      exact he
  apply Subtype.ext
  refine Prod.ext hv (BoundedContinuousFunction.ext fun x ↦ ?_)
  exact (hv ▸ v.property.2 x).unique (w.property.2 x)

/-- At a positive real time the value of the sector Duhamel term agrees
with the pointwise real-time integral along the interval of evolution. -/
theorem sectorDuhamel_dirichletHeat_real_value_of_forcing
    {f : ℝ → HalfLineForcing} (hf : ContinuousOn f (Ioi 0))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    (sectorDuhamel dirichletHeat id (fun z ↦ f (s + z.re)) (t : ℂ)).val.1 x =
      ∫ u in s..s + t, (dirichletHeat ((s + t - u : ℝ) : ℂ) (f u)).val.1 x := by
  let δ := t + 1
  let W := fun z : ℂ ↦ f (s + z.re)
  let F := fun q : ℝ ↦ (t : ℂ) • dirichletHeat ((1 - (q : ℂ)) * (t : ℂ)) (W ((q : ℂ) * t))
  have hz : (t : ℂ) ∈ timeSector δ :=
    ⟨by simpa using ht, by simp [δ, norm_real, Real.norm_eq_abs, abs_of_pos ht]⟩
  have hW : ContinuousOn W (timeSector δ) :=
    hf.comp (continuous_const.add Complex.continuous_re).continuousOn
      (fun z hz' ↦ show 0 < s + z.re from add_pos hs (timeSector_re_pos hz'))
  have htime : MapsTo (fun z : ℂ ↦ s + z.re) (timeSector δ) (Icc s (s + δ)) := by
    intro z hz'
    exact ⟨le_add_of_nonneg_right (timeSector_re_pos hz').le,
      add_le_add_right ((Complex.re_le_norm z).trans hz'.2.le) s⟩
  have hsub : Icc s (s + δ) ⊆ Ioi 0 := fun _ hr ↦ hs.trans_le hr.1
  have hcN : ContinuousOn (fun r : ℝ ↦ ‖f r‖) (Icc s (s + δ)) :=
    (hf.mono hsub).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcN).bddAbove
  have hM' : ∀ z ∈ timeSector δ, ‖id (W z)‖ ≤ M := fun z h ↦ hM ⟨_, htime h, rfl⟩
  let C := max (2 * (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt (8 * Real.pi) * Real.sqrt δ)
    (8 * (Real.sqrt (4 * Real.pi))⁻¹)
  have hC : 0 ≤ C := (by positivity : 0 ≤ 8 * (Real.sqrt (4 * Real.pi))⁻¹).trans (le_max_right ..)
  have hbound z (hz' : z ∈ timeSector δ) : ‖dirichletHeat z‖ * Real.sqrt ‖z‖ ≤ C :=
    norm_dirichletHeat_mul_sqrt_le hz'
  have hF : IntegrableOn F (Ioo (0 : ℝ) 1) :=
    integrable_sectorDuhamel (continuousOn_dirichletHeat δ) continuous_id hW hC hbound hM' hz
  let E := profileValueAt x
  let g := fun u : ℝ ↦ (dirichletHeat ((s + t - u : ℝ) : ℂ) (f u)).val.1 x
  change E (∫ q in Ioo (0 : ℝ) 1, F q) = ∫ u in s..s + t, g u
  rw [← E.integral_comp_comm hF, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = ∫ q in (0 : ℝ)..1, t • g (s + q * t) := by
      apply intervalIntegral.integral_congr
      intro q _
      change E (F q) = t • g (s + q * t)
      have he : (1 - (q : ℂ)) * (t : ℂ) = ((s + t - (s + q * t) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [show E (F q) = (t : ℂ) • E (dirichletHeat ((1 - (q : ℂ)) * (t : ℂ))
        (W ((q : ℂ) * t))) from E.map_smul _ _, he]
      simp only [W, ← ofReal_mul, ofReal_re]
      rfl
    _ = t • ∫ q in (0 : ℝ)..1, g (s + q * t) := intervalIntegral.integral_smul t _
    _ = ∫ u in (0 : ℝ)..t, g (s + u) := by
      simpa only [zero_mul, one_mul] using
        intervalIntegral.smul_integral_comp_mul_right (fun u : ℝ ↦ g (s + u)) (a := 0) (b := 1) t
    _ = _ := by
      simpa only [add_zero] using intervalIntegral.integral_comp_add_left g (a := 0) (b := t) s

/-- Evaluating the autonomous Duhamel integral at positive real time. -/
theorem sectorDuhamel_dirichletHeat_real_value
    {w : ℝ → DirichletProfile} {N : DirichletProfile → HalfLineForcing}
    (hw : ContinuousOn w (Ioi 0)) (hN : Continuous N)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    (sectorDuhamel dirichletHeat N (fun z ↦ w (s + z.re)) (t : ℂ)).val.1 x =
      ∫ u in s..s + t, (dirichletHeat ((s + t - u : ℝ) : ℂ) (N (w u))).val.1 x :=
  sectorDuhamel_dirichletHeat_real_value_of_forcing (hN.comp_continuousOn hw) hs ht x

/-- A pointwise real Duhamel formula with time-dependent forcing gives the
profile-valued sector Duhamel formula at positive real time. -/
theorem real_dirichlet_mild_of_pointwise_of_forcing
    {w : ℝ → DirichletProfile} {f : ℝ → HalfLineForcing}
    (hf : ContinuousOn f (Ioi 0)) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hpoint : ∀ x ≥ 0, (w (s + t)).val.1 x = (dirichletHeat (t : ℂ) (dirichletValue (w s))).val.1 x +
      ∫ u in s..s + t, (dirichletHeat ((s + t - u : ℝ) : ℂ) (f u)).val.1 x) :
    w (s + t) = dirichletHeat (t : ℂ) (dirichletValue (w s)) +
      sectorDuhamel dirichletHeat id (fun z ↦ f (s + z.re)) (t : ℂ) := by
  apply dirichletProfile_eq_of_nonneg_value_eq
  intro x hx
  rw [hpoint x hx, ← sectorDuhamel_dirichletHeat_real_value_of_forcing hf hs ht x]
  rfl

/-- A pointwise real Duhamel formula on the nonnegative half-line gives
the profile-valued sector Duhamel formula on positive real time. -/
theorem real_dirichlet_mild_of_pointwise
    {w : ℝ → DirichletProfile} {N : DirichletProfile → HalfLineForcing}
    (hw : ContinuousOn w (Ioi 0)) (hN : Continuous N) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hpoint : ∀ x ≥ 0, (w (s + t)).val.1 x = (dirichletHeat (t : ℂ) (dirichletValue (w s))).val.1 x +
      ∫ u in s..s + t, (dirichletHeat ((s + t - u : ℝ) : ℂ) (N (w u))).val.1 x) :
    w (s + t) = dirichletHeat (t : ℂ) (dirichletValue (w s)) +
      sectorDuhamel dirichletHeat N (fun z ↦ w (s + z.re)) (t : ℂ) :=
  real_dirichlet_mild_of_pointwise_of_forcing (hN.comp_continuousOn hw) hs ht hpoint

end AmericanPut.Analysis
