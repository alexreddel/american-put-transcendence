import AmericanPut.Analysis.StefanWeightedRestart
import AmericanPut.Dividends.StefanVelocity
import AmericanPut.Dividends.WallDuhamel

/-!
# The normalized dividend velocity satisfies the real wall equation
-/

namespace AmericanPut.Dividends

open Analysis Filter MeasureTheory Set
open scoped Interval NNReal

private noncomputable def expiryStrip (p : Parameters) (b : ℝ → ℝ) : Set ℝ :=
  Ioc (normalizedBoundaryGap p b 0) (heatSpot p p.strike)

private noncomputable def expiryMeasure (p : Parameters) (b : ℝ → ℝ) : Measure ℝ :=
  Measure.dirac (heatSpot p p.strike) + volume.restrict (expiryStrip p b)

private noncomputable instance expiryMeasure_isFinite (p : Parameters) (b : ℝ → ℝ) :
    IsFiniteMeasure (expiryMeasure p b) := by
  let : IsFiniteMeasure (volume.restrict (expiryStrip p b)) :=
    ⟨by simpa only [Measure.restrict_apply_univ, expiryStrip] using measure_Ioc_lt_top⟩
  unfold expiryMeasure
  infer_instance

private noncomputable def expiryDensity (p : Parameters) (y : ℝ) : ℝ :=
  if y = heatSpot p p.strike then expiryPayoffJump p else -heatSourceWeight p y

private theorem measurable_expiryDensity (p : Parameters) : Measurable (expiryDensity p) := by
  unfold expiryDensity
  exact measurable_const.ite (measurableSet_singleton _) (heatSourceWeight_continuous p).measurable.neg

private theorem ae_expiryDensity_eq_neg (p : Parameters) (b : ℝ → ℝ) :
    expiryDensity p =ᵐ[volume.restrict (expiryStrip p b)] fun y ↦ -heatSourceWeight p y := by
  filter_upwards [(volume.restrict (expiryStrip p b)).ae_ne (heatSpot p p.strike)] with y hy
  simp only [expiryDensity, ite_eq_right hy]

private theorem integrableOn_heatSourceWeight (p : Parameters) (b : ℝ → ℝ) :
    IntegrableOn (heatSourceWeight p) (expiryStrip p b) :=
  (heatSourceWeight_continuous p).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem integrable_expiryDensity (p : Parameters) (b : ℝ → ℝ) :
    Integrable (expiryDensity p) (expiryMeasure p b) := by
  exact (integrable_dirac (eNorm_lt_top)).add_measure
    ((integrableOn_heatSourceWeight p b).neg.congr (ae_expiryDensity_eq_neg p b).symm)

private theorem initialLayer_eq_free (p : Parameters) (b : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    stefanInitialLayer (normalizedBoundaryGap p b) 1 (expiryMeasure p b) (expiryDensity p) t y =
      dividendStefanFree p b t (normalizedBoundaryGap p b t + y) := by
  let u := normalizedBoundaryGap p b
  let F := fun z : ℝ ↦ stefanGaussian 1 t (y + u t - z) * expiryDensity p z
  have hG : Continuous (fun z : ℝ ↦ stefanGaussian 1 t (y + u t - z)) := by
    have h : Continuous (stefanGaussian 1 t) := continuous_iff_continuousAt.mpr
      fun x ↦ (hasDerivAt_stefanGaussian_space 1 t x).continuousAt
    exact h.comp (continuous_const.sub continuous_id)
  have hF : Integrable F (volume.restrict (expiryStrip p b)) := by
    have hi : IntegrableOn (fun z ↦ stefanGaussian 1 t (y + u t - z) * -heatSourceWeight p z)
        (expiryStrip p b) :=
      (hG.mul (heatSourceWeight_continuous p).neg).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    exact hi.congr ((ae_expiryDensity_eq_neg p b).mono fun z hz ↦
      congrArg (stefanGaussian 1 t (y + u t - z) * ·) hz.symm)
  have hδ : Integrable F (Measure.dirac (heatSpot p p.strike)) := integrable_dirac eNorm_lt_top
  change (∫ z, F z ∂expiryMeasure p b) = _
  rw [expiryMeasure, integral_add_measure hδ hF, integral_dirac]
  rw [dividendStefanFree_eq_expiryStrip p b ht]
  have hStrip : (∫ z in expiryStrip p b, F z) =
      -(Real.exp (-t) * ∫ z in expiryStrip p b, heatSourceWeight p z * heatGaussian t (u t + y - z)) := by
    rw [← integral_const_mul, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_expiryDensity_eq_neg p b] with z hz
    dsimp [F]
    simp only [hz, stefanGaussian, sub_self, zero_mul, add_zero, neg_one_mul]
    rw [show y + u t - z = u t + y - z by ring]
    ring
  rw [hStrip]
  change stefanGaussian 1 t (y + u t - heatSpot p p.strike) * expiryDensity p (heatSpot p p.strike) +
    _ = _
  simp only [expiryDensity, stefanGaussian, sub_self, zero_mul, add_zero, neg_one_mul, ite_true]
  rw [show y + u t - heatSpot p p.strike = u t + y - heatSpot p p.strike by ring]
  change _ = Real.exp (-t) * (expiryPayoffJump p * heatGaussian t (u t + y - heatSpot p p.strike) -
    ∫ z in expiryStrip p b, heatSourceWeight p z * heatGaussian t (u t + y - z))
  ring

private theorem profile_eq_weightedLayers (p : Parameters) (b : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    dividendStefanProfile p b t y =
      stefanInitialLayer (normalizedBoundaryGap p b) 1 (expiryMeasure p b) (expiryDensity p) t y +
      stefanSourceLayer (normalizedBoundaryGap p b) (dividendStefanDensity p b) 1 t y := by
  rw [dividendStefanProfile_eq_calendar, initialLayer_eq_free p b ht]
  apply congrArg (dividendStefanFree p b t (normalizedBoundaryGap p b t + y) + ·)
  unfold stefanSourceLayer
  apply intervalIntegral.integral_congr
  intro r _
  simp only [stefanGaussian, sub_self, zero_mul, add_zero, neg_one_mul]
  rw [add_comm (normalizedBoundaryGap p b t) y]

private noncomputable def wallExtension (p : Parameters) (b : ℝ → ℝ) (t y : ℝ) : ℝ :=
  let u := normalizedBoundaryGap p b
  stefanInitialLayer u 1 (expiryMeasure p b) (expiryDensity p) t y +
    ∫ r in Ioc 0 t, stefanGaussian 1 (t - r) (y + u t - u r) * dividendStefanDensity p b r

set_option maxHeartbeats 800000 in
private theorem measurable_wallExtension (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b) :
    Measurable (Function.uncurry (wallExtension p b)) := by
  let u := normalizedBoundaryGap p b
  have hu : Measurable u := (continuous_normalizedGap p hb).measurable
  have hf := measurable_dividendStefanDensity p hb
  have hρ := measurable_expiryDensity p
  let A (q : (ℝ × ℝ) × ℝ) := stefanGaussian 1 q.1.1 (q.1.2 + u q.1.1 - q.2) * expiryDensity p q.2
  let S : Set ((ℝ × ℝ) × ℝ) := { q | 0 < q.2 ∧ q.2 ≤ q.1.1 }
  let G (q : (ℝ × ℝ) × ℝ) :=
    stefanGaussian 1 (q.1.1 - q.2) (q.1.2 + u q.1.1 - u q.2) * dividendStefanDensity p b q.2
  have hA : Measurable A := by unfold A stefanGaussian heatGaussian; fun_prop
  have hS : MeasurableSet S := by
    change MeasurableSet ({q : (ℝ × ℝ) × ℝ | (0 : ℝ) < q.2} ∩ {q | q.2 ≤ q.1.1})
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hG : Measurable G := by unfold G stefanGaussian heatGaussian; fun_prop
  have hI : Measurable (fun q : ℝ × ℝ ↦ ∫ z, A (q, z) ∂expiryMeasure p b) :=
    hA.stronglyMeasurable.integral_prod_right'.measurable
  have hR : Measurable (fun q : ℝ × ℝ ↦ ∫ z, S.indicator G (q, z)) :=
    (hG.indicator hS).stronglyMeasurable.integral_prod_right'.measurable
  have heq : Function.uncurry (wallExtension p b) =
      (fun q : ℝ × ℝ ↦ (∫ z, A (q, z) ∂expiryMeasure p b) + ∫ z, S.indicator G (q, z)) := by
    funext q
    change wallExtension p b q.1 q.2 = (∫ z, A (q, z) ∂expiryMeasure p b) +
      ∫ z, S.indicator G (q, z)
    apply congrArg ((∫ z, A (q, z) ∂expiryMeasure p b) + ·)
    have he : (fun z ↦ S.indicator G (q, z)) = (Ioc (0 : ℝ) q.1).indicator (fun z ↦ G (q, z)) := by
      funext z
      rfl
    rw [he, integral_indicator measurableSet_Ioc]
  rw [heq]
  exact hI.add hR

private theorem wallExtension_eq_profile (p : Parameters) (b : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    wallExtension p b t y = dividendStefanProfile p b t y := by
  rw [profile_eq_weightedLayers p b ht]
  simp only [wallExtension, stefanSourceLayer, intervalIntegral.integral_of_le ht.le]

set_option maxHeartbeats 1650000 in
/-- In the flattened real equation the normalized velocity has advection
by the boundary velocity and killing rate one. The zero extension across the
exercise wall removes the even wall source upon reflection. -/
theorem dividendStefanProfile_real_dirichlet_duhamel (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hexercise : ∀ stock > 0, ∀ t > 0, stock ≤ b t → premiumPut p b stock t = p.strike - stock)
    (hLip : ∀ ε > 0, ∃ C : ℝ≥0, LipschitzOnWith C (normalizedBoundaryGap p b) (Ici ε))
    (w : ℝ → DirichletProfile) (hw : ContinuousOn w (Ioi 0))
    (hvalue : ∀ t > 0, ∀ x ≥ 0, (w t).val.1 x = (dividendStefanProfile p b t x : ℂ))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    w (s + t) = dirichletHeat (t : ℂ) (dirichletValue (w s)) +
      sectorDuhamel dirichletHeat id (fun z ↦ flattenedWallForcing 1
        (deriv (normalizedBoundaryGap p b) (s + z.re)) (w (s + z.re))) (t : ℂ) := by
  let a := normalizedBoundaryGap p b
  let d := deriv a
  let f := dividendStefanDensity p b
  let T := s + t
  let E (x : ℝ) := ∫ r in s..T, heatGaussian (T - r) x * f r
  have hT : s < T := lt_add_of_pos_right s ht
  have hT₀ := hs.trans hT
  rcases normalizedBoundaryGap_contDiff_of_lipschitz p hb hexercise hLip with ⟨hDiff, hd⟩
  have hf := continuousOn_dividendStefanDensity p hb hd
  refine flattenedWall_dirichlet_mild_of_wholeLine (measurable_wallExtension p hb) (measurable_deriv a) hd hw
    (fun v hv x hx ↦ by
      rw [wallExtension_eq_profile p b hv]
      exact dividendStefanProfile_eq_zero_of_neg p hb hexercise hLip hv hx)
    (fun v hv x hx ↦ by
      rw [wallExtension_eq_profile p b hv]
      exact hvalue v hv x hx)
    hs ht (E := E) (fun x ↦ by simp only [E, heatGaussian_neg]) ?_
  intro y
  have hhalf : 0 < T / 2 := half_pos hT₀
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hd.abs.add hf.abs).mono (s := Ioi 0) (t := Icc (T / 2) T) fun v hv ↦ hhalf.trans_le hv.1)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM T ⟨(half_lt_self hT₀).le, le_rfl⟩)
  have hgI : IntervalIntegrable (fun r ↦ |d r|) volume 0 T := by
    have h := ((normalizedBoundaryGap_antitone p hb).neg.monotoneOn
      (s := uIcc (0 : ℝ) T)).intervalIntegrable_deriv.neg
    have hi : IntervalIntegrable (deriv a) volume 0 T := by
      change IntervalIntegrable (-deriv (-a)) volume 0 T at h
      rw [deriv.neg'] at h
      simpa only [Pi.neg_def, neg_neg] using h
    simpa only [d, Real.norm_eq_abs] using hi.norm
  have hfI : IntervalIntegrable (fun r ↦ |f r|) volume 0 T := by
    simpa only [f, Real.norm_eq_abs] using (intervalIntegrable_dividendStefanDensity p hb 0 T).norm
  let R (v x : ℝ) := stefanInitialLayer a 1 (expiryMeasure p b) (expiryDensity p) v x +
    stefanSourceLayer a f 1 v x
  have hR v (hv : 0 < v) x : R v x = wallExtension p b v x := by
    exact (profile_eq_weightedLayers p b hv x).symm.trans (wallExtension_eq_profile p b hv x).symm
  have h := stefanWeightedLayer_eq_heatDuhamel_from_time
    (continuous_normalizedGap p hb).measurable (measurable_deriv a)
    (measurable_dividendStefanDensity p hb) (measurable_expiryDensity p) (integrable_expiryDensity p b)
    hs hT (k := 1) (by norm_num) hM₀ y (continuous_normalizedGap p hb).continuousOn
    (fun v hv ↦ (hDiff v hv.1).hasDerivAt) (hd.mono fun v hv ↦ hs.trans_le hv.1) hgI hfI
    (fun r hr ↦ by
      have hh := hM r ⟨hr.1.le, hr.2⟩
      change ‖|d r| + |f r|‖ ≤ M at hh
      rwa [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hh)
  change R T y = (∫ x, heatGaussian (T - s) (y - x) * R s x) + E y +
    ∫ v in s..T, ∫ x, heatForcingKernel 1 (1 - 1 + d v) (T - v) y x * R v x at h
  simp only [sub_self, zero_add, hR T hT₀, hR s hs] at h
  rw [show T - s = t by dsimp [T]; ring] at h
  rw [h]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hT.le
  intro v hv
  simp only [hR v (hs.trans hv.1), T, d]

end AmericanPut.Dividends
