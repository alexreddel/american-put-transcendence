import AmericanPut.Dividends.StefanVelocity
import AmericanPut.Analysis.HeatGaussianSemigroup

/-! # Uniform bounds for the dividend Stefan profile -/

namespace AmericanPut.Dividends

open Analysis Filter MeasureTheory Set
open scoped Interval NNReal Topology

theorem integral_abs_dividendStefanDensity_bound (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ (normalizedBoundaryGap p b) s) :
    ∃ M ≥ 0, ∀ T ≥ 0, (∫ r in (0 : ℝ)..T, |dividendStefanDensity p b r|) ≤ M := by
  let u := normalizedBoundaryGap p b
  obtain ⟨C, hC, hW⟩ := dividendStefanWeight_bound p hb
  refine ⟨C * u 0, mul_nonneg hC (normalizedBoundaryGap_nonneg p hb 0), ?_⟩
  intro T hT
  have hcont : ContinuousOn (fun r ↦ -u r) (Icc 0 T) := (continuous_normalizedGap p hb).neg.continuousOn
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt (fun r ↦ -u r) |deriv u s| s := by
    rw [abs_of_nonpos ((normalizedBoundaryGap_antitone p hb).deriv_nonpos)]
    exact (hDiff s hs.1).hasDerivAt.neg
  have hi : IntervalIntegrable (fun s ↦ |deriv u s|) volume 0 T := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · rwa [uIcc_of_le hT]
    · simpa only [min_eq_left hT, max_eq_right hT] using hd
    · exact fun s _ ↦ abs_nonneg (deriv u s)
  calc
    _ ≤ ∫ r in (0 : ℝ)..T, C * |deriv u r| := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hT
        (intervalIntegrable_dividendStefanDensity p hb 0 T).abs (hi.const_mul C)
      intro r _
      rw [dividendStefanDensity, abs_mul]
      exact mul_le_mul_of_nonneg_right (hW r) (abs_nonneg _)
    _ = C * (-u T - -u 0) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont hd hi]
    _ ≤ C * u 0 := mul_le_mul_of_nonneg_left (by linarith [normalizedBoundaryGap_nonneg p hb T]) hC

private theorem hasDerivAt_expiryStrip_heat (p : Parameters) {t a c : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun z ↦ ∫ y in a..c, heatSourceWeight p y * heatGaussian t (z - y))
      (∫ y in a..c, heatSourceWeight p y * deriv (heatGaussian t) (x - y)) x := by
  let F (z y : ℝ) := heatSourceWeight p y * heatGaussian t (z - y)
  let D (z y : ℝ) := heatSourceWeight p y * deriv (heatGaussian t) (z - y)
  let M := (Real.sqrt (4 * Real.pi))⁻¹ / t
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hF (z : ℝ) : Continuous (F z) :=
    (heatSourceWeight_continuous p).mul
      ((continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_heatGaussian_space t y).continuousAt).comp
        (continuous_const.sub continuous_id))
  have hD (z : ℝ) : Measurable (D z) :=
    (heatSourceWeight_continuous p).measurable.mul
      ((measurable_deriv (heatGaussian t)).comp (continuous_const.sub continuous_id).measurable)
  have hI : IntervalIntegrable (fun y ↦ |heatSourceWeight p y| * M) volume a c :=
    (((heatSourceWeight_continuous p).abs.mul continuous_const).intervalIntegrable a c)
  change HasDerivAt (fun z ↦ ∫ y in a..c, F z y) (∫ y in a..c, D x y) x
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := D) (s := univ) univ_mem
    (Eventually.of_forall fun z ↦ (hF z).aestronglyMeasurable.restrict)
    ((hF x).intervalIntegrable a c) (hD x).aestronglyMeasurable ?_ hI ?_).2
  · refine Eventually.of_forall fun y _ z _ ↦ ?_
    dsimp only [D]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_deriv_heatGaussian_le ht _) (abs_nonneg _)
  · refine Eventually.of_forall fun y _ z _ ↦ ?_
    have h := ((hasDerivAt_heatGaussian_space t (z - y)).comp z ((hasDerivAt_id z).sub_const y)).const_mul
      (heatSourceWeight p y)
    simpa only [F, D, Function.comp_def, id_eq, mul_one, (hasDerivAt_heatGaussian_space t _).deriv] using h

theorem dividendStefanFreeDx_eq_expiryStrip (p : Parameters) (b : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    dividendStefanFreeDx p b t x = Real.exp (-t) *
      (expiryPayoffJump p * deriv (heatGaussian t) (x - heatSpot p p.strike) -
        ∫ y in Ioc (normalizedBoundaryGap p b 0) (heatSpot p p.strike),
          heatSourceWeight p y * deriv (heatGaussian t) (x - y)) := by
  have hF := hasDerivAt_dividendStefanFree p b ht x
  have ha := normalizedBoundaryGap_zero_le_heatSpot_strike p b
  have hI := hasDerivAt_expiryStrip_heat p ht (a := normalizedBoundaryGap p b 0) (c := heatSpot p p.strike) x
  simp only [intervalIntegral.integral_of_le ha] at hI
  have hG := ((hasDerivAt_heatGaussian_space t (x - heatSpot p p.strike)).comp x
    ((hasDerivAt_id x).sub_const (heatSpot p p.strike))).const_mul (expiryPayoffJump p)
  have h := (hG.sub hI).const_mul (Real.exp (-t))
  rw [mul_one, ← (hasDerivAt_heatGaussian_space t (x - heatSpot p p.strike)).deriv] at h
  have he (z : ℝ) := dividendStefanFree_eq_expiryStrip p b ht z
  rw [← hF.deriv]
  apply HasDerivAt.deriv
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall he

/-- The compact expiry data act on bounded kernels with a uniform norm. -/
theorem exists_dividendStefanExpiryMass_bound (p : Parameters) (b : ℝ → ℝ) :
    ∃ M ≥ 0, ∀ (x : ℝ) (K : ℝ → ℝ) (C : ℝ), 0 ≤ C →
      (∀ y ∈ Icc (normalizedBoundaryGap p b 0) (heatSpot p p.strike), |K (x - y)| ≤ C) →
      |expiryPayoffJump p * K (x - heatSpot p p.strike) -
        ∫ y in Ioc (normalizedBoundaryGap p b 0) (heatSpot p p.strike), heatSourceWeight p y * K (x - y)| ≤ M * C := by
  let a := normalizedBoundaryGap p b 0
  let c := heatSpot p p.strike
  have ha : a ≤ c := normalizedBoundaryGap_zero_le_heatSpot_strike p b
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := a) (b := c)).exists_bound_of_continuousOn
    (heatSourceWeight_continuous p).continuousOn
  let M₀ := max 0 A
  let M := |expiryPayoffJump p| + M₀ * volume.real (Ioc a c)
  have hM₀ : 0 ≤ M₀ := le_max_left _ _
  refine ⟨M, by dsimp [M]; positivity, fun x K C hC hK ↦ ?_⟩
  have hI : |∫ y in Ioc a c, heatSourceWeight p y * K (x - y)| ≤
      M₀ * volume.real (Ioc a c) * C := by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := M₀ * C) measure_Ioc_lt_top ?_).trans_eq (by ring)
    intro y hy
    rw [norm_mul, Real.norm_eq_abs (K (x - y))]
    exact mul_le_mul ((hA y ⟨hy.1.le, hy.2⟩).trans (le_max_right _ _))
      (hK y ⟨hy.1.le, hy.2⟩) (abs_nonneg _) hM₀
  exact (abs_sub _ _).trans (by
    rw [abs_mul, show M * C = |expiryPayoffJump p| * C + M₀ * volume.real (Ioc a c) * C by
      dsimp only [M]; ring]
    exact add_le_add (mul_le_mul_of_nonneg_left (hK c ⟨ha, le_rfl⟩) (abs_nonneg _)) hI)

theorem dividendStefanFree_eq_stefanGaussian (p : Parameters) (b : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    dividendStefanFree p b t x = expiryPayoffJump p * stefanGaussian 1 t (x - heatSpot p p.strike) -
      ∫ y in Ioc (normalizedBoundaryGap p b 0) (heatSpot p p.strike),
         heatSourceWeight p y * stefanGaussian 1 t (x - y) := by
  rw [dividendStefanFree_eq_expiryStrip p b ht, mul_sub]
  simp only [stefanGaussian, sub_self, zero_mul, add_zero, neg_one_mul, ← integral_const_mul, mul_left_comm]

theorem dividendStefanFreeDx_eq_stefanGaussian (p : Parameters) (b : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    dividendStefanFreeDx p b t x = expiryPayoffJump p * deriv (stefanGaussian 1 t) (x - heatSpot p p.strike) -
      ∫ y in Ioc (normalizedBoundaryGap p b 0) (heatSpot p p.strike),
         heatSourceWeight p y * deriv (stefanGaussian 1 t) (x - y) := by
  rw [dividendStefanFreeDx_eq_expiryStrip p b ht, mul_sub]
  simp only [(hasDerivAt_heatGaussian_space _ _).deriv, (hasDerivAt_stefanGaussian_space _ _ _).deriv,
    stefanGaussian, sub_self, zero_mul, add_zero, neg_one_mul, ← integral_const_mul, mul_left_comm]
set_option maxHeartbeats 650000 in
theorem uniform_dividendStefanProfile_bounds (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hLip : ∀ ε > 0, ∃ C : ℝ≥0, LipschitzOnWith C (normalizedBoundaryGap p b) (Ici ε))
    (hDiff : ∀ s > 0, DifferentiableAt ℝ (normalizedBoundaryGap p b) s)
    {ε : ℝ} (hε : 0 < ε) : ∃ C ≥ 0, ∀ s ≥ 2 * ε, ∀ y > 0,
      |dividendStefanProfile p b s y| ≤ C ∧ DifferentiableAt ℝ (dividendStefanProfile p b s) y ∧
        |deriv (dividendStefanProfile p b s) y| ≤ C := by
  let u := normalizedBoundaryGap p b
  let δ := min ε 1
  let C₀ := (Real.sqrt (4 * Real.pi))⁻¹
  let K₀ := C₀ * (Real.sqrt δ)⁻¹
  let K₁ := C₀ / δ
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀, C₀]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁, C₀]; positivity
  obtain ⟨B, hB⟩ := hLip ε hε
  obtain ⟨M, hM, hG⟩ := dividendStefanDensity_bound_on_tail p hb hLip hε
  obtain ⟨V, hV, hmass⟩ := integral_abs_dividendStefanDensity_bound p hb hDiff
  obtain ⟨E, hE, hExpiry⟩ := exists_dividendStefanExpiryMass_bound p b
  let C := K₀ * (1 + V) + C₀ * M * (2 * Real.sqrt δ) + K₀ + E * K₀
  let D₀ := K₁ * (1 + V) + M * Real.exp ((B : ℝ) ^ 2 / 4) *
    (Real.sqrt 2 + ((B : ℝ) / Real.sqrt (4 * Real.pi)) * Real.sqrt δ)
  let D := D₀ + K₁ + E * K₁
  refine ⟨max C D, (show 0 ≤ C by dsimp [C, C₀]; positivity).trans (le_max_left _ _), ?_⟩
  intro s hs y hy
  have hδs : δ ≤ s := by linarith
  have hs₀ := hδ.trans_le hδs
  let d (h : ℝ) := u s - u (s - h)
  let g (h : ℝ) := dividendStefanDensity p b (s - h)
  have hdm : Measurable d := (continuous_const.sub ((continuous_normalizedGap p hb).comp
    (continuous_const.sub continuous_id))).measurable
  have hgm : Measurable g := (measurable_dividendStefanDensity p hb).comp (measurable_const.sub measurable_id)
  have hD (h : ℝ) (hh : h ∈ Ioc 0 δ) : |d h + (1 - 1) * h| ≤ (B : ℝ) * h := by
    have hnear : ε ≤ s - h := by linarith [hh.2]
    have hfar : ε ≤ s := by linarith
    simpa only [d, Real.dist_eq, sub_self, zero_mul, add_zero, sub_sub_cancel, abs_of_pos hh.1] using
      hB.dist_le_mul s hfar (s - h) hnear
  have hg (h : ℝ) (hh : h ∈ Ioc 0 δ) : |g h| ≤ M := hG _ (by linarith [hh.2])
  have hgi : IntervalIntegrable (fun h ↦ |g h|) volume δ s := by
    have hi := ((intervalIntegrable_dividendStefanDensity p hb 0 (s - δ)).abs.comp_sub_left s).symm
    simpa only [g, sub_zero, sub_sub_cancel] using hi
  have hV' : (∫ h in δ..s, |g h|) ≤ V := by
    dsimp only [g]
    rw [intervalIntegral.integral_comp_sub_left (fun r ↦ |dividendStefanDensity p b r|), sub_self]
    exact hmass _ (sub_nonneg.mpr hδs)
  have hp := stefanProfile_bounds (k := 1) (center := 0) (B := (B : ℝ)) zero_le_one hδ hδ₁ hδs
    B.2 hM hy hdm hgm hD hg hgi hV'
  let A := stefanProfile 1 s 0 d g
  let F (y : ℝ) := dividendStefanFree p b s (u s + y)
  let G := stefanGaussian 1 s
  have hFG : dividendStefanProfile p b s = fun y ↦ F y + (A y - G y) := by
    funext z
    simp only [dividendStefanProfile, stefanProfileWithFree, F, A, G, d, g, u,
      stefanProfile, zero_add, one_mul, add_sub_cancel_left]
  have hFd : HasDerivAt F (dividendStefanFreeDx p b s (u s + y)) y := by
    simpa only [F, Function.comp_def, mul_one] using
      (hasDerivAt_dividendStefanFree p b hs₀ (u s + y)).comp y ((hasDerivAt_id y).const_add (u s))
  have hGd := (hasDerivAt_stefanGaussian_space 1 s y).differentiableAt.hasDerivAt
  have hP : HasDerivAt (dividendStefanProfile p b s)
      (dividendStefanFreeDx p b s (u s + y) + (deriv A y - deriv G y)) y := by
    rw [hFG]
    exact hFd.add (hp.2.1.hasDerivAt.sub hGd)
  have hF₀ : |F y| ≤ E * K₀ := by
    dsimp only [F]
    rw [dividendStefanFree_eq_stefanGaussian p b hs₀]
    exact hExpiry _ G _ hK₀ fun z _ ↦
      (abs_of_nonneg (stefanGaussian_nonneg _ _ _)).trans_le
        (stefanGaussian_le_of_time_le _ zero_le_one hδ hδs)
  have hF₁ : |dividendStefanFreeDx p b s (u s + y)| ≤ E * K₁ := by
    rw [dividendStefanFreeDx_eq_stefanGaussian p b hs₀]
    exact hExpiry _ (deriv G) _ hK₁ fun z _ ↦ abs_deriv_stefanGaussian_le_of_time_le _ zero_le_one hδ hδs
  have hG₀ : |G y| ≤ K₀ := (abs_of_nonneg (stefanGaussian_nonneg _ _ _)).trans_le
    (stefanGaussian_le_of_time_le _ zero_le_one hδ hδs)
  have hG₁ : |deriv G y| ≤ K₁ := abs_deriv_stefanGaussian_le_of_time_le _ zero_le_one hδ hδs
  refine ⟨?_, hP.differentiableAt, ?_⟩
  · rw [hFG]
    apply le_trans (le_trans (abs_add_le _ _) (add_le_add hF₀ ((abs_sub _ _).trans (add_le_add hp.1 hG₀))))
    convert le_max_left C D using 1
    dsimp only [A, C, K₀, C₀]
    ring
  · rw [hP.deriv]
    have hA₁ : |deriv A y| ≤ D₀ := by
      convert hp.2.2 using 1
      dsimp only [D₀, K₁, C₀]
      rw [one_mul, one_mul]
    apply le_trans (le_trans (abs_add_le _ _) (add_le_add hF₁ ((abs_sub _ _).trans (add_le_add hA₁ hG₁))))
    convert le_max_right C D using 1
    dsimp only [D]
    abel

end AmericanPut.Dividends
