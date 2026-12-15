import AmericanPut.Analysis.StefanProfile
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Spatial tails of the Gaussian velocity profile

On a bounded maturity interval the Gaussian kernel has a uniform
inverse-square spatial bound. The source contribution inherits this
bound from the total variation of the exercise boundary.
-/

namespace AmericanPut

open Filter MeasureTheory Metric Set
open scoped Interval Topology

private theorem heatGaussian_le_inv_sq {h z : ℝ} (hh : 0 < h) (hz : z ≠ 0) :
    heatGaussian h z ≤ (4 * (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt h) / z ^ 2 := by
  let A := z ^ 2 / (4 * h)
  have hA : 0 < A := div_pos (sq_pos_of_ne_zero hz) (by positivity)
  have hb : A ≤ Real.exp A := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp A)
  have he : Real.exp (-A) ≤ A⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hA hb
  have hC : 0 < Real.sqrt (4 * Real.pi) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  have hH : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  rw [heatGaussian, show 4 * Real.pi * h = (4 * Real.pi) * h by rfl,
    Real.sqrt_mul (by positivity [Real.pi_pos] : 0 ≤ 4 * Real.pi), mul_inv, neg_div]
  calc
    _ ≤ ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt h)⁻¹) * A⁻¹ :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      dsimp [A]
      field_simp [hC.ne', hH.ne', hh.ne', hz]
      rw [Real.sq_sqrt hh.le]

theorem stefanGaussian_shift_le_inv_sq {k h T x d D : ℝ} (hk : 0 ≤ k)
    (hh : 0 < h) (hhT : h ≤ T) (hD : |d + (k - 1) * h| ≤ D)
    (hx : 0 < |x|) (hxD : 2 * D ≤ |x|) :
    stefanGaussian k h (x + d) ≤
      (16 * (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt T) / |x| ^ 2 := by
  let z := x + d + (k - 1) * h
  have htri : |x| ≤ |z| + |d + (k - 1) * h| := by
    calc
      |x| = |z + -(d + (k - 1) * h)| := by dsimp [z]; ring_nf
      _ ≤ _ := by simpa only [abs_neg] using abs_add_le z (-(d + (k - 1) * h))
  have hz : |x| / 2 ≤ |z| := by linarith only [hD, htri, hxD]
  have hz₀ : 0 < |z| := (div_pos hx two_pos).trans_le hz
  have hzne : z ≠ 0 := abs_pos.mp hz₀
  have hsq : (|x| / 2) ^ 2 ≤ z ^ 2 := by
    rw [← sq_abs z]
    exact pow_le_pow_left₀ (by positivity) hz 2
  have hnum : 0 ≤ 4 * (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt h := by positivity
  have hdiscount : Real.exp (-k * h) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hk hh.le)
  unfold stefanGaussian
  change Real.exp (-k * h) * heatGaussian h z ≤ _
  calc
    _ ≤ heatGaussian h z := mul_le_of_le_one_left (heatGaussian_nonneg _ _) hdiscount
    _ ≤ (4 * (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt h) / z ^ 2 :=
      heatGaussian_le_inv_sq hh hzne
    _ ≤ (4 * (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt h) / (|x| / 2) ^ 2 :=
      div_le_div_of_nonneg_left hnum (sq_pos_of_pos (div_pos hx two_pos)) hsq
    _ ≤ (4 * (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt T) / (|x| / 2) ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhT) (by positivity)) (sq_nonneg _)
    _ = _ := by ring

theorem abs_deriv_stefanGaussian_le_inv_cube {k h T x R : ℝ} (hk : 0 ≤ k)
    (hh : 0 < h) (hhT : h ≤ T) (hR : 0 < R) (hshift : R ≤ |x + (k - 1) * h|) :
    ‖deriv (stefanGaussian k h) x‖ ≤
      (32 * (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt T) / R ^ 3 := by
  let z := x + (k - 1) * h
  let A := z ^ 2 / (4 * h)
  have hz : 0 < |z| := hR.trans_le hshift
  have hzne := abs_pos.mp hz
  have hA : 0 < A := div_pos (sq_pos_of_ne_zero hzne) (by positivity)
  have hA₂ : 0 < A / 2 := div_pos hA two_pos
  have he₁ : Real.exp (-(A / 2)) ≤ (A / 2)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hA₂ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have he : Real.exp (-A) ≤ ((A / 2)⁻¹) ^ 2 := by
    rw [show -A = -(A / 2) + -(A / 2) by ring, Real.exp_add, pow_two]
    exact mul_le_mul he₁ he₁ (Real.exp_nonneg _) (by positivity)
  have hH : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hC : 0 < Real.sqrt (4 * Real.pi) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  have hdiscount : Real.exp (-k * h) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hk hh.le)
  rw [(hasDerivAt_stefanGaussian_space k h x).deriv,
    norm_mul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * h),
    Real.norm_of_nonneg (stefanGaussian_nonneg _ _ _), stefanGaussian]
  change (|z| / (2 * h)) * (Real.exp (-k * h) * heatGaussian h z) ≤ _
  calc
    _ ≤ (|z| / (2 * h)) * heatGaussian h z :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (heatGaussian_nonneg _ _) hdiscount) (by positivity)
    _ ≤ (|z| / (2 * h)) * ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt h)⁻¹ * ((A / 2)⁻¹) ^ 2) := by
      rw [heatGaussian, Real.sqrt_mul (by positivity [Real.pi_pos] : 0 ≤ 4 * Real.pi), mul_inv, neg_div]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ = (32 * (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt h) / |z| ^ 3 := by
      have hsq : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
      dsimp only [A]
      rw [hsq]
      field_simp [hz.ne', hH.ne', hC.ne', hh.ne']
      rw [Real.sq_sqrt hh.le]
      ring
    _ ≤ (32 * (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt T) / |z| ^ 3 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhT) (by positivity)) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hR.le hshift 3)

private theorem logStockStefanProfile_eq_source_time {p : Parameters} {b : ℝ → ℝ}
    {s : ℝ} (hs : 0 < s) (k y : ℝ) :
    logStockStefanProfile p b k s y = stefanGaussian k s (logStockBoundary p b s + y) +
      k * (∫ r in Ioo (0 : ℝ) s, stefanGaussian k (s - r)
        (y + logStockBoundary p b s - logStockBoundary p b (max r 0)) * deriv (logStockBoundary p b) r) := by
  let a := logStockBoundary p b
  let F (r : ℝ) := stefanGaussian k (s - r) (y + a s - a (max r 0)) * deriv a r
  unfold logStockStefanProfile stefanProfile
  change _ + k * (∫ h in (0 : ℝ)..s, stefanSource k (fun h ↦ a s - a (max (s - h) 0))
    (fun h ↦ deriv a (s - h)) y h) = _ + k * ∫ r in Ioo (0 : ℝ) s, F r
  congr 1
  apply congrArg (k * ·)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
  calc
    _ = ∫ h in (0 : ℝ)..s, F (s - h) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hs.le
      intro h _
      simp only [F, stefanSource, sub_sub_cancel, add_sub_assoc]
    _ = _ := by rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

set_option maxHeartbeats 800000 in
/-- Differentiating a source integral at a positive spatial distance from the wall.
The source amplitudes are independent of the velocity of the wall. -/
theorem stefanSource_spatial_integral {a g : ℝ → ℝ} (ha : Continuous a) (hgM : Measurable g)
    {k s y : ℝ} (hk : 0 ≤ k) (hs : 0 < s) (hy : 0 < y)
    (hVol : IntegrableOn (fun r ↦ |g r|) (Ioo 0 s)) :
    let D (x : ℝ) := ∫ r in Ioo (0 : ℝ) s,
      deriv (stefanGaussian k (s - r)) (x + a s - a r) * g r
    HasDerivAt (fun x ↦ ∫ r in Ioo (0 : ℝ) s,
      stefanGaussian k (s - r) (x + a s - a r) * g r) (D y) y ∧ ContinuousAt D y := by
  let w (r : ℝ) := a s - a r + (k - 1) * (s - r)
  let F (x r : ℝ) := stefanGaussian k (s - r) (x + a s - a r) * g r
  let F' (x r : ℝ) := deriv (stefanGaussian k (s - r)) (x + a s - a r) * g r
  let C₀ := (Real.sqrt (4 * Real.pi))⁻¹
  have hF (x : ℝ) : Measurable (F x) := by unfold F stefanGaussian heatGaussian; fun_prop
  have hF' (x : ℝ) : Measurable (F' x) := by
    simp_rw [F', (hasDerivAt_stefanGaussian_space _ _ _).deriv]
    unfold stefanGaussian heatGaussian
    fun_prop
  have hw : Continuous w := by unfold w; fun_prop
  have hws : w s = 0 := by simp [w]
  have hsmall : {r : ℝ | |w r| < y / 4} ∈ 𝓝 s := by
    have h := hw.abs.continuousAt (x := s) (Iio_mem_nhds (a := y / 4)
      (show |w s| < y / 4 by rw [hws, abs_zero]; positivity))
    exact h
  obtain ⟨δ, hδ, hδsmall⟩ := Metric.mem_nhds_iff.mp hsmall
  let C := ((32 * C₀ * Real.sqrt s) / (y / 2) ^ 3) + C₀ / δ
  let B := ((16 * C₀ * Real.sqrt s) / |y| ^ 2) + C₀ * (Real.sqrt δ)⁻¹
  have hC : 0 ≤ C := by dsimp [C, C₀]; positivity
  have hB : 0 ≤ B := by dsimp [B, C₀]; positivity
  have hcut (r : ℝ) (hr : r ∈ Ioo 0 s) (hrδ : s - r < δ) : |w r| < y / 4 := by
    apply hδsmall
    rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2.le), neg_sub]
    exact hrδ
  have hFBound (r : ℝ) (hr : r ∈ Ioo 0 s) : ‖F y r‖ ≤ B * |g r| := by
    have hh := sub_pos.mpr hr.2
    simp only [F, norm_mul, Real.norm_of_nonneg (stefanGaussian_nonneg _ _ _), Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    by_cases h : s - r < δ
    · have hD : |(a s - a r) + (k - 1) * (s - r)| ≤ y / 4 := (hcut r hr h).le
      rw [add_sub_assoc]
      apply (stefanGaussian_shift_le_inv_sq hk hh (sub_le_self _ hr.1.le) hD
        (abs_pos.mpr hy.ne') (by rw [abs_of_pos hy]; linarith)).trans
      exact le_add_of_nonneg_right (by dsimp [C₀]; positivity)
    · apply (stefanGaussian_le_of_time_le _ hk hδ (le_of_not_gt h)).trans
      exact le_add_of_nonneg_left (by dsimp [C₀]; positivity)
  have hF'Bound (x r : ℝ) (hx : x ∈ ball y (y / 4)) (hr : r ∈ Ioo 0 s) :
      ‖F' x r‖ ≤ C * |g r| := by
    have hh := sub_pos.mpr hr.2
    simp only [F', norm_mul, Real.norm_eq_abs (g r)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    by_cases h : s - r < δ
    · have hD := hcut r hr h
      rw [mem_ball, Real.dist_eq] at hx
      have hx' := (abs_lt.mp hx).1
      have hw' := (abs_lt.mp hD).1
      have hz : y / 2 ≤ |(x + a s - a r) + (k - 1) * (s - r)| := by
        apply le_trans _ (le_abs_self _)
        dsimp [w] at hw'
        linarith only [hx', hw']
      exact (abs_deriv_stefanGaussian_le_inv_cube hk hh (sub_le_self _ hr.1.le)
        (by positivity) hz).trans (le_add_of_nonneg_right (by dsimp [C₀]; positivity))
    · rw [Real.norm_eq_abs]
      exact (abs_deriv_stefanGaussian_le_of_time_le _ hk hδ (le_of_not_gt h)).trans
        (le_add_of_nonneg_left (by dsimp [C₀]; positivity))
  have hder (x r : ℝ) : HasDerivAt (F · r) (F' x r) x := by
    have hmap : HasDerivAt (fun x : ℝ ↦ x + a s - a r) 1 x :=
      ((hasDerivAt_id x).add_const (a s)).sub_const (a r)
    have hd := hasDerivAt_stefanGaussian_space k (s - r) (x + a s - a r)
    simpa only [F, F', Function.comp_apply, mul_one] using
      ((hd.congr_deriv hd.deriv.symm).comp x hmap).mul_const (g r)
  have hpot := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo 0 s)) (F := F) (F' := F')
    (bound := fun r ↦ C * |g r|) (ball_mem_nhds y (by positivity : 0 < y / 4))
    (Eventually.of_forall fun x ↦ (hF x).aestronglyMeasurable)
    ((hVol.const_mul B).mono' (hF y).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo hFBound)) (hF' y).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr x hx ↦ hF'Bound x r hx hr)
    (hVol.const_mul C) (Eventually.of_forall fun r x _ ↦ hder x r)).2
  have hcont : ContinuousAt (fun x ↦ ∫ r in Ioo (0 : ℝ) s, F' x r) y := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r ↦ C * |g r|) ?_ ?_
      (hVol.const_mul C) ?_
    · exact .of_forall fun x ↦ (hF' x).aestronglyMeasurable
    · filter_upwards [ball_mem_nhds y (by positivity : 0 < y / 4)] with x hx
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ hF'Bound x r hx hr
    · apply ae_restrict_of_forall_mem measurableSet_Ioo
      intro r _
      have hDc : Continuous (deriv (stefanGaussian k (s - r))) := by
        change Continuous (fun x : ℝ ↦ deriv (stefanGaussian k (s - r)) x)
        simp_rw [(hasDerivAt_stefanGaussian_space _ _ _).deriv]
        unfold stefanGaussian heatGaussian
        fun_prop
      have hc : Continuous (F' · r) := (hDc.comp (by fun_prop)).mul continuous_const
      exact hc.continuousAt.tendsto
  exact ⟨hpot, hcont⟩

set_option maxHeartbeats 800000 in
private theorem logStockStefanProfile_spatial_integral {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    {k s y : ℝ} (hk : 0 ≤ k) (hs : 0 < s) (hy : 0 < y) :
    let a := logStockBoundary p b
    let D (x : ℝ) := deriv (stefanGaussian k s) (a s + x) +
      k * (∫ r in Ioo (0 : ℝ) s, deriv (stefanGaussian k (s - r))
        (x + a s - a (max r 0)) * deriv a r)
    HasDerivAt (logStockStefanProfile p b k s) (D y) y ∧ ContinuousAt D y := by
  let a := logStockBoundary p b
  let A (r : ℝ) := a (max r 0)
  let g := deriv a
  have hA : Continuous A := (continuousOn_logStockBoundary hb).comp_continuous
    (f := fun r : ℝ ↦ max r 0) (by fun_prop) (fun _ ↦ mem_Ici.mpr (le_max_right _ _))
  have hVol : IntegrableOn (fun r ↦ |g r|) (Ioo 0 s) :=
    (intervalIntegrable_abs_deriv_logStockBoundary hb hDiff hs.le).1.1.mono_set Ioo_subset_Ioc_self
  obtain ⟨hpot, hcont⟩ := stefanSource_spatial_integral hA (measurable_deriv a) hk hs hy hVol
  rw [show A s = a s from congrArg a (max_eq_left hs.le)] at hpot hcont
  have hinitial (x : ℝ) : HasDerivAt (fun x : ℝ ↦ stefanGaussian k s (a s + x))
      (deriv (stefanGaussian k s) (a s + x)) x := by
    have h := hasDerivAt_stefanGaussian_space k s (a s + x)
    have hm : HasDerivAt (fun x : ℝ ↦ a s + x) 1 x := (hasDerivAt_id x).const_add (a s)
    change HasDerivAt (stefanGaussian k s ∘ fun x ↦ a s + x) _ x
    simpa only [mul_one] using (h.congr_deriv h.deriv.symm).comp x hm
  have hinitialC : Continuous (fun x : ℝ ↦ deriv (stefanGaussian k s) (a s + x)) := by
    simp_rw [(hasDerivAt_stefanGaussian_space _ _ _).deriv]
    unfold stefanGaussian heatGaussian
    fun_prop
  exact ⟨((hinitial y).add (hpot.const_mul k)).congr_of_eventuallyEq
    (Eventually.of_forall (logStockStefanProfile_eq_source_time hs k)),
    hinitialC.continuousAt.add (hcont.const_mul k)⟩

/-- The Gaussian profile has a spatial derivative throughout the positive
half-line, with continuity of that derivative at each interior point. -/
theorem continuousAt_deriv_logStockStefanProfile_of_pos {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    {k s y : ℝ} (hk : 0 ≤ k) (hs : 0 < s) (hy : 0 < y) :
    ContinuousAt (deriv (logStockStefanProfile p b k s)) y := by
  apply (logStockStefanProfile_spatial_integral hb hDiff hk hs hy).2.congr
  filter_upwards [Ioi_mem_nhds hy] with x hx
  exact (logStockStefanProfile_spatial_integral hb hDiff hk hs hx).1.deriv.symm

/-- The interior spatial derivative is the Gaussian layer derivative in
source time. -/
theorem deriv_logStockStefanProfile_eq_source_time_of_pos {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    {k s y : ℝ} (hk : 0 ≤ k) (hs : 0 < s) (hy : 0 < y) :
    let a := logStockBoundary p b
    deriv (logStockStefanProfile p b k s) y = deriv (stefanGaussian k s) (a s + y) +
      k * ∫ r in Ioo (0 : ℝ) s, deriv (stefanGaussian k (s - r))
        (y + a s - a (max r 0)) * deriv a r :=
  (logStockStefanProfile_spatial_integral hb hDiff hk hs hy).1.deriv

/-- The velocity profile has an inverse-square spatial bound uniformly
over positive diffusion times at most `T`. -/
theorem logStockStefanProfile_spatial_tail_bound {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    {k T : ℝ} (hk : 0 ≤ k) (hT : 0 < T) :
    ∃ R > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ s ∈ Ioc 0 T, ∀ y : ℝ, R ≤ |y| →
      ‖logStockStefanProfile p b k s y‖ ≤ C / |y| ^ 2 := by
  let a := logStockBoundary p b
  let V := -Real.log (perpetualBoundary p / p.strike)
  let D := 2 * V + |k - 1| * T
  let R := 2 * D + 1
  let E := 16 * (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt T
  have ha₀ (s : ℝ) (hs : 0 ≤ s) : a s ≤ 0 := by
    have h := antitoneOn_logStockBoundary hb (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
    rwa [logStockBoundary_zero hb] at h
  have hV : 0 ≤ V := neg_nonneg.mpr ((logStockBoundary_lower hb le_rfl).trans (ha₀ 0 le_rfl))
  have ha (s : ℝ) (hs : 0 ≤ s) : |a s| ≤ V := by
    rw [abs_of_nonpos (ha₀ s hs)]
    exact neg_le_neg (logStockBoundary_lower hb hs)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨R, hR, E * (1 + k * V), by positivity, ?_⟩
  intro s hs y hy
  have hspos : 0 < s := hs.1
  have hys : 0 < |y| := hR.trans_le hy
  have hyD : 2 * D ≤ |y| := (le_add_of_nonneg_right zero_le_one).trans hy
  have hShift {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ s) :
      |(a s - a r) + (k - 1) * (s - r)| ≤ D := by
    have hlag : 0 ≤ s - r := sub_nonneg.mpr hr'
    rcases hs with ⟨_, hsT⟩
    calc
      _ ≤ |a s - a r| + |(k - 1) * (s - r)| := abs_add_le _ _
      _ ≤ (V + V) + |k - 1| * T := by
        rw [abs_mul, abs_of_nonneg hlag]
        exact add_le_add ((abs_sub _ _).trans (add_le_add (ha s hspos.le) (ha r hr)))
          (mul_le_mul_of_nonneg_left ((sub_le_self _ hr).trans hsT) (abs_nonneg _))
      _ = D := by dsimp [D]; ring
  have hInit : ‖stefanGaussian k s (a s + y)‖ ≤ E / |y| ^ 2 := by
    rw [Real.norm_of_nonneg (stefanGaussian_nonneg _ _ _), add_comm]
    have hDim : |a s + (k - 1) * s| ≤ D := by
      simpa only [logStockBoundary_zero hb, sub_zero, a] using hShift (r := 0) le_rfl hspos.le
    exact stefanGaussian_shift_le_inv_sq hk hspos hs.2 hDim hys hyD
  let F (r : ℝ) := stefanGaussian k (s - r) (y + a s - a r) * deriv a r
  have hVary := intervalIntegrable_abs_deriv_logStockBoundary hb hDiff hspos.le
  have hInt : ‖∫ r in (0 : ℝ)..s, F r‖ ≤ (E / |y| ^ 2) * V := by
    calc
      _ ≤ ∫ r in (0 : ℝ)..s, (E / |y| ^ 2) * |deriv a r| := by
        apply intervalIntegral.norm_integral_le_of_norm_le hspos.le _ (hVary.1.const_mul _)
        filter_upwards [volume.ae_ne s] with r hr hr'
        have hlag : 0 < s - r := sub_pos.mpr (lt_of_le_of_ne hr'.2 hr)
        simp only [F, norm_mul, Real.norm_of_nonneg (stefanGaussian_nonneg _ _ _), Real.norm_eq_abs]
        have harg : y + a s - a r = y + (a s - a r) := by ring
        rw [harg]
        exact mul_le_mul_of_nonneg_right
          (stefanGaussian_shift_le_inv_sq hk hlag ((sub_le_self _ hr'.1.le).trans hs.2)
            (hShift hr'.1.le hr'.2) hys hyD) (abs_nonneg _)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, hVary.2]
        exact mul_le_mul_of_nonneg_left (neg_le_neg (logStockBoundary_lower hb hspos.le))
          (div_nonneg hE (sq_nonneg _))
  have hEq : (∫ h in (0 : ℝ)..s, stefanSource k (fun h ↦ a s - a (max (s - h) 0))
      (fun h ↦ deriv a (s - h)) y h) = ∫ r in (0 : ℝ)..s, F r := by
    calc
      _ = ∫ h in (0 : ℝ)..s, F (s - h) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hspos.le
        intro h hh
        simp only [F, stefanSource, sub_sub_cancel, max_eq_left (sub_nonneg.mpr hh.2.le)]
        have harg : y + (a s - a (s - h)) = y + a s - a (s - h) := by ring
        rw [harg]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left, sub_zero, sub_self]
  rw [logStockStefanProfile, stefanProfile, hEq]
  calc
    _ ≤ ‖stefanGaussian k s (a s + y)‖ + ‖k * ∫ r in (0 : ℝ)..s, F r‖ := norm_add_le _ _
    _ ≤ E / |y| ^ 2 + k * ((E / |y| ^ 2) * V) := by
      rw [norm_mul, Real.norm_of_nonneg hk]
      exact add_le_add hInit (mul_le_mul_of_nonneg_left hInt hk)
    _ = _ := by ring

/-- The velocity profile tends uniformly to zero in space on every
bounded positive-time window. -/
theorem logStockStefanProfile_uniform_spatial_tail {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    {k T ε : ℝ} (hk : 0 ≤ k) (hT : 0 < T) (hε : 0 < ε) :
    ∃ R > (0 : ℝ), ∀ s ∈ Ioc 0 T, ∀ y : ℝ, R ≤ |y| →
      ‖logStockStefanProfile p b k s y‖ ≤ ε := by
  obtain ⟨R₀, hR₀, C, hC, hTail⟩ := logStockStefanProfile_spatial_tail_bound hb hDiff hk hT
  let R := max R₀ (1 + C / ε)
  refine ⟨R, hR₀.trans_le (le_max_left _ _), ?_⟩
  intro s hs y hy
  have h₁ : 1 ≤ |y| := (le_add_of_nonneg_right (div_nonneg hC hε.le)).trans
    ((le_max_right R₀ (1 + C / ε)).trans hy)
  have hC' : C / ε ≤ |y| :=
    (le_add_of_nonneg_left zero_le_one).trans ((le_max_right R₀ (1 + C / ε)).trans hy)
  have hsquare : |y| ≤ |y| ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (abs_nonneg y)]
  have hD : 0 < |y| ^ 2 := zero_lt_one.trans_le (h₁.trans hsquare)
  apply (hTail s hs y ((le_max_left R₀ _).trans hy)).trans
  rw [div_le_iff₀ hD]
  exact ((div_le_iff₀ hε).mp hC').trans (by
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_right hsquare hε.le)

set_option maxHeartbeats 800000 in
/-- The spatial derivative of the Gaussian velocity has a uniform
inverse-cube tail over bounded diffusion-time windows. -/
theorem logStockStefanProfile_derivative_spatial_tail_bound {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    {k T : ℝ} (hk : 0 ≤ k) (hT : 0 < T) :
    ∃ R > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ s ∈ Ioc 0 T, ∀ y ≥ R,
      ‖deriv (logStockStefanProfile p b k s) y‖ ≤ C / y ^ 3 := by
  let a := logStockBoundary p b
  let V := -Real.log (perpetualBoundary p / p.strike)
  let D := 2 * V + |k - 1| * T
  let R := 2 * D + 1
  let E := 32 * (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt T
  have ha₀ (s : ℝ) (hs : 0 ≤ s) : a s ≤ 0 := by
    have h := antitoneOn_logStockBoundary hb (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
    rwa [logStockBoundary_zero hb] at h
  have hV : 0 ≤ V := neg_nonneg.mpr ((logStockBoundary_lower hb le_rfl).trans (ha₀ 0 le_rfl))
  have ha (s : ℝ) (hs : 0 ≤ s) : |a s| ≤ V := by
    rw [abs_of_nonpos (ha₀ s hs)]
    exact neg_le_neg (logStockBoundary_lower hb hs)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨R, hR, 8 * E * (1 + k * V), by positivity, ?_⟩
  intro s hs y hy
  have hspos : 0 < s := hs.1
  have hypos : 0 < y := hR.trans_le hy
  have hyD : D ≤ y / 2 := by dsimp [R] at hy; linarith
  have hShift {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ s) :
      |(a s - a r) + (k - 1) * (s - r)| ≤ D := by
    calc
      _ ≤ |a s - a r| + |(k - 1) * (s - r)| := abs_add_le _ _
      _ ≤ (V + V) + |k - 1| * T := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr')]
        exact add_le_add ((abs_sub _ _).trans (add_le_add (ha s hspos.le) (ha r hr)))
          (mul_le_mul_of_nonneg_left ((sub_le_self _ hr).trans hs.2) (abs_nonneg _))
      _ = D := by dsimp [D]; ring
  have hGauss {r : ℝ} (hr : 0 ≤ r) (hr' : r < s) :
      ‖deriv (stefanGaussian k (s - r)) (y + a s - a r)‖ ≤ E / (y / 2) ^ 3 := by
    apply abs_deriv_stefanGaussian_le_inv_cube hk (sub_pos.mpr hr')
      ((sub_le_self _ hr).trans hs.2) (by positivity)
    apply le_trans _ (le_abs_self _)
    have hh := (neg_abs_le ((a s - a r) + (k - 1) * (s - r))).trans' (neg_le_neg (hShift hr hr'.le))
    linarith only [hh, hyD]
  have hInit : ‖deriv (stefanGaussian k s) (a s + y)‖ ≤ E / (y / 2) ^ 3 := by
    simpa only [sub_zero, a, logStockBoundary_zero hb, add_comm y] using hGauss (r := 0) le_rfl hspos
  let F (r : ℝ) := deriv (stefanGaussian k (s - r)) (y + a s - a (max r 0)) * deriv a r
  have hVary := intervalIntegrable_abs_deriv_logStockBoundary hb hDiff hspos.le
  have hInt : ‖∫ r in Ioo (0 : ℝ) s, F r‖ ≤ (E / (y / 2) ^ 3) * V := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hspos.le]
    calc
      _ ≤ ∫ r in (0 : ℝ)..s, (E / (y / 2) ^ 3) * |deriv a r| := by
        apply intervalIntegral.norm_integral_le_of_norm_le hspos.le _ (hVary.1.const_mul _)
        filter_upwards [volume.ae_ne s] with r hr hr'
        have hrlt := lt_of_le_of_ne hr'.2 hr
        simp only [F, max_eq_left hr'.1.le, norm_mul, Real.norm_eq_abs (deriv a r)]
        exact mul_le_mul_of_nonneg_right (hGauss hr'.1.le hrlt) (abs_nonneg _)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, hVary.2]
        exact mul_le_mul_of_nonneg_left (neg_le_neg (logStockBoundary_lower hb hspos.le))
          (div_nonneg hE (by positivity))
  have he := (logStockStefanProfile_spatial_integral hb hDiff hk hspos hypos).1.deriv
  change deriv (logStockStefanProfile p b k s) y =
    deriv (stefanGaussian k s) (a s + y) + k * (∫ r in Ioo (0 : ℝ) s, F r) at he
  rw [he]
  calc
    _ ≤ ‖deriv (stefanGaussian k s) (a s + y)‖ + ‖k * ∫ r in Ioo (0 : ℝ) s, F r‖ := norm_add_le _ _
    _ ≤ E / (y / 2) ^ 3 + k * ((E / (y / 2) ^ 3) * V) := by
      rw [norm_mul, Real.norm_of_nonneg hk]
      exact add_le_add hInit (mul_le_mul_of_nonneg_left hInt hk)
    _ = _ := by ring

/-- The spatial derivative tends uniformly to zero at the far end of the
positive half-line on bounded positive-time windows. -/
theorem logStockStefanProfile_derivative_uniform_spatial_tail {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    {k T ε : ℝ} (hk : 0 ≤ k) (hT : 0 < T) (hε : 0 < ε) :
    ∃ R > (0 : ℝ), ∀ s ∈ Ioc 0 T, ∀ y ≥ R,
      ‖deriv (logStockStefanProfile p b k s) y‖ ≤ ε := by
  obtain ⟨R₀, hR₀, C, hC, hTail⟩ := logStockStefanProfile_derivative_spatial_tail_bound hb hDiff hk hT
  let R := max R₀ (1 + C / ε)
  refine ⟨R, hR₀.trans_le (le_max_left _ _), ?_⟩
  intro s hs y hy
  have h₁ : 1 ≤ y := (le_add_of_nonneg_right (div_nonneg hC hε.le)).trans
    ((le_max_right R₀ (1 + C / ε)).trans hy)
  have hC' : C / ε ≤ y :=
    (le_add_of_nonneg_left zero_le_one).trans ((le_max_right R₀ (1 + C / ε)).trans hy)
  have hy₀ : 0 < y := zero_lt_one.trans_le h₁
  have hcubic : y ≤ y ^ 3 := by
    calc
      y = y * 1 ^ 2 := by ring
      _ ≤ y * y ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h₁ 2) hy₀.le
      _ = _ := by ring
  apply (hTail s hs y ((le_max_left R₀ _).trans hy)).trans
  rw [div_le_iff₀ (pow_pos hy₀ 3)]
  exact ((div_le_iff₀ hε).mp hC').trans (by
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_right hcubic hε.le)

end AmericanPut
