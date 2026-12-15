import AmericanPut.Analysis.StefanJointTrace
import AmericanPut.Analysis.StefanProfileContinuity
import AmericanPut.Dividends.StefanVelocity

/-! # Joint regularity of the dividend velocity at the moving wall -/

namespace AmericanPut.Dividends

open Analysis Filter MeasureTheory Set
open scoped NNReal Topology

theorem continuousAt_dividendStefanFree (p : Parameters) (b : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ dividendStefanFree p b q.1 q.2) (t, x) := by
  have hCDF : Continuous normalCDF := continuous_iff_continuousAt.mpr
    fun r ↦ (hasDerivAt_normalCDF r).continuousAt
  have hD : Real.sqrt (2 * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold dividendStefanFree expirySourceEvolution heatGaussianTail heatGaussian
  fun_prop (disch := first | exact hD | positivity)

set_option maxHeartbeats 600000 in
theorem continuousAt_dividendStefanProfile (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hderiv : ContinuousOn (deriv (normalizedBoundaryGap p b)) (Ioi 0)) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ dividendStefanProfile p b q.1 q.2) (t, y) := by
  let u := normalizedBoundaryGap p b
  have hu := continuous_normalizedGap p hb
  let m (q : ℝ × ℝ) := (q.1, u q.1 + q.2)
  have hm : Continuous m := continuous_fst.prodMk ((hu.comp continuous_fst).add continuous_snd)
  have hF : ContinuousAt (fun q : ℝ × ℝ ↦ dividendStefanFree p b q.1 (u q.1 + q.2)) (t, y) := by
    change ContinuousAt ((fun q : ℝ × ℝ ↦ dividendStefanFree p b q.1 q.2) ∘ m) (t, y)
    exact (continuousAt_dividendStefanFree p b ht (u t + y)).comp_of_eq hm.continuousAt rfl
  have hPot := continuousAt_stefanGaussian_potential zero_le_one hu (measurable_dividendStefanDensity p hb)
    (continuousOn_dividendStefanDensity p hb hderiv)
    (fun s _ ↦ (intervalIntegrable_dividendStefanDensity p hb 0 s).abs) (x := y) ht
  apply (hF.add hPot).congr
  filter_upwards [] with q
  rw [dividendStefanProfile_eq_calendar]
  simp only [u, stefanGaussian, sub_self, zero_mul, add_zero, neg_one_mul, Pi.add_apply]
  rw [add_comm q.2]

set_option maxHeartbeats 600000 in
theorem tendsto_dividendStefanProfile_deriv_at_interface (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hexercise : ∀ stock > 0, ∀ t > 0, stock ≤ b t → premiumPut p b stock t = p.strike - stock)
    (hLip : ∀ ε > 0, ∃ C : ℝ≥0, LipschitzOnWith C (normalizedBoundaryGap p b) (Ici ε))
    (hderiv : ContinuousOn (deriv (normalizedBoundaryGap p b)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun q : ℝ × ℝ ↦ deriv (dividendStefanProfile p b q.1) q.2)
      (𝓝[(univ : Set ℝ) ×ˢ Ioi (0 : ℝ)] (t, 0)) (𝓝 (-dividendStefanDensity p b t)) := by
  let u := normalizedBoundaryGap p b
  let f (s y : ℝ) := dividendStefanFree p b s (u s + y)
  have hu := continuous_normalizedGap p hb
  have hd (s : ℝ) (hs : 0 < s) (y : ℝ) : HasDerivAt (f s) (dividendStefanFreeDx p b s (u s + y)) y := by
    simpa only [f, Function.comp_def, mul_one] using
      (hasDerivAt_dividendStefanFree p b hs (u s + y)).comp y ((hasDerivAt_id y).const_add (u s))
  let m (q : ℝ × ℝ) := (q.1, u q.1 + q.2)
  have hm : Continuous m := continuous_fst.prodMk ((hu.comp continuous_fst).add continuous_snd)
  have hAc : ContinuousAt (fun q : ℝ × ℝ ↦ deriv (f q.1) q.2) (t, 0) := by
    have hc : ContinuousAt ((fun q : ℝ × ℝ ↦ dividendStefanFreeDx p b q.1 q.2) ∘ m) (t, 0) :=
      (continuousAt_dividendStefanFreeDx p b ht (u t + 0)).comp_of_eq hm.continuousAt rfl
    apply hc.congr
    filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt ht] with q hq
    exact (hd q.1 hq q.2).deriv.symm
  obtain ⟨L, hL⟩ := exists_tendsto_deriv_stefanProfileWithFree_joint ht hu hLip
    (measurable_dividendStefanDensity p hb) (continuousOn_dividendStefanDensity p hb hderiv)
    (fun s _ ↦ (intervalIntegrable_dividendStefanDensity p hb 0 s).abs)
    (fun s hs y ↦ (hd s hs y).differentiableAt) hAc
  change Tendsto (fun q : ℝ × ℝ ↦ deriv (dividendStefanProfile p b q.1) q.2) _ (𝓝 L) at hL
  have hmap : Continuous (fun y : ℝ ↦ (t, y)) := continuous_const.prodMk continuous_id
  have hmap' : Tendsto (fun y : ℝ ↦ (t, y)) (𝓝[>] 0) (𝓝[(univ : Set ℝ) ×ˢ Ioi (0 : ℝ)] (t, 0)) :=
    (hmap.continuousAt.continuousWithinAt).tendsto_nhdsWithin (fun _ hy ↦ ⟨trivial, hy⟩)
  have hlim : L = -dividendStefanDensity p b t := tendsto_nhds_unique (hL.comp hmap')
    (dividendStefanProfile_inward_trace p hb hexercise hLip hderiv ht).2.1
  rwa [hlim] at hL

end AmericanPut.Dividends
