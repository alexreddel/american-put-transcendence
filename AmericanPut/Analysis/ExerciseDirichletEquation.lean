import AmericanPut.Analysis.LogStockStefanRegularity
import AmericanPut.Analysis.LogStockDuhamel
import AmericanPut.Analysis.SectorDuhamelReal
import AmericanPut.Analysis.StefanDirichletReflection
import AmericanPut.Analysis.StefanProfileContinuity

/-!
# The Dirichlet Duhamel equation for the exercise-premium profile
-/

namespace AmericanPut

open Analysis Filter MeasureTheory Set
open scoped Interval Topology

set_option maxHeartbeats 1000000 in
/-- A continuous reflected profile of the exact velocity satisfies the
real Dirichlet mild equation at each positive base time. -/
theorem logStock_dirichlet_mild_of_profile {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (w : ℝ → DirichletProfile)
    (hw : ContinuousOn w (Ioi 0))
    (hbound : ∀ ε > 0, ∃ B ≥ 0, ∀ t ≥ ε, ‖w t‖ ≤ B)
    (hvalue : ∀ t > 0, ∀ x ≥ 0, (w t).val.1 x =
      (logStockStefanProfile p b (diffusionDiscountRate p) t x : ℂ))
    (htrace : ∀ t > 0, dirichletBoundaryDerivative (w t) =
      ((-diffusionDiscountRate p * deriv (logStockBoundary p b) t : ℝ) : ℂ))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    w (s + t) = dirichletHeat (t : ℂ) (dirichletValue (w s)) +
      sectorDuhamel dirichletHeat (dirichletNonlinearity (diffusionDiscountRate p : ℝ))
        (fun z ↦ w (s + z.re)) (t : ℂ) := by
  classical
  let k := diffusionDiscountRate p
  let a := logStockBoundary p b
  let N := dirichletNonlinearity (k : ℂ)
  let T := s + t
  let d := fun u : ℝ ↦ k - 1 + deriv a u
  let raw := logStockStefanProfile p b k
  let V := fun u x : ℝ ↦ if 0 < u then raw u x else 0
  let I := fun y : ℝ ↦ ∫ x : ℝ, heatGaussian t (y - x) * V s x
  let E := fun y : ℝ ↦ k * ∫ u in s..T, heatGaussian (T - u) y * deriv a u
  let J := fun y u : ℝ ↦ ∫ x : ℝ, heatForcingKernel k (d u) (T - u) y x * V u x
  have hT : s < T := lt_add_of_pos_right s ht
  have hTs : 0 < T := add_pos hs ht
  have hk : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos p.rate_pos (diffusionTimeScale_pos p)).ne'
  obtain ⟨hDiff, hc⟩ := logStockBoundary_regular_of_isExerciseBoundary hb
  have hV u (hu : 0 < u) x : V u x = raw u x := by simp [V, hu]
  have hVneg u (hu : 0 < u) x (hx : x < 0) : V u x = 0 := by
    rw [hV u hu]
    exact logStockStefanProfile_eq_zero_of_neg hb hDiff hu hx
  have hVzero u (hu : 0 < u) : V u 0 = 0 := by
    rw [hV u hu]
    exact (logStockStefanProfile_inward_trace_of_isExerciseBoundary hb hu).1
  have hVpos u (hu : 0 < u) x (hx : 0 ≤ x) : (w u).val.1 x = (V u x : ℂ) := by
    rw [hV u hu]
    exact hvalue u hu x hx
  have hNcont : Continuous N :=
    continuousOn_univ.mp (analyticOnNhd_dirichletNonlinearity (k : ℂ)).continuousOn
  have hN u (hu : 0 < u) : N (w u) =
      (d u : ℂ) • dirichletDerivative (w u) - (k : ℂ) • dirichletValue (w u) := by
    unfold N dirichletNonlinearity
    rw [htrace u hu]
    have he : ((-k * deriv a u : ℝ) : ℂ) / (k : ℂ) = -((deriv a u : ℝ) : ℂ) := by
      push_cast
      field_simp [hk]
    rw [he, sub_neg_eq_add]
    norm_cast
  have hRaw : ContinuousOn (Function.uncurry raw) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun z hz ↦ (continuousAt_logStockStefanProfile hb hDiff hc hz.1 z.2).continuousWithinAt
  have hVm : Measurable (Function.uncurry V) := by
    have hm := hRaw.measurable_piecewise (g := fun _ ↦ (0 : ℝ)) continuousOn_const
      (measurableSet_Ioi.prod MeasurableSet.univ)
    convert hm using 1
    funext z
    simp [V, Set.piecewise, Function.uncurry_def]
  have hsub : Icc s T ⊆ Ioi 0 := fun _ hu ↦ hs.trans_le hu.1
  have hdC : ContinuousOn d (Icc s T) := (hc.mono hsub).const_add _
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hdC
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD s ⟨le_rfl, hT.le⟩)
  obtain ⟨M, hM, hB⟩ := hbound s hs
  have hVBound u (hu : u ∈ Icc s T) x : |V u x| ≤ M := by
    by_cases hx : x < 0
    · rw [hVneg u (hs.trans_le hu.1) x hx, abs_zero]
      exact hM
    · have he := hVpos u (hs.trans_le hu.1) x (le_of_not_gt hx)
      have hh := ((w u).val.1.norm_coe_le_norm x).trans ((norm_fst_le (w u).val).trans (hB u hu.1))
      rwa [he, Complex.norm_real, Real.norm_eq_abs] at hh
  have hJI y : IntervalIntegrable (J y) volume s T :=
    intervalIntegrable_wholeLine_heatForcing (d := d) hVm
      (measurable_const.add (measurable_deriv a)) hT.le hM hD₀ hVBound
      (fun u hu ↦ by simpa only [Real.norm_eq_abs] using hD u hu) y
  have hLayer y : V T y = I y + E y + ∫ u in s..T, J y u := by
    rw [hV T hTs]
    have h := logStockStefanProfile_eq_heatDuhamel_from_time hb hDiff hc hs hT y
    dsimp only at h
    change raw T y = _ at h
    rw [h]
    unfold I E
    simp_rw [hV s hs, show T - s = t by dsimp [T]; ring]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le hT.le
    intro u hu
    have hu₀ := hs.trans hu.1
    change _ = ∫ x : ℝ, heatForcingKernel k (d u) (T - u) y x * V u x
    simp_rw [hV u hu₀]
    rfl
  refine real_dirichlet_mild_of_pointwise hw hNcont hs ht (fun x hx ↦ ?_)
  have hzero : V T (-x) = 0 := by
    rcases hx.eq_or_lt with he | he
    · simpa only [← he, neg_zero] using hVzero T hTs
    · exact hVneg T hTs (-x) (neg_neg_of_pos he)
  have hEven : E (-x) = E x := by
    simp only [E, heatGaussian_neg]
  have hpoint : V T x = I x - I (-x) + ∫ u in s..T, J x u - J (-x) u := by
    rw [intervalIntegral.integral_sub (hJI x) (hJI (-x))]
    linarith only [hLayer x, hLayer (-x), hzero, hEven]
  have hInit := dirichletHeat_real_value_of_zero_extension ht (w s) (V s)
    (hVneg s hs) (hVpos s hs) x
  rw [show (w (s + t)).val.1 x = (V T x : ℂ) from hVpos T hTs x hx, hpoint,
    Complex.ofReal_add, ← intervalIntegral.integral_ofReal]
  change (((I x - I (-x) : ℝ) : ℂ) + ∫ u in s..T, (↑(J x u - J (-x) u) : ℂ)) = _
  rw [← hInit]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hT.le
  intro u hu
  change ((J x u - J (-x) u : ℝ) : ℂ) =
    (dirichletHeat ((T - u : ℝ) : ℂ) (N (w u))).val.1 x
  rw [hN u (hs.trans hu.1)]
  exact (dirichletHeat_real_forcing_of_zero_extension (sub_pos.mpr hu.2) (w u) (V u)
    (hVneg u (hs.trans hu.1)) (hVpos u (hs.trans hu.1)) k (d u) x).symm

end AmericanPut
