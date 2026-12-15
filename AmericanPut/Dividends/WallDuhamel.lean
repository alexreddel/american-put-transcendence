import AmericanPut.Analysis.SectorDuhamelReal
import AmericanPut.Analysis.StefanDirichletReflection
import AmericanPut.Analysis.StefanLayerDuhamel

/-!
# Reflection of the full-line equation at the flattened exercise wall
-/

namespace AmericanPut.Dividends

open Analysis MeasureTheory Set
open scoped Interval

/-- Forcing in the wall frame, with time-dependent transport and constant killing. -/
noncomputable def flattenedWallForcing (k d : ℝ) (w : DirichletProfile) : HalfLineForcing :=
  (d : ℂ) • dirichletDerivative w - (k : ℂ) • dirichletValue w

set_option maxHeartbeats 1400000 in
/-- If the real whole-line velocity equation vanishes to the left of the wall,
then odd reflection cancels the even wall source. The resulting mild equation
is the Dirichlet evolution from any positive base time. -/
theorem flattenedWall_dirichlet_mild_of_wholeLine
    {V : ℝ → ℝ → ℝ} {w : ℝ → DirichletProfile} {d : ℝ → ℝ} {k : ℝ}
    (hVm : Measurable (Function.uncurry V)) (hdm : Measurable d)
    (hd : ContinuousOn d (Ioi 0)) (hw : ContinuousOn w (Ioi 0))
    (hneg : ∀ u > 0, ∀ x < 0, V u x = 0)
    (hvalue : ∀ u > 0, ∀ x ≥ 0, (w u).val.1 x = (V u x : ℂ))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {E : ℝ → ℝ}
    (hEven : ∀ x, E (-x) = E x)
    (hLayer : ∀ y, V (s + t) y =
      (∫ x : ℝ, heatGaussian t (y - x) * V s x) + E y +
        ∫ u in s..s + t, ∫ x : ℝ, heatForcingKernel k (d u) (s + t - u) y x * V u x) :
    w (s + t) = dirichletHeat (t : ℂ) (dirichletValue (w s)) +
      sectorDuhamel dirichletHeat id
        (fun z ↦ flattenedWallForcing k (d (s + z.re)) (w (s + z.re))) (t : ℂ) := by
  let T := s + t
  let I := fun y : ℝ ↦ ∫ x : ℝ, heatGaussian t (y - x) * V s x
  let J := fun y u : ℝ ↦ ∫ x : ℝ, heatForcingKernel k (d u) (T - u) y x * V u x
  have hT : s < T := lt_add_of_pos_right s ht
  have hTs : 0 < T := add_pos hs ht
  have hsub : Icc s T ⊆ Ioi 0 := fun _ hu ↦ hs.trans_le hu.1
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd.mono hsub)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw.mono hsub)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD s ⟨le_rfl, hT.le⟩)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM s ⟨le_rfl, hT.le⟩)
  have hVBound u (hu : u ∈ Icc s T) x : |V u x| ≤ M := by
    by_cases hx : x < 0
    · rw [hneg u (hs.trans_le hu.1) x hx, abs_zero]
      exact hM₀
    · have he := hvalue u (hs.trans_le hu.1) x (le_of_not_gt hx)
      have hh := ((w u).val.1.norm_coe_le_norm x).trans ((norm_fst_le (w u).val).trans (hM u hu))
      rwa [he, Complex.norm_real, Real.norm_eq_abs] at hh
  have hJI y : IntervalIntegrable (J y) volume s T :=
    intervalIntegrable_wholeLine_heatForcing (d := d) hVm hdm hT.le hM₀ hD₀ hVBound
      (fun u hu ↦ by simpa only [Real.norm_eq_abs] using hD u hu) y
  have hf : ContinuousOn (fun u ↦ flattenedWallForcing k (d u) (w u)) (Ioi 0) := by
    unfold flattenedWallForcing
    have hDerivative : ContinuousOn (fun u ↦ dirichletDerivative (w u)) (Ioi 0) :=
      dirichletDerivative.continuous.comp_continuousOn hw
    have hValue : ContinuousOn (fun u ↦ dirichletValue (w u)) (Ioi 0) :=
      dirichletValue.continuous.comp_continuousOn hw
    exact ((Complex.continuous_ofReal.comp_continuousOn hd).smul hDerivative).sub
      (continuousOn_const (c := (k : ℂ)) |>.smul hValue)
  refine real_dirichlet_mild_of_pointwise_of_forcing hf hs ht fun x hx ↦ ?_
  have hzero : V T (-x) = 0 := by
    rcases hx.eq_or_lt with he | he
    · have hodd := (w T).property.1 0
      rw [neg_zero] at hodd
      rw [hvalue T hTs 0 le_rfl, ← Complex.ofReal_neg] at hodd
      have hreal := Complex.ofReal_inj.mp hodd
      have hz : V T 0 = 0 := by linarith only [hreal]
      simpa only [← he, neg_zero] using hz
    · exact hneg T hTs (-x) (neg_neg_of_pos he)
  have hpoint : V T x = I x - I (-x) + ∫ u in s..T, J x u - J (-x) u := by
    rw [intervalIntegral.integral_sub (hJI x) (hJI (-x))]
    have h₁ : V T x = I x + E x + ∫ u in s..T, J x u := hLayer x
    have h₂ : V T (-x) = I (-x) + E (-x) + ∫ u in s..T, J (-x) u := hLayer (-x)
    linarith only [h₁, h₂, hzero, hEven x]
  have hInit := dirichletHeat_real_value_of_zero_extension ht (w s) (V s)
    (hneg s hs) (hvalue s hs) x
  rw [hvalue T hTs x hx, hpoint, Complex.ofReal_add, ← intervalIntegral.integral_ofReal]
  change (((I x - I (-x) : ℝ) : ℂ) + ∫ u in s..T, (↑(J x u - J (-x) u) : ℂ)) = _
  rw [← hInit]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hT.le
  intro u hu
  exact (dirichletHeat_real_forcing_of_zero_extension (sub_pos.mpr hu.2) (w u) (V u)
    (hneg u (hs.trans hu.1)) (hvalue u (hs.trans hu.1)) k (d u) x).symm

end AmericanPut.Dividends
