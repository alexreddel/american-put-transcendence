import AmericanPut.Analysis.SectorFixedPoint
import AmericanPut.Analysis.DirichletNonlinearity

/-! # Real-time uniqueness for the sector Duhamel equation -/

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem mapsTo_re_timeSector (δ : ℝ) : MapsTo re (timeSector δ) (Ioo (0 : ℝ) δ) :=
  fun z hz ↦ ⟨(abs_nonneg z.im).trans_lt hz.1, (re_le_norm z).trans_lt hz.2⟩

private theorem ofReal_mem_timeSector {δ t : ℝ} (ht : t ∈ Ioo (0 : ℝ) δ) : (t : ℂ) ∈ timeSector δ := by
  simp only [timeSector, mem_ofPred_eq, ofReal_im, abs_zero, ofReal_re, norm_real,
    Real.norm_of_nonneg ht.1.le]
  exact ht

/-- Evaluating the Duhamel integral at real time only uses the real-time input. -/
theorem sectorDuhamel_ofReal_restrict {S : ℂ → F →L[ℂ] E} {N : E → F} (w : ℂ → E) (t : ℝ) :
    sectorDuhamel S N (fun z ↦ w (z.re : ℂ)) (t : ℂ) = sectorDuhamel S N w (t : ℂ) := by
  unfold sectorDuhamel
  apply integral_congr_ae
  filter_upwards with q
  rw [← ofReal_mul, ofReal_re]

/-- The contraction estimate on the sector also yields uniqueness for
bounded continuous solutions on the positive real-time interval. -/
theorem eqOn_sectorDuhamel_real_of_contraction {δ C M L R : ℝ}
    {S : ℂ → F →L[ℂ] E} {N : E → F} {free : ℂ → E} {w v : ℝ → E}
    (hδ : 0 < δ) (hS : ContinuousOn S (timeSector δ)) (hN : Continuous N)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hK : ∀ z ∈ timeSector δ, ‖S z‖ * Real.sqrt ‖z‖ ≤ C)
    (hM : ∀ x : E, ‖x‖ ≤ R → ‖N x‖ ≤ M)
    (hLip : ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖N x - N y‖ ≤ L * ‖x - y‖)
    (hSmall : 2 * C * Real.sqrt δ * L < 1)
    (hw : ContinuousOn w (Ioo (0 : ℝ) δ)) (hv : ContinuousOn v (Ioo (0 : ℝ) δ))
    (hwR : ∀ t ∈ Ioo (0 : ℝ) δ, ‖w t‖ ≤ R) (hvR : ∀ t ∈ Ioo (0 : ℝ) δ, ‖v t‖ ≤ R)
    (hwEq : ∀ t ∈ Ioo (0 : ℝ) δ, w t = free t + sectorDuhamel S N (w ∘ re) (t : ℂ))
    (hvEq : ∀ t ∈ Ioo (0 : ℝ) δ, v t = free t + sectorDuhamel S N (v ∘ re) (t : ℂ)) :
    EqOn w v (Ioo (0 : ℝ) δ) := by
  let T := Ioo (0 : ℝ) δ
  let Q := (fun t : ℝ ↦ ‖w t - v t‖) '' T
  let d := sSup Q
  have hQ : Q.Nonempty := ⟨‖w (δ / 2) - v (δ / 2)‖, ⟨δ / 2, ⟨half_pos hδ, half_lt_self hδ⟩, rfl⟩⟩
  have hBdd : BddAbove Q := by
    refine ⟨R + R, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hwR t ht) (hvR t ht))
  have hd (t : ℝ) (ht : t ∈ T) : ‖w t - v t‖ ≤ d := le_csSup hBdd ⟨t, ht, rfl⟩
  have hd₀ : 0 ≤ d := (norm_nonneg _).trans (hd (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩)
  have hd' : d ≤ (2 * C * Real.sqrt δ * L) * d := by
    apply csSup_le hQ
    rintro _ ⟨t, ht, rfl⟩
    have hmap := mapsTo_re_timeSector δ
    have hNdiff (z : ℂ) (hz : z ∈ timeSector δ) :
        ‖N ((w ∘ re) z) - N ((v ∘ re) z)‖ ≤ L * d :=
      (hLip _ _ (hwR z.re (hmap hz)) (hvR z.re (hmap hz))).trans (mul_le_mul_of_nonneg_left (hd z.re (hmap hz)) hL)
    have hb := norm_sectorDuhamel_sub_le hS hN (hw.comp continuous_re.continuousOn hmap)
      (hv.comp continuous_re.continuousOn hmap) hC hK (fun z hz ↦ hM _ (hwR z.re (hmap hz)))
      (fun z hz ↦ hM _ (hvR z.re (hmap hz))) hNdiff (ofReal_mem_timeSector ht)
    change ‖w t - v t‖ ≤ _
    rw [hwEq t ht, hvEq t ht, add_sub_add_left_eq_sub]
    exact hb.trans_eq (by ring)
  have hzero : d = 0 := by
    have hc := mul_nonneg (sub_nonneg.mpr hSmall.le) hd₀
    have hp : (1 - (2 * C * Real.sqrt δ * L)) * d = 0 := by nlinarith
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hSmall.ne')
  intro t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (hzero ▸ hd t ht))

end AmericanPut.Analysis
