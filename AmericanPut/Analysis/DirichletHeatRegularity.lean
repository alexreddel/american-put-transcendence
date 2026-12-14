import AmericanPut.Analysis.DirichletHeatAnalytic
import AmericanPut.Analysis.DirichletHeatInitial
import AmericanPut.Analysis.SectorRealUniqueness
import AmericanPut.Analysis.ComplexTimePrimitive

/-!
# Analytic extensions of a real Dirichlet mild solution

Bounded real profiles with a Dirichlet Duhamel representation agree with
the complex solution on a short sector. The trace of the spatial derivative
then extends holomorphically on a disk about each point of the time tail.
-/

namespace AmericanPut.Analysis

open Complex Filter Metric Set
open scoped Topology

private theorem ofReal_mem_sector {δ t : ℝ} (ht : t ∈ Ioo (0 : ℝ) δ) :
    (t : ℂ) ∈ timeSector δ := by
  exact ⟨by simpa using ht.1, by simpa [Real.norm_eq_abs, abs_of_pos ht.1] using ht.2⟩

private theorem disk_midpoint_subset_sector {δ : ℝ} (hδ : 0 < δ) :
    ball ((δ / 2 : ℝ) : ℂ) (δ / 8) ⊆ timeSector δ := by
  intro z hz
  have hn : ‖z - ((δ / 2 : ℝ) : ℂ)‖ < δ / 8 := mem_ball_iff_norm.mp hz
  have him := (abs_im_le_norm (z - ((δ / 2 : ℝ) : ℂ))).trans_lt hn
  have hre := (abs_re_le_norm (z - ((δ / 2 : ℝ) : ℂ))).trans_lt hn
  have hnorm := norm_add_le (z - ((δ / 2 : ℝ) : ℂ)) ((δ / 2 : ℝ) : ℂ)
  rw [sub_add_cancel, norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)] at hnorm
  simp only [sub_im, ofReal_im, sub_zero] at him
  simp only [sub_re, ofReal_re] at hre
  exact ⟨by linarith [(abs_lt.mp hre).1], by linarith⟩

/-- One short-time mild trajectory is the real restriction of a
holomorphic profile. The quantitative hypotheses are exactly the
ball and contraction bounds for the Dirichlet Duhamel map. -/
theorem exists_analytic_profile_of_real_mild {δ C A M L R : ℝ} (k : ℂ)
    {w₀ : DirichletProfile} {w : ℝ → DirichletProfile}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hK : ∀ z ∈ timeSector δ, ‖dirichletHeat z‖ * Real.sqrt ‖z‖ ≤ C)
    (hA : ∀ z ∈ timeSector δ, ‖dirichletHeat z (dirichletValue w₀)‖ ≤ A)
    (hM : ∀ x : DirichletProfile, ‖x‖ ≤ R → ‖dirichletNonlinearity k x‖ ≤ M)
    (hLip : ∀ x y : DirichletProfile, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖dirichletNonlinearity k x - dirichletNonlinearity k y‖ ≤ L * ‖x - y‖)
    (hball : A + 2 * C * Real.sqrt δ * M ≤ R)
    (hsmall : 2 * C * Real.sqrt δ * L < 1)
    (hw : ContinuousOn w (Ioo (0 : ℝ) δ))
    (hwR : ∀ t ∈ Ioo (0 : ℝ) δ, ‖w t‖ ≤ R)
    (hwEq : ∀ t ∈ Ioo (0 : ℝ) δ, w t = dirichletHeat (t : ℂ) (dirichletValue w₀) +
      sectorDuhamel dirichletHeat (dirichletNonlinearity k) (w ∘ re) (t : ℂ)) :
    ∃ W : ℂ → DirichletProfile, AnalyticOnNhd ℂ W (timeSector δ) ∧
      (∀ z ∈ timeSector δ, ‖W z‖ ≤ R) ∧ EqOn (fun t : ℝ ↦ W (t : ℂ)) w (Ioo 0 δ) := by
  let free (z : ℂ) := dirichletHeat z (dirichletValue w₀)
  have hfree : AnalyticOnNhd ℂ free (timeSector δ) := by
    intro z hz
    exact ((ContinuousLinearMap.apply ℂ DirichletProfile (dirichletValue w₀)).analyticAt
      (dirichletHeat z)).comp (analyticOnNhd_dirichletHeat δ z hz)
  obtain ⟨W, hW, hWR, hWEq⟩ := exists_analytic_sectorDuhamel_solution
    (analyticOnNhd_dirichletHeat δ) (analyticOnNhd_dirichletNonlinearity k) hfree
    hC hL hR hK hA hM hLip hball hsmall
  let v (t : ℝ) := W (t : ℂ)
  have hv : ContinuousOn v (Ioo (0 : ℝ) δ) :=
    hW.continuousOn.comp continuous_ofReal.continuousOn (fun _ ht ↦ ofReal_mem_sector ht)
  have hvR t (ht : t ∈ Ioo (0 : ℝ) δ) : ‖v t‖ ≤ R := hWR t (ofReal_mem_sector ht)
  have hvEq t (ht : t ∈ Ioo (0 : ℝ) δ) : v t = free t +
      sectorDuhamel dirichletHeat (dirichletNonlinearity k) (v ∘ re) (t : ℂ) := by
    rw [show sectorDuhamel dirichletHeat (dirichletNonlinearity k) (v ∘ re) (t : ℂ) =
        sectorDuhamel dirichletHeat (dirichletNonlinearity k) W (t : ℂ) from
      sectorDuhamel_ofReal_restrict W t]
    exact hWEq (ofReal_mem_sector ht)
  exact ⟨W, hW, hWR,
    eqOn_sectorDuhamel_real_of_contraction hδ (continuousOn_dirichletHeat δ)
      (continuousOn_univ.mp (analyticOnNhd_dirichletNonlinearity k).continuousOn)
      hC hL hK hM hLip hsmall hv hw hvR hwR hvEq hwEq⟩

private theorem exists_short_sector {ε C A M L R : ℝ} (hε : 0 < ε) (hR : A < R) :
    ∃ δ ∈ Ioc 0 (min ε 1), A + 2 * C * Real.sqrt δ * M ≤ R ∧
      2 * C * Real.sqrt δ * L < 1 := by
  have h₁ : ContinuousAt (fun d : ℝ ↦ A + 2 * C * Real.sqrt d * M) 0 := by fun_prop
  have h₂ : ContinuousAt (fun d : ℝ ↦ 2 * C * Real.sqrt d * L) 0 := by fun_prop
  have hh : ∀ᶠ d : ℝ in 𝓝[>] 0, A + 2 * C * Real.sqrt d * M < R :=
    nhdsWithin_le_nhds (h₁.tendsto.eventually (Iio_mem_nhds (by simpa using hR)))
  have hh' : ∀ᶠ d : ℝ in 𝓝[>] 0, 2 * C * Real.sqrt d * L < 1 :=
    nhdsWithin_le_nhds (h₂.tendsto.eventually (Iio_mem_nhds (by simp)))
  have hδ : ∀ᶠ d : ℝ in 𝓝[>] 0, d ∈ Ioc 0 (min ε 1) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (Iic_mem_nhds (lt_min hε zero_lt_one))] with d hd hd'
    exact ⟨hd, hd'⟩
  exact ((hδ.and (hh.and hh')).mono (fun _ h ↦ ⟨h.1, h.2.1.le, h.2.2⟩)).exists

set_option maxHeartbeats 800000 in
/-- A bounded real Dirichlet mild trajectory with the boundary velocity
given by its spatial derivative trace has uniformly bounded holomorphic
extensions of the scalar boundary on every positive-time tail. -/
theorem uniform_extensions_of_dirichlet_mild (u : ℝ → ℝ) (w : ℝ → DirichletProfile)
    (k c : ℂ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hu : ∀ t > 0, |u t| ≤ A₀)
    (hw : ContinuousOn w (Ioi 0))
    (hbound : ∀ ε > 0, ∃ B ≥ 0, ∀ t ≥ ε, ‖w t‖ ≤ B)
    (hEq : ∀ s > 0, ∀ t > 0, w (s + t) = dirichletHeat (t : ℂ) (dirichletValue (w s)) +
      sectorDuhamel dirichletHeat (dirichletNonlinearity k) (fun z ↦ w (s + z.re)) (t : ℂ))
    (hvel : ∀ t > 0, HasDerivAt (fun x : ℝ ↦ (u x : ℂ))
      (c * dirichletBoundaryDerivative (w t)) t) :
    ∀ ε : ℝ, 0 < ε → ∃ r > 0, r ≤ ε / 2 ∧ ∃ M ≥ 0, ∀ t : ℝ, ε ≤ t → ∃ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f (ball (t : ℂ) (2 * r)) ∧
      (∀ z ∈ sphere (t : ℂ) r, ‖f z‖ ≤ M) ∧
      EqOn (fun x : ℝ ↦ (u x : ℂ)) (fun x ↦ f (x : ℂ)) (Ioo (t - r) (t + r)) := by
  intro ε hε
  obtain ⟨B, hB, hB'⟩ := hbound (ε / 2) (half_pos hε)
  let D := (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt (8 * Real.pi)
  let C := max (2 * D) (8 * (Real.sqrt (4 * Real.pi))⁻¹)
  let R := B + D * B + 1
  let M := (‖k - 1‖ + R / ‖k‖ + ‖k‖) * R
  let L := ‖k - 1‖ + 2 * (R / ‖k‖) + ‖k‖
  have hD : 0 ≤ D := by unfold D; positivity
  have hC : 0 ≤ C := (mul_nonneg (by norm_num) hD).trans (le_max_left _ _)
  have hBR : B ≤ R := by unfold R; nlinarith
  have hR : 0 ≤ R := hB.trans hBR
  have hL : 0 ≤ L := by unfold L; positivity
  have hDR : D * B < R := by unfold R; linarith
  obtain ⟨δ, hδ, hball, hsmall⟩ := exists_short_sector (C := C) (M := M) (L := L) hε hDR
  let r := δ / 16
  have hr : 0 < r := div_pos hδ.1 (by norm_num)
  have hrε : r ≤ ε / 2 := by
    dsimp [r]
    linarith [hδ.2.trans (min_le_left ε 1), hδ.1]
  refine ⟨r, hr, hrε, A₀ + (‖c‖ * R) * r, by positivity, ?_⟩
  intro t ht
  let s := t - δ / 2
  have hs : ε / 2 ≤ s := by dsimp [s]; linarith [hδ.2.trans (min_le_left ε 1)]
  have hs₀ : 0 < s := (half_pos hε).trans_le hs
  have hK z (hz : z ∈ timeSector δ) : ‖dirichletHeat z‖ * Real.sqrt ‖z‖ ≤ C := by
    refine (norm_dirichletHeat_mul_sqrt_le hz).trans (max_le_max ?_ le_rfl)
    have hδ₁ : Real.sqrt δ ≤ 1 := by simpa using Real.sqrt_le_sqrt (hδ.2.trans (min_le_right ε 1))
    simpa only [D, mul_assoc, mul_one] using
      mul_le_mul_of_nonneg_left hδ₁ (show 0 ≤ 2 * D by positivity)
  have hA z (hz : z ∈ timeSector δ) : ‖dirichletHeat z (dirichletValue (w s))‖ ≤ D * B :=
    (norm_dirichletHeat_initial_le hz (w s)).trans
      (mul_le_mul_of_nonneg_left (hB' s hs) hD)
  have hshift : MapsTo (fun y : ℝ ↦ s + y) (Ioo 0 δ) (Ioi 0) :=
    fun y hy ↦ show 0 < s + y from add_pos hs₀ hy.1
  have hwt y (hy : y ∈ Ioo 0 δ) : ‖w (s + y)‖ ≤ R :=
    (hB' _ (by linarith [hy.1])).trans hBR
  obtain ⟨W, hW, hWR, hMatch⟩ := exists_analytic_profile_of_real_mild k
    hδ.1 hC hL hR hK hA (fun x hx ↦ norm_dirichletNonlinearity_le k hx)
    (fun x y hx hy ↦ norm_dirichletNonlinearity_sub_le k hx hy) hball hsmall
    (hw.comp (continuous_const.add continuous_id).continuousOn hshift) hwt
    (fun y hy ↦ hEq s hs₀ y hy.1)
  let G (z : ℂ) := c * dirichletBoundaryDerivative (W (z - (s : ℂ)))
  have hmaps : MapsTo (fun z : ℂ ↦ z - (s : ℂ))
      (ball (t : ℂ) (2 * r)) (timeSector δ) := by
    intro z hz
    apply disk_midpoint_subset_sector hδ.1
    rw [mem_ball_iff_norm, sub_sub, ← ofReal_add, show s + δ / 2 = t by dsimp [s]; ring]
    exact (mem_ball_iff_norm.mp hz).trans_le (by dsimp [r]; linarith)
  have hG : AnalyticOnNhd ℂ G (ball (t : ℂ) (2 * r)) := by
    intro z hz
    have hc : AnalyticAt ℂ (fun z : ℂ ↦ z - (s : ℂ)) z :=
      analyticAt_id.sub analyticAt_const
    have hWz : AnalyticAt ℂ W (z - (s : ℂ)) := hW _ (hmaps hz)
    have hComp : AnalyticAt ℂ (fun y ↦ W (y - (s : ℂ))) z :=
      AnalyticAt.comp (f := fun y : ℂ ↦ y - (s : ℂ)) (x := z) hWz hc
    exact (analyticAt_const (v := c)).mul ((dirichletBoundaryDerivative.analyticAt _).comp hComp)
  have hGbound z (hz : z ∈ ball (t : ℂ) (2 * r)) : ‖G z‖ ≤ ‖c‖ * R := by
    rw [show G z = c * dirichletBoundaryDerivative (W (z - (s : ℂ))) from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_dirichletBoundaryDerivative_le _).trans
      (hWR _ (hmaps hz))) (norm_nonneg _)
  refine exists_complex_extension_of_velocity hr (hu t (hε.trans_le ht)) hG hGbound ?_
  intro x hx
  have hreal : x - s ∈ Ioo 0 δ := by
    have hx₁ : t - δ / 16 < x := hx.1
    have hx₂ : x < t + δ / 16 := hx.2
    change 0 < x - (t - δ / 2) ∧ x - (t - δ / 2) < δ
    exact ⟨by linarith [hδ.1], by linarith [hδ.1]⟩
  have hxpos : 0 < x := by linarith [hreal.1]
  have heq : G (x : ℂ) = c * dirichletBoundaryDerivative (w x) := by
    change c * dirichletBoundaryDerivative (W ((x : ℂ) - (s : ℂ))) = _
    rw [← ofReal_sub]
    have he : W ((x - s : ℝ) : ℂ) = w (s + (x - s)) := hMatch hreal
    rw [he, show s + (x - s) = x by ring]
  rw [heq]
  exact hvel x hxpos

end AmericanPut.Analysis
