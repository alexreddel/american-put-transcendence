import AmericanPut.Analysis.ContinuationBanks

/-!
# Compatibility of gap banks on overlapping continuations

Agreement in an open bank fixes its continuous real-axis trace. This
lets the finite depths define a single jump density.
-/

namespace AmericanPut

open Complex Filter Set
open scoped Topology

/-- Bank representatives agree throughout the closed bank wherever their
holomorphic slit continuations agree. -/
theorem gapBanks_eqOn_of_eqOn_continuations {F G U V : ℂ → ℂ} {H : ℝ} (upper : Bool)
    (hFG : EqOn F G (slitHalfPlane H))
    (hU : ContinuousOn U (gapBankStrip upper H))
    (hV : ContinuousOn V (gapBankStrip upper H))
    (hUF : ∀ s ∈ gapBankStrip upper H, 0 < s.im → U s = F (gapBankArgument upper s))
    (hVG : ∀ s ∈ gapBankStrip upper H, 0 < s.im → V s = G (gapBankArgument upper s)) :
    EqOn U V (gapBankStrip upper H) := by
  have hinterior (s : ℂ) (hs : s ∈ gapBankStrip upper H) (hi : 0 < s.im) : U s = V s := by
    rw [hUF s hs hi, hVG s hs hi]
    refine hFG ⟨hs.2, Or.inr ?_⟩
    cases upper
    · simpa [gapBankArgument, neg_im] using hi.ne'
    · exact hi.ne'
  intro s hs
  by_cases hpos : 0 < s.im
  · exact hinterior s hs hpos
  · have hzero : s.im = 0 := le_antisymm (le_of_not_gt hpos) hs.1
    let path (y : ℝ) : ℂ := s + y * I
    have hpath₀ : path 0 = s := by simp [path]
    have hpathc : Continuous path := by dsimp [path]; fun_prop
    have hpath_im (y : ℝ) : (path y).im = y := by simp [path, mul_im, hzero]
    have hpath_re (y : ℝ) : (gapBankArgument upper (path y)).re = (gapBankArgument upper s).re := by
      cases upper <;> simp [gapBankArgument, path, mul_re, neg_re]
    have hpathMap : MapsTo path (Ici 0) (gapBankStrip upper H) := fun y hy ↦
      ⟨by rwa [hpath_im], by rw [hpath_re]; exact hs.2⟩
    have hUlim : Tendsto (fun y ↦ U (path y)) (𝓝[>] (0 : ℝ)) (𝓝 (U s)) := by
      simpa only [Function.comp_def, hpath₀] using
        (((hU.comp hpathc.continuousOn hpathMap) 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
    have hVlim : Tendsto (fun y ↦ V (path y)) (𝓝[>] (0 : ℝ)) (𝓝 (V s)) := by
      simpa only [Function.comp_def, hpath₀] using
        (((hV.comp hpathc.continuousOn hpathMap) 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
    have heq : (fun y ↦ U (path y)) =ᶠ[𝓝[>] (0 : ℝ)] fun y ↦ V (path y) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : 0 < y := hy
      exact hinterior _ (hpathMap hy'.le) (by rwa [hpath_im])
    exact tendsto_nhds_unique (hUlim.congr' heq) hVlim

/-- The Taylor banks are independent of the local Taylor representation
when their slit continuations agree. -/
theorem continuedGapBank_eqOn_of_eqOn_continuations {p : Parameters} {u : ℝ → ℝ}
    {D E : ℝ → ℂ} {J K : ℕ} {H : ℝ} (upper : Bool)
    (hEq : EqOn (continuedGapStep p u D J) (continuedGapStep p u E K) (slitHalfPlane H))
    (hD : ContinuousOn (continuedGapBank p u D J upper) (gapBankStrip upper H))
    (hE : ContinuousOn (continuedGapBank p u E K upper) (gapBankStrip upper H)) :
    EqOn (continuedGapBank p u D J upper) (continuedGapBank p u E K upper)
      (gapBankStrip upper H) :=
  gapBanks_eqOn_of_eqOn_continuations upper hEq hD hE
    (fun _ _ hz ↦ continuedGapBank_eq J upper hz)
    (fun _ _ hz ↦ continuedGapBank_eq K upper hz)

/-- Overlapping Taylor continuations have the same normalized cut jump. -/
theorem continuedGapJump_eqOn_of_eqOn_continuations {p : Parameters} {u : ℝ → ℝ}
    {D E : ℝ → ℂ} {J K : ℕ} {H : ℝ}
    (hEq : EqOn (continuedGapStep p u D J) (continuedGapStep p u E K) (slitHalfPlane H))
    (hD : ∀ upper, ContinuousOn (continuedGapBank p u D J upper) (gapBankStrip upper H))
    (hE : ∀ upper, ContinuousOn (continuedGapBank p u E K upper) (gapBankStrip upper H)) :
    EqOn (continuedGapJump p u D J) (continuedGapJump p u E K) (Ico 0 H) := by
  intro x hx
  have hU : -(x : ℂ) ∈ gapBankStrip true H := by
    simp [gapBankStrip, gapBankArgument, hx.2]
  have hL : (x : ℂ) ∈ gapBankStrip false H := by
    simp [gapBankStrip, gapBankArgument, hx.2]
  unfold continuedGapJump
  rw [continuedGapBank_eqOn_of_eqOn_continuations true hEq (hD true) (hE true) hU,
    continuedGapBank_eqOn_of_eqOn_continuations false hEq (hD false) (hE false) hL]

end AmericanPut
