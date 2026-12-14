import AmericanPut.Analysis.SameBankContinuation
import AmericanPut.Analysis.QuadrantContinuation
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Gluing the same-bank quadrant continuations

Local Taylor formulas with the same germ agree on overlapping quadrants,
including their continuous edges.
-/

namespace AmericanPut

open Complex Filter Set
open scoped Topology ComplexConjugate

private theorem sameBankQuadrant_mono (upper : Bool) {H K : ℝ} (h : H ≤ K) :
    sameBankQuadrant upper H ⊆ sameBankQuadrant upper K :=
  fun _ hz ↦ ⟨hz.1, hz.2.1.trans_le h, hz.2.2⟩

private theorem sameBankQuadrantWithTrace_mono (upper : Bool) {H K : ℝ} (h : H ≤ K) :
    sameBankQuadrantWithTrace upper H ⊆ sameBankQuadrantWithTrace upper K :=
  fun _ hz ↦ ⟨hz.1, hz.2.1.trans_le h, hz.2.2⟩

set_option maxHeartbeats 750000 in
/-- Local same-bank formulas with a common initial germ give a whole-quadrant
continuation of their real trace. Conjugation carries the lower trace to
the upper-right quadrant. -/
theorem hasQuadrantContinuation_of_local_sameBank (upper : Bool) (Y : ℝ → ℂ) (G : ℂ → ℂ)
    (hlocal : ∀ H > 0, ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (sameBankQuadrant upper H) ∧
      ContinuousOn F (sameBankQuadrantWithTrace upper H) ∧
      EqOn F G (sameBankQuadrant upper 1) ∧
      ∀ x ∈ Ico (0 : ℝ) H, F (gapBankArgument upper (x : ℂ)) = Y x) :
    HasQuadrantContinuation (if upper then Y else fun x ↦ conj (Y x)) := by
  classical
  choose F hF hFc hFg hFY using hlocal
  let H (s : ℂ) := max 1 ((gapBankArgument upper s).re + 1)
  have hH (s : ℂ) : 0 < H s := zero_lt_one.trans_le (le_max_left _ _)
  have hWidth (s : ℂ) : (gapBankArgument upper s).re < H s := by
    exact (by linarith : (gapBankArgument upper s).re < (gapBankArgument upper s).re + 1).trans_le
      (le_max_right _ _)
  let U (s : ℂ) := F (H s) (hH s) s
  have hmatch (A : ℝ) (hA : 0 < A) : EqOn U (F A hA) (sameBankQuadrantWithTrace upper A) := by
    intro s hs
    let W := min A (H s)
    have hW : 0 < W := lt_min hA (hH s)
    have hWA : W ≤ A := min_le_left ..
    have hWH : W ≤ H s := min_le_right ..
    have hEq := sameBank_eqOn_of_common_germ upper hW zero_lt_one
      ((hF (H s) (hH s)).mono (sameBankQuadrant_mono upper hWH))
      ((hF A hA).mono (sameBankQuadrant_mono upper hWA))
      ((hFc (H s) (hH s)).mono (sameBankQuadrantWithTrace_mono upper hWH))
      ((hFc A hA).mono (sameBankQuadrantWithTrace_mono upper hWA))
      (hFg (H s) (hH s)) (hFg A hA)
    exact hEq ⟨hs.1, lt_min hs.2.1 (hWidth s), hs.2.2⟩
  let Q : Set ℂ := {s | 0 < (gapBankArgument upper s).re ∧ 0 < s.im}
  let S : Set ℂ := {s | 0 ≤ (gapBankArgument upper s).re ∧ 0 ≤ s.im}
  have hUa : AnalyticOnNhd ℂ U Q := by
    intro s hs
    have hs' : s ∈ sameBankQuadrant upper (H s) := ⟨hs.1, hWidth s, hs.2⟩
    apply (hF _ (hH s) s hs').congr
    filter_upwards [(isOpen_sameBankQuadrant upper (H s)).mem_nhds hs'] with z hz
    exact (hmatch _ (hH s) ⟨hz.1.le, hz.2.1, hz.2.2.le⟩).symm
  have hUc : ContinuousOn U S := by
    intro s hs
    have hs' : s ∈ sameBankQuadrantWithTrace upper (H s) := ⟨hs.1, hWidth s, hs.2⟩
    have hOpen : IsOpen {z : ℂ | (gapBankArgument upper z).re < H s} :=
      isOpen_lt (continuous_re.comp (continuous_gapBankArgument upper)) continuous_const
    have hnear : ∀ᶠ z in 𝓝[S] s, z ∈ sameBankQuadrantWithTrace upper (H s) := by
      filter_upwards [self_mem_nhdsWithin (s := S) (a := s),
        mem_nhdsWithin_of_mem_nhds (hOpen.mem_nhds
          (show s ∈ {z : ℂ | (gapBankArgument upper z).re < H s} from hWidth s))] with z hz hz'
      exact ⟨hz.1, hz', hz.2⟩
    have hle : 𝓝[S] s ≤ 𝓝[sameBankQuadrantWithTrace upper (H s)] s :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hnear)
    have heq : F (H s) (hH s) =ᶠ[𝓝[S] s] U := hnear.mono (fun _ hz ↦ (hmatch _ (hH s) hz).symm)
    exact ((hFc _ (hH s) s hs').tendsto.mono_left hle).congr' heq
  have hUY (x : ℝ) (hx : 0 ≤ x) : U (gapBankArgument upper (x : ℂ)) = Y x := by
    have hRe : (gapBankArgument upper (gapBankArgument upper (x : ℂ))).re = x := by
      cases upper <;> simp [gapBankArgument]
    exact hFY _ (hH _) x ⟨hx, by simpa only [hRe] using hWidth (gapBankArgument upper (x : ℂ))⟩
  cases upper
  · let V (z : ℂ) := conj (U (-conj z))
    refine ⟨V, ?_, ?_, fun x hx ↦ ?_⟩
    · have hV : DifferentiableOn ℂ V upperRightQuadrant := by
        intro z hz
        have hz' : -conj z ∈ Q := by
          simpa [Q, gapBankArgument, upperRightQuadrant] using hz
        have hU' : DifferentiableAt ℂ (fun w ↦ U (-w)) (conj z) :=
          (hUa _ hz').differentiableAt.comp _ differentiableAt_id.neg
        have hV' := differentiableAt_conj_conj_iff.mpr hU'
        exact hV'.differentiableWithinAt
      exact hV.analyticOnNhd isOpen_upperRightQuadrant
    · have hmap : MapsTo (fun z : ℂ ↦ -conj z) closedUpperRightQuadrant S := by
        intro z hz
        simpa [S, gapBankArgument, closedUpperRightQuadrant] using hz
      exact continuous_conj.comp_continuousOn (hUc.comp continuous_conj.neg.continuousOn hmap)
    · simpa [V, gapBankArgument] using congrArg (starRingEnd ℂ) (hUY x hx)
  · exact ⟨U, hUa, hUc, hUY⟩

end AmericanPut
