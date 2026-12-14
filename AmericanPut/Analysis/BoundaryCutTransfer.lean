import AmericanPut.Analysis.NormalizationTransfer
import AmericanPut.Analysis.FiniteCutIteration

/-! # Finite-cut estimates for the real rescaled boundary gap -/

namespace AmericanPut.Analysis

open Complex Filter Set
open scoped Topology

/-- Positive-time jets of the scaled extended gap coincide with the
complexified jets of the real rescaled gap. -/
theorem iteratedDeriv_scaledGap_extendedBoundaryGap (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hA : AnalyticOnNhd ℝ b (Ioi 0)) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv n (scaledGap (extendedBoundaryGap p b)) t = Complex.ofReal (iteratedDeriv n (rescaledGap p b) t) := by
  have hagree : scaledGap (extendedBoundaryGap p b) =ᶠ[𝓝 t] fun s ↦ Complex.ofReal (rescaledGap p b s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs' : 0 < s := hs
    rw [scaledGap, extendedBoundaryGap_eq hs'.le, rescaledGap, ofReal_mul, ofReal_exp]
  have hreg := analyticOnNhd_rescaledGap p b hA (fun s hs ↦ (hb.interior s hs).1)
  exact ((eventually_iteratedDeriv_eq hagree n).eq_of_nhds).trans (iteratedDeriv_ofReal_at (hreg t ht) n)

/-- A finite-cut estimate for the complex normalized gap supplies the
corresponding estimate for the original real rescaled gap. -/
theorem rescaledGap_finiteCut_of_scaledGap (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hA : AnalyticOnNhd ℝ b (Ioi 0)) {D : ℝ → ℂ}
    (hCut : ∀ L ∈ Ioo (0 : ℝ) 1, ∀ ε > 0, ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ t ≥ 2,
      ‖iteratedDeriv m (scaledGap (extendedBoundaryGap p b)) t - finiteCutIntegral D m L t‖ ≤
        C * Real.exp (-(L - ε) * t)) :
    ∀ L ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∀ m : ℕ, ∃ C : ℝ, ∀ t ≥ 2,
      ‖Complex.ofReal (iteratedDeriv m (rescaledGap p b) t) - finiteCutIntegral D m L t‖ ≤
        C * Real.exp (-δ * t) := by
  intro L hL
  have hpos : 0 < L / 2 := half_pos hL.1
  refine ⟨L / 2, hpos, fun m ↦ ?_⟩
  obtain ⟨C, _, hC⟩ := hCut L hL (L / 2) hpos m
  refine ⟨C, fun t ht ↦ ?_⟩
  have hjet := iteratedDeriv_scaledGap_extendedBoundaryGap p hb hA m (show 0 < t by linarith)
  rw [← hjet, ← show L - L / 2 = L / 2 by ring]
  exact hC t ht

end AmericanPut.Analysis
