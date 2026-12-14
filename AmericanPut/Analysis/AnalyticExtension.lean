import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic

/-!
# Local holomorphic extension of a real analytic function
-/

namespace AmericanPut.Analysis

open Filter
open scoped Topology

/-- A real analytic function about a real point is the restriction of a holomorphic
function about the same point. -/
theorem holomorphic_extension_of_real_analytic {f : ℝ → ℝ} {x : ℝ}
    (hf : AnalyticAt ℝ f x) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧
      (fun t : ℝ ↦ F (t : ℂ)) =ᶠ[𝓝 x] fun t ↦ (f t : ℂ) := by
  obtain ⟨p, r, hp⟩ := hf
  let c (n : ℕ) := (p n) (fun _ ↦ (1 : ℝ))
  let q : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (c n : ℂ))
  have hnorm (n : ℕ) : ‖q n‖ ≤ ‖p n‖ := by
    simp only [q, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, c]
    simpa only [norm_one, Finset.prod_const_one, mul_one] using
      (p n).le_opNorm (fun _ ↦ (1 : ℝ))
  have hrad : p.radius ≤ q.radius := FormalMultilinearSeries.radius_le_of_le hnorm
  let F (w : ℂ) := q.sum (w - (x : ℂ))
  have hqpos : 0 < q.radius := hp.r_pos.trans_le (hp.r_le.trans hrad)
  have hqa : AnalyticAt ℂ q.sum 0 := (q.hasFPowerSeriesOnBall hqpos).analyticAt
  have hshift : AnalyticAt ℂ (fun w : ℂ ↦ w - (x : ℂ)) (x : ℂ) :=
    analyticAt_id.fun_sub analyticAt_const
  refine ⟨F, hqa.comp_of_eq hshift (sub_self _), ?_⟩
  filter_upwards [Metric.eball_mem_nhds x hp.r_pos] with t ht
  have htr : t - x ∈ Metric.eball (0 : ℝ) r := by
    rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero]
    rw [Metric.mem_eball, eDist_eq_eNorm_sub] at ht
    exact ht
  have hsum := hp.hasSum htr
  rw [add_comm x, sub_add_cancel] at hsum
  change q.sum ((t : ℂ) - (x : ℂ)) = (f t : ℂ)
  rw [FormalMultilinearSeries.sum, ← hsum.tsum_eq, Complex.ofReal_tsum]
  refine tsum_congr (fun n ↦ ?_)
  rw [← Complex.ofReal_sub]
  simp only [q, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_inj]
  have hs : (p n) (fun _ ↦ t - x) = (t - x) ^ n * c n := by
    simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, c] using
      (p n).map_smul_univ (fun _ ↦ t - x) (fun _ ↦ (1 : ℝ))
  rw [hs, mul_comm]

end AmericanPut.Analysis
