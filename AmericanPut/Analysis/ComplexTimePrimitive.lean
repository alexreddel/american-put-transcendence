import AmericanPut.Analysis.TailRegularity
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Complex time extensions from analytic velocities

The Stefan relation controls the boundary velocity by a derivative of a
spatial profile. Integrating a holomorphic velocity on a disk gives a
holomorphic extension of the boundary.
-/

namespace AmericanPut.Analysis

open Complex Metric Set

/-- A complex extension of the real derivative gives an extension of the
function with its value fixed at the center. -/
theorem exists_complex_extension_of_velocity {u : ℝ → ℝ} {G : ℂ → ℂ} {t r M A : ℝ}
    (hr : 0 < r) (hu : |u t| ≤ A)
    (hG : AnalyticOnNhd ℂ G (ball (t : ℂ) (2 * r)))
    (hM : ∀ z ∈ ball (t : ℂ) (2 * r), ‖G z‖ ≤ M)
    (hvel : ∀ x ∈ Ioo (t - r) (t + r),
      HasDerivAt (fun y : ℝ ↦ (u y : ℂ)) (G (x : ℂ)) x) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball (t : ℂ) (2 * r)) ∧
      (∀ z ∈ sphere (t : ℂ) r, ‖f z‖ ≤ A + M * r) ∧
      EqOn (fun x : ℝ ↦ (u x : ℂ)) (fun x ↦ f (x : ℂ)) (Ioo (t - r) (t + r)) := by
  obtain ⟨P, hP⟩ := hG.differentiableOn.isExactOn_ball
  let f : ℂ → ℂ := fun z ↦ P z - P (t : ℂ) + (u t : ℂ)
  have hf' z (hz : z ∈ ball (t : ℂ) (2 * r)) : HasDerivAt f (G z) z :=
    ((hP z hz).sub_const _).add_const _
  have hfdiff : DifferentiableOn ℂ f (ball (t : ℂ) (2 * r)) :=
    fun z hz ↦ (hf' z hz).differentiableAt.differentiableWithinAt
  have hfa := hfdiff.analyticOnNhd isOpen_ball
  have ht : (t : ℂ) ∈ ball (t : ℂ) (2 * r) := mem_ball_self (by positivity)
  refine ⟨f, hfa, ?_, ?_⟩
  · intro z hz
    have hzb : z ∈ ball (t : ℂ) (2 * r) :=
      mem_ball.mpr ((mem_sphere.mp hz).le.trans_lt (by linarith))
    have hPD : ‖P z - P (t : ℂ)‖ ≤ M * ‖z - (t : ℂ)‖ :=
      (convex_ball (t : ℂ) (2 * r)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz ↦ (hP z hz).hasDerivWithinAt) hM ht hzb
    rw [mem_sphere_iff_norm.mp hz] at hPD
    calc
      ‖f z‖ ≤ ‖P z - P (t : ℂ)‖ + ‖(u t : ℂ)‖ := norm_add_le _ _
      _ ≤ A + M * r := by rw [norm_real, Real.norm_eq_abs]; linarith
  · have hfd (x : ℝ) (hx : x ∈ Ioo (t - r) (t + r)) :
        HasDerivAt (fun y : ℝ ↦ f (y : ℂ)) (G (x : ℂ)) x := by
      apply (hf' _ ?_).comp_ofReal
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact isOpen_Ioo.eqOn_of_deriv_eq (x := t) (convex_Ioo _ _).isPreconnected
      (fun x hx ↦ (hvel x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hfd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hvel x hx).deriv.trans (hfd x hx).deriv.symm)
      ⟨by linarith, by linarith⟩ (by simp [f])

end AmericanPut.Analysis
