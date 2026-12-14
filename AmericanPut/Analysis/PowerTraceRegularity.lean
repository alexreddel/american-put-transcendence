import AmericanPut.Analysis.PowerContinuation
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Hölder regularity of continued power traces

The shifted principal-value trace loses half the density's Hölder exponent.
The analytic Laplace error restricts to a Lipschitz function on a compact
subinterval of the continuation depth.
-/

namespace AmericanPut

open Complex MeasureTheory Set

theorem exists_lipschitzOnWith_analyticOnNhd_comp_interval {F : ℂ → ℂ} {g : ℝ → ℂ} {U : Set ℂ}
    {a b : ℝ} (hF : AnalyticOnNhd ℂ F U) (hg : ∀ x ∈ Icc a b, AnalyticAt ℝ g x)
    (hmap : MapsTo g (Icc a b) U) : ∃ C, LipschitzOnWith C (F ∘ g) (Icc a b) := by
  have hd : ContDiffOn ℝ 1 (F ∘ g) (Icc a b) := by
    intro x hx
    have ha : AnalyticAt ℝ F (g x) := (hF _ (hmap hx)).restrictScalars
    exact (ha.comp (hg x hx)).contDiffAt.contDiffWithinAt
  exact hd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc

private theorem continuedPowerRealBanks_eq {f D : ℝ → ℂ} (k : ℕ) (lower : Bool) (x : ℝ) :
    (if lower then continuedPowerReflectedLowerBank f D k (x : ℂ)
      else continuedPowerUpperBank f D k (-(x : ℂ))) =
      cauchyPrincipalTrace (rayConvolutionPower D k) (x - k) +
        rayConvolutionPower D k (x - k) * ((if lower then (Real.pi : ℂ) else -Real.pi) * I) +
        laplacePowerError f D k (-(x : ℂ) + (k : ℂ)) := by
  have he1 : (x : ℂ) - (k : ℂ) = ((x - (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have he2 : -(x : ℂ) + (k : ℂ) = ((-(x - (k : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  cases lower
  · rw [ite_eq_right (by decide : false ≠ true), continuedPowerUpperBank, he2,
      cauchyUpperBank_ofReal, neg_neg]
    rfl
  · rw [ite_eq_left rfl, continuedPowerReflectedLowerBank, he1, cauchyReflectedLowerBank_ofReal]
    rfl

/-- Each power has a Hölder trace on a bounded part of either bank. -/
theorem continuedPowerRealBanks_holder {f D : ℝ → ℂ}
    (hD : Continuous D) (hDi : Integrable D) (hD0 : ∀ x ≤ 0, D x = 0)
    {L l α B M A : ℝ} (_hL : 0 ≤ L) (hDL : ∀ x ≥ L, D x = 0)
    (hα : 0 < α) (hα1 : α ≤ 1) (hB : 0 ≤ B) (hM : ∀ x, ‖D x‖ ≤ M)
    (hHolder : ∀ x y, ‖D x - D y‖ ≤ B * |x - y| ^ α) (k : ℕ) (hA : A < l + k)
    (hErr : AnalyticOnNhd ℂ (laplacePowerError f D k) {s | -l < s.re}) (lower : Bool) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) A, ∀ y ∈ Icc (0 : ℝ) A, |x - y| ≤ 1 →
      ‖(if lower then continuedPowerReflectedLowerBank f D k (x : ℂ)
          else continuedPowerUpperBank f D k (-(x : ℂ))) -
        (if lower then continuedPowerReflectedLowerBank f D k (y : ℂ)
          else continuedPowerUpperBank f D k (-(y : ℂ)))‖ ≤ C * |x - y| ^ (α / 2) := by
  let Lk := ((k + 1 : ℕ) : ℝ) * L
  let S := A + (k : ℝ)
  let c : ℂ := (if lower then (Real.pi : ℂ) else -Real.pi) * I
  have hK (x : ℝ) (hx : Lk < |x|) : rayConvolutionPower D k x = 0 := by
    by_cases h0 : x ≤ 0
    · exact rayConvolutionPower_eq_zero_of_nonpos hD0 _ h0
    · rw [abs_of_pos (lt_of_not_ge h0)] at hx
      exact rayConvolutionPower_eq_zero_of_ge hDL k hx.le
  obtain ⟨hKi, _, hKB⟩ := rayConvolutionPower_holder_growth hD hDi hD0 hM hHolder k
  have hKB₀ : 0 ≤ (∫ x : ℝ, ‖D x‖) ^ k * B := by
    have hI : 0 ≤ ∫ x : ℝ, ‖D x‖ := integral_nonneg (fun _ ↦ norm_nonneg _)
    positivity
  obtain ⟨C, hC, hCbound⟩ := cauchyBankValue_holder (S := S) hKi hα hKB₀ hK hKB c
  let g (x : ℝ) : ℂ := -(x : ℂ) + (k : ℂ)
  have hg (x : ℝ) : AnalyticAt ℝ g x := by
    have hreal : AnalyticAt ℝ (ofReal : ℝ → ℂ) x := ofRealCLM.analyticAt x
    exact hreal.neg.add analyticAt_const
  have hmap : MapsTo g (Icc (0 : ℝ) A) {s : ℂ | -l < s.re} := by
    intro x hx
    change -l < (-(x : ℂ) + (k : ℂ)).re
    rw [add_re, neg_re, ofReal_re, natCast_re]
    linarith [hx.2]
  obtain ⟨K, hLip⟩ := exists_lipschitzOnWith_analyticOnNhd_comp_interval hErr (fun x _ ↦ hg x) hmap
  refine ⟨C + (K : ℝ), by positivity, fun x hx y hy hxy ↦ ?_⟩
  have hS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) A) : |t - (k : ℝ)| ≤ S := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    dsimp [S]
    exact abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
  have hd : x - (k : ℝ) - (y - (k : ℝ)) = x - y := by ring
  have htrace := hCbound (x - k) (y - k) (hS x hx) (hS y hy) (by rwa [hd])
  rw [hd] at htrace
  have he := hLip.dist_le_mul x hx y hy
  rw [dist_eq_norm, Real.dist_eq] at he
  have hpow : |x - y| ≤ |x - y| ^ (α / 2) := by
    by_cases hxy' : x = y
    · subst y
      simpa only [sub_self, abs_zero] using Real.rpow_nonneg (show (0 : ℝ) ≤ 0 by rfl) (α / 2)
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (abs_pos.mpr (sub_ne_zero.mpr hxy')) hxy (show α / 2 ≤ (1 : ℝ) by linarith)
  simp only [continuedPowerRealBanks_eq]
  let H (x : ℝ) := cauchyPrincipalTrace (rayConvolutionPower D k) (x - k) +
    rayConvolutionPower D k (x - k) * c
  let E := laplacePowerError f D k ∘ g
  change ‖H x + E x - (H y + E y)‖ ≤ _
  rw [show H x + E x - (H y + E y) = (H x - H y) + (E x - E y) by ring]
  calc
    _ ≤ ‖H x - H y‖ + ‖E x - E y‖ := norm_add_le _ _
    _ ≤ C * |x - y| ^ (α / 2) + (K : ℝ) * |x - y| ^ (α / 2) :=
      add_le_add htrace (he.trans (mul_le_mul_of_nonneg_left hpow K.coe_nonneg))
    _ = _ := by ring

end AmericanPut
