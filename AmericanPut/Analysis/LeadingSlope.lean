import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Strict positivity from the odd part of the first transform

The odd difference has a lower bound linear in its argument. This avoids
differentiating the improper tail to prove that the leading slope is nonzero.
-/

namespace AmericanPut

open Filter MeasureTheory Real Set
open scoped Topology

/-- The elementary mass in the transformed boundary equation. -/
noncomputable def gapMass (ρ b : ℝ) : ℝ := ∫ v in (0 : ℝ)..b, exp (-ρ * v)

/-- The odd part of that mass for opposite real arguments. -/
noncomputable def gapSinhMass (ρ z b : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..b, exp (-ρ * v) * sinh (z * v)

private theorem sinh_sub_sinh_ge {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    x - y ≤ sinh x - sinh y := by
  have hd : 0 ≤ x - y := sub_nonneg.mpr hyx
  have h₁ := mul_le_mul_of_nonneg_left (one_le_cosh (x - y)) (sinh_nonneg_iff.mpr hy)
  have h₂ := mul_le_mul (one_le_cosh y) (self_le_sinh_iff.mpr hd) hd (cosh_pos _).le
  rw [show x = y + (x - y) by ring, sinh_add]
  linarith

private theorem gapSinhMass_le {ρ z b μ : ℝ} (hz : 0 ≤ z) (hb : 0 ≤ b) (hbμ : b ≤ μ) :
    gapSinhMass ρ z b ≤ sinh (z * μ) * gapMass ρ b := by
  rw [gapSinhMass, gapMass, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hb
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro v hv
  rw [mul_comm (sinh _)]
  exact mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr
    (mul_le_mul_of_nonneg_left (hv.2.trans hbμ) hz)) (exp_nonneg _)

private theorem gapSinhMass_nonneg {ρ z b : ℝ} (hz : 0 ≤ z) (hb : 0 ≤ b) :
    0 ≤ gapSinhMass ρ z b := by
  apply intervalIntegral.integral_nonneg hb
  intro v hv
  exact mul_nonneg (exp_nonneg _) (sinh_nonneg_iff.mpr (mul_nonneg hz hv.1))

private noncomputable def slopeConstant (ρ μ : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..μ, (μ - v) * exp (-ρ * v)

private theorem slopeConstant_pos (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    0 < slopeConstant ρ μ := by
  apply intervalIntegral.integral_pos hμ (by fun_prop)
  · intro v hv
    exact mul_nonneg (sub_nonneg.mpr hv.2) (exp_nonneg _)
  · exact ⟨0, ⟨le_rfl, hμ.le⟩, by simpa using hμ⟩

private theorem slopeConstant_le_sinhLoss {ρ z μ : ℝ} (hz : 0 ≤ z) (hμ : 0 ≤ μ) :
    z * slopeConstant ρ μ ≤ sinh (z * μ) * gapMass ρ μ - gapSinhMass ρ z μ := by
  rw [slopeConstant, gapMass, gapSinhMass, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply intervalIntegral.integral_mono_on hμ
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro v hv
  have h := sinh_sub_sinh_ge (mul_nonneg hz hv.1) (mul_le_mul_of_nonneg_left hv.2 hz)
  have hv' := mul_le_mul_of_nonneg_right h (exp_nonneg (-ρ * v))
  linarith only [hv']

private theorem gapSinhMass_continuous (ρ z : ℝ) : Continuous (gapSinhMass ρ z) :=
  intervalIntegral.continuous_primitive (fun _ _ ↦ (by fun_prop : Continuous
    (fun v : ℝ ↦ exp (-ρ * v) * sinh (z * v))).intervalIntegrable _ _) 0

/-- Strict positivity of the leading jump from the exact odd-part and mass
identities. The tail is compared before taking the derivative at zero. -/
theorem neg_deriv_pos_of_odd_mass {G u : ℝ → ℝ} {ρ μ d r : ℝ}
    (hμ : 0 < μ) (hr : 0 < r) (hr₁ : r ≤ 1) (hu : Measurable u) (hub : ∀ t > 0, u t ∈ Icc 0 μ)
    (hg : HasDerivAt G d 0)
    (hmass : IntegrableOn (fun t ↦ exp t * gapMass ρ (u t)) (Ioi (0 : ℝ)))
    (hodd : ∀ z ∈ Ioo (0 : ℝ) r,
      (1 - z ^ 2) * (G (-z) - G z) / 2 =
        sinh (z * μ) * (gapMass ρ μ + ∫ t in Ioi (0 : ℝ), exp t * gapMass ρ (u t)) -
          gapSinhMass ρ z μ -
          (1 - z ^ 2) * (∫ t in Ioi (0 : ℝ),
            exp ((1 - z ^ 2) * t) * gapSinhMass ρ z (u t))) :
    0 < -d := by
  let J := slopeConstant ρ μ
  have hJ : 0 < J := slopeConstant_pos ρ hμ
  let W := fun z : ℝ ↦ (1 - z ^ 2) * (G (-z) - G z) / 2
  have hW (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) r) : z * J ≤ W z := by
    have hz₁ : z < 1 := hz.2.trans_le hr₁
    let V := fun t : ℝ ↦ exp ((1 - z ^ 2) * t) * gapSinhMass ρ z (u t)
    let A := fun t : ℝ ↦ sinh (z * μ) * (exp t * gapMass ρ (u t))
    have hA : IntegrableOn A (Ioi (0 : ℝ)) := hmass.const_mul _
    have hpt (t : ℝ) (ht : 0 < t) : 0 ≤ V t ∧ V t ≤ A t := by
      have hu0 := (hub t ht).1
      have huμ := (hub t ht).2
      have hn := gapSinhMass_nonneg (ρ := ρ) hz.1.le hu0
      refine ⟨mul_nonneg (exp_nonneg _) hn, ?_⟩
      dsimp only [V, A]
      have hv : exp ((1 - z ^ 2) * t) ≤ exp t := exp_le_exp.mpr (by nlinarith [sq_nonneg z])
      have hℓ := gapSinhMass_le (ρ := ρ) hz.1.le hu0 huμ
      calc
        _ ≤ exp t * gapSinhMass ρ z (u t) := mul_le_mul_of_nonneg_right hv hn
        _ ≤ exp t * (sinh (z * μ) * gapMass ρ (u t)) :=
          mul_le_mul_of_nonneg_left hℓ (exp_nonneg _)
        _ = _ := by ring
    have hVi : IntegrableOn V (Ioi (0 : ℝ)) := by
      apply hA.mono'
      · have hmeas := (gapSinhMass_continuous ρ z).measurable.comp hu
        exact ((by fun_prop : Measurable (fun t : ℝ ↦ exp ((1 - z ^ 2) * t))).mul
          hmeas).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simpa [Real.norm_eq_abs, abs_of_nonneg (hpt t ht).1] using (hpt t ht).2
    have hVpos := setIntegral_nonneg (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi (fun t ht ↦ (hpt t ht).1)
    have hV : (∫ t in Ioi (0 : ℝ), V t) ≤ ∫ t in Ioi (0 : ℝ), A t :=
      setIntegral_mono_on hVi hA measurableSet_Ioi (fun t ht ↦ (hpt t ht).2)
    have hscaled : (1 - z ^ 2) * (∫ t in Ioi (0 : ℝ), V t) ≤ ∫ t in Ioi (0 : ℝ), A t :=
      (mul_le_of_le_one_left hVpos (by nlinarith)).trans hV
    dsimp only [A] at hscaled
    rw [integral_const_mul] at hscaled
    have hl := slopeConstant_le_sinhLoss (ρ := ρ) hz.1.le hμ.le
    dsimp only [W, J]
    rw [hodd z hz]
    dsimp only [V] at hscaled
    linarith
  have hneg : HasDerivAt (fun z : ℝ ↦ G (-z)) (-d) 0 := by
    have hg' : HasDerivAt G d (-(0 : ℝ)) := by simpa using hg
    simpa [Function.comp_def] using hg'.comp 0 ((hasDerivAt_id (0 : ℝ)).neg)
  have hp : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) 0 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).pow 2)) using 1
    · funext z
      rfl
    · norm_num [id]
  have hW' : HasDerivAt W (-d) 0 := by
    convert (hp.mul (hneg.sub hg)).div_const 2 using 1
    simp
    ring
  have hlim := hW'.tendsto_slope_zero_right
  have hlow : J ≤ -d := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with z hz h1
    have hz' : 0 < z := hz
    have hi := hW z ⟨hz', h1⟩
    have hzero : W 0 = 0 := by simp [W]
    have hd : J ≤ W z / z := (le_div_iff₀ hz').mpr (by rwa [mul_comm])
    simpa only [zero_add, hzero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using hd
  exact hJ.trans_le hlow

end AmericanPut
