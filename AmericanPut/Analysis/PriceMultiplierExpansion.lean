import AmericanPut.Analysis.PriceTransform
import AmericanPut.Analysis.HalfPowerExpansion
import AmericanPut.Formal.KernelTransport
import AmericanPut.Arithmetic.PriceObstruction
import Mathlib.Analysis.Analytic.ChangeOrigin

/-! # The shifted Taylor coefficients of the price multiplier -/

namespace AmericanPut.Formal

open Arithmetic Complex Filter PowerSeries Set
open scoped ENNReal NNReal PowerSeries Topology

private noncomputable def shiftedPriceSpatialSeries (d : ℝ) (n : ℕ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  if n = 0 then priceSpatialKernelSeries d else
    (priceSpatialKernelSeries d).changeOrigin (-(n : ℂ))

private theorem hasFPowerSeries_shiftedPriceSpatialSeries (d : ℝ) (n : ℕ) :
    HasFPowerSeriesOnBall (priceSpatialKernel d) (shiftedPriceSpatialSeries d n) (-(n : ℂ)) ⊤ := by
  have hr := priceSpatialKernelSeries_radius d
  have h : HasFPowerSeriesOnBall (priceSpatialKernel d) (priceSpatialKernelSeries d) 0 ⊤ := by
    change HasFPowerSeriesOnBall (priceSpatialKernelSeries d).sum (priceSpatialKernelSeries d) 0 ⊤
    simpa only [hr] using (priceSpatialKernelSeries d).hasFPowerSeriesOnBall
      (show 0 < (priceSpatialKernelSeries d).radius by rw [hr]; exact WithTop.top_pos)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [shiftedPriceSpatialSeries] using h
  · simpa only [zero_add, ENNReal.top_sub_coe, shiftedPriceSpatialSeries, ite_eq_right hn.ne'] using
      h.changeOrigin (y := -(n : ℂ)) ENNReal.coe_lt_top

/-- Coefficients of the Taylor expansion of the sine multiplier at shift `n`. -/
noncomputable def priceMultiplierTaylor (d : ℝ) (n j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * shiftedPriceSpatialSeries d n j (fun _ ↦ 1)

theorem priceMultiplierTaylor_expansion (d : ℝ) (n : ℕ) (r : ℝ) :
    HasHalfPowerExpansion (fun x ↦ priceJumpMultiplier d ((n : ℂ) + x))
      (X ^ 2 * evenKernel (priceMultiplierTaylor d n)) r := by
  refine ⟨fun i hi ↦ by rw [coeff_X_pow_mul', ite_eq_right hi.not_ge], fun x hx ↦ ?_⟩
  have h := hasFPowerSeries_shiftedPriceSpatialSeries d n
  have hx₀ : 0 ≤ x := hx.1
  let a := shiftedPriceSpatialSeries d n
  let e (j : ℕ) := 2 * j
  have he : Function.Injective e := by intro i j hij; dsimp [e] at hij; omega
  have hsum := h.hasSum (y := -(x : ℂ)) (by simp)
  have hargs (j : ℕ) : a j (fun _ ↦ -(x : ℂ)) =
      priceMultiplierTaylor d n j * (x : ℂ) ^ j := by
    have hs := (a j).map_smul_univ (fun _ ↦ -(x : ℂ)) (fun _ ↦ (1 : ℂ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hs
    rw [hs, priceMultiplierTaylor, show -(x : ℂ) = (-1 : ℂ) * x by ring, mul_pow]
    change (-1 : ℂ) ^ j * (x : ℂ) ^ j * a j (fun _ ↦ 1) =
      (-1 : ℂ) ^ j * a j (fun _ ↦ 1) * (x : ℂ) ^ j
    ring
  change HasSum (fun j ↦ a j (fun _ ↦ -(x : ℂ))) _ at hsum
  simp only [hargs, ← neg_add] at hsum
  let q : ℝ≥0 := ⟨x, hx₀⟩
  have hnorm := a.summable_norm_mul_pow (r := q) (ENNReal.coe_lt_top.trans_le h.r_le)
  have hnorm' : Summable fun j ↦ ‖priceMultiplierTaylor d n j‖ * x ^ j := by
    apply Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) hnorm
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp [priceMultiplierTaylor, a, norm_pow, one_pow]
  simp only [coeff_X_pow_mul]
  constructor
  · rw [← he.hasSum_iff (fun i hi ↦ ?_)]
    · simpa only [priceJumpMultiplier, Function.comp_def, e, evenKernel, coeff_mk, Nat.mul_mod_right,
        ite_true, Nat.mul_div_cancel_left _ (by decide : 0 < 2), pow_mul,
        ← Complex.ofReal_pow, Real.sq_sqrt hx₀] using hsum
    · rw [evenKernel, coeff_mk, ite_eq_right, zero_mul]
      intro hz
      exact hi ⟨i / 2, by dsimp [e]; omega⟩
  · obtain ⟨v, hv⟩ := hnorm'
    refine ⟨v, ?_⟩
    rw [← he.hasSum_iff (fun i hi ↦ ?_)]
    · simpa only [Function.comp_def, e, evenKernel, coeff_mk, Nat.mul_mod_right,
        ite_true, Nat.mul_div_cancel_left _ (by decide : 0 < 2), pow_mul,
        Real.sq_sqrt hx₀] using hv
    · rw [evenKernel, coeff_mk, ite_eq_right, norm_zero, zero_mul]
      intro hz
      exact hi ⟨i / 2, by dsimp [e]; omega⟩

/-- Multiplying the sine kernel by a constant scales each Taylor coefficient. -/
theorem priceMultiplierTaylor_const_mul_expansion (d : ℝ) (κ : ℂ) (n : ℕ) (r : ℝ) :
    HasHalfPowerExpansion (fun x ↦ κ * priceJumpMultiplier d ((n : ℂ) + x))
      (X ^ 2 * evenKernel (fun j ↦ κ * priceMultiplierTaylor d n j)) r := by
  rw [evenKernel_const_mul, mul_left_comm (X ^ 2)]
  exact (priceMultiplierTaylor_expansion d n r).const_mul κ

theorem priceMultiplierTaylor_zero (d : ℝ) (n : ℕ) :
    priceMultiplierTaylor d n 0 = priceMultiplier d n := by
  rw [priceMultiplierTaylor, pow_zero, one_mul,
    (hasFPowerSeries_shiftedPriceSpatialSeries d n).coeff_zero]
  change priceJumpMultiplier d (n : ℂ) = _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [priceMultiplier]
  · simpa only [priceMultiplier, ite_eq_right hn.ne', Complex.ofReal_div, Complex.ofReal_natCast]
      using priceJumpMultiplier_eq_sin_div d (x := n) (by exact_mod_cast hn)

theorem priceMultiplierTaylor_one_zero (d : ℝ) :
    priceMultiplierTaylor d 0 1 = -(d : ℂ) ^ 3 / 6 := by
  norm_num [priceMultiplierTaylor, shiftedPriceSpatialSeries, priceSpatialKernelSeries,
    FormalMultilinearSeries.ofScalars, Nat.factorial]
  ring

theorem priceMultiplierTaylor_one (d : ℝ) {n : ℕ} (hn : 0 < n) :
    priceMultiplierTaylor d n 1 = priceMultiplierSlope d n := by
  let x : ℝ := n
  have hx : 0 < x := Nat.cast_pos.mpr hn
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hg := (hasFPowerSeries_shiftedPriceSpatialSeries d n).hasFPowerSeriesAt.deriv
  rw [priceMultiplierTaylor, pow_one, ← hg, neg_one_mul]
  have hsp : DifferentiableAt ℂ (priceSpatialKernel d) (-(x : ℂ)) :=
    (analyticOnNhd_priceSpatialKernel d _ (mem_univ _)).differentiableAt
  have hprice : HasDerivAt (fun u : ℝ ↦ priceJumpMultiplier d (u : ℂ))
      (-deriv (priceSpatialKernel d) (-(n : ℂ))) x := by
    have hp : HasDerivAt (priceJumpMultiplier d)
        (-deriv (priceSpatialKernel d) (-(x : ℂ))) (x : ℂ) := by
      unfold priceJumpMultiplier
      simpa only [Function.comp_def, mul_neg, mul_one] using
        hsp.hasDerivAt.comp (x : ℂ) (hasDerivAt_neg (x : ℂ))
    simpa only [Complex.ofReal_re, x, Complex.ofReal_natCast] using hp.comp_ofReal
  have hsin := (Real.hasDerivAt_sin (d * Real.sqrt x)).comp x
    ((Real.hasDerivAt_sqrt hx.ne').const_mul d)
  have hquot := hsin.div (Real.hasDerivAt_sqrt hx.ne') hs
  have hcong : (fun u : ℝ ↦ (Real.sin (d * Real.sqrt u) / Real.sqrt u : ℂ)) =ᶠ[𝓝 x]
      fun u : ℝ ↦ priceJumpMultiplier d (u : ℂ) := by
    filter_upwards [Ioi_mem_nhds hx] with u hu
    rw [priceJumpMultiplier_eq_sin_div d hu, Complex.ofReal_div]
  have hreal₀ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hquot
  have hreal := hreal₀.congr_of_eventuallyEq (f₁ := fun u : ℝ ↦ priceJumpMultiplier d (u : ℂ))
    (by simpa only [Complex.ofRealCLM_apply, Complex.ofReal_div, Function.comp_def, Pi.div_apply]
      using hcong.symm)
  rw [← hprice.deriv, hreal.deriv, priceMultiplierSlope, priceMultiplier, ite_eq_right hn.ne']
  simp only [Complex.ofRealCLM_apply, Function.comp_apply]
  change _ =
    ((d : ℂ) * (Real.cos (d * Real.sqrt x) : ℂ) -
      (Real.sin (d * Real.sqrt x) : ℂ) / (Real.sqrt x : ℂ)) / (2 * n)
  have hsq : (Real.sqrt x : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast Real.sq_sqrt hx.le
  push_cast
  rw [← hsq]
  field_simp [Complex.ofReal_ne_zero.mpr hs]

end AmericanPut.Formal
