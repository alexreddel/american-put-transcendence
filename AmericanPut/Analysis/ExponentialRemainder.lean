import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-!
# Exponential Taylor remainder along a segment

The integral remainder gives a polynomial bound in the decaying half-plane.
-/

namespace AmericanPut

open Set
open scoped Interval

private theorem cexp_segment_iteratedDeriv (c : ℂ) (n : ℕ) :
    (iteratedDeriv n fun x : ℝ ↦ Complex.exp (c * x)) =
      fun x : ℝ ↦ c ^ n * Complex.exp (c * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have hlin : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
      simpa using ((hasDerivAt_id (x : ℂ)).const_mul c).comp_ofReal
    have hc := ((Complex.hasDerivAt_exp (c * x)).comp x hlin).const_mul (c ^ n)
    have hc' : HasDerivAt (fun y : ℝ ↦ c ^ n * Complex.exp (c * y))
        (c ^ n * (Complex.exp (c * x) * c)) x := hc
    rw [hc'.deriv]
    ring

/-- The analytic factor in the integral form of the exponential remainder. -/
noncomputable def cexpRemainderFactor (n : ℕ) (c : ℂ) : ℂ :=
  ∫ v in (0 : ℝ)..1, Complex.exp (c * v) * ((1 - v) ^ n / (n.factorial : ℝ) : ℝ)

/-- Taylor's formula for the complex exponential along the segment from
zero to `c`. -/
theorem cexp_sub_partialSum (c : ℂ) (n : ℕ) :
    Complex.exp c - (∑ j ∈ Finset.range (n + 1), c ^ j / (j.factorial : ℂ)) =
      c ^ (n + 1) * cexpRemainderFactor n c := by
  let f := fun x : ℝ ↦ Complex.exp (c * x)
  have hf : ContDiff ℝ (n + 1 : ℕ) f :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hu : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc zero_ne_one
  have hd (j : ℕ) (hj : j ≤ n + 1) {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
      iteratedDerivWithin j f (uIcc (0 : ℝ) 1) t = c ^ j * Complex.exp (c * t) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.contDiffAt.of_le (by exact_mod_cast hj)) ht]
    exact congrFun (cexp_segment_iteratedDeriv c j) t
  have hTaylor := taylor_integral_remainder (n := n) (x₀ := (0 : ℝ)) (x := 1) hf.contDiffOn
  rw [taylor_within_apply] at hTaylor
  have hSum :
      (∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ)⁻¹ * (1 - 0) ^ j) •
        iteratedDerivWithin j f (uIcc (0 : ℝ) 1) 0) =
      ∑ j ∈ Finset.range (n + 1), c ^ j / (j.factorial : ℂ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hd j (Nat.le_of_lt (Finset.mem_range.mp hj)) left_mem_uIcc]
    simp only [sub_zero, one_pow, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv]
    exact mul_comm _ _
  rw [hSum] at hTaylor
  have hIntegral :
      (∫ v in (0 : ℝ)..1, ((1 - v) ^ n / (n.factorial : ℝ)) •
        iteratedDerivWithin (n + 1) f (uIcc (0 : ℝ) 1) v) =
      c ^ (n + 1) *
        (∫ v in (0 : ℝ)..1, Complex.exp (c * v) * ((1 - v) ^ n / (n.factorial : ℝ) : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [hd (n + 1) le_rfl hv, Complex.real_smul]
    ring
  rw [hIntegral] at hTaylor
  simpa only [f, cexpRemainderFactor, Complex.ofReal_one, mul_one] using hTaylor

/-- A bound with no exponential growth in the imaginary direction. -/
theorem norm_cexpRemainderFactor_le (c : ℂ) (n : ℕ) :
    ‖cexpRemainderFactor n c‖ ≤ Real.exp (max 0 c.re) := by
  have bound (v : ℝ) (hv : v ∈ uIoc (0 : ℝ) 1) :
      ‖Complex.exp (c * v) * ((1 - v) ^ n / (n.factorial : ℝ) : ℝ)‖ ≤
        Real.exp (max 0 c.re) := by
    rw [uIoc_of_le zero_le_one] at hv
    have h0 : 0 ≤ v := hv.1.le
    have h1 : v ≤ 1 := hv.2
    have hpow : (1 - v) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hfac : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hden : 0 < (n.factorial : ℝ) := by positivity
    have hcoef : (1 - v) ^ n / (n.factorial : ℝ) ≤ 1 :=
      (div_le_iff₀ hden).2 (by simpa using hpow.trans hfac)
    have hreal : c.re * v ≤ max 0 c.re := by
      by_cases hc : 0 ≤ c.re
      · exact (mul_le_of_le_one_right hc h1).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) h0).trans (le_max_left _ _)
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    calc
      _ ≤ Real.exp (c.re * v) * 1 :=
        mul_le_mul_of_nonneg_left hcoef (Real.exp_nonneg _)
      _ ≤ Real.exp (max 0 c.re) := by simpa using Real.exp_le_exp.mpr hreal
  simpa [cexpRemainderFactor] using intervalIntegral.norm_integral_le_of_norm_le_const bound

/-- Polynomial growth of the Taylor remainder when the argument's real
part is bounded above. -/
theorem norm_cexp_sub_partialSum_le (c : ℂ) (n : ℕ) :
    ‖Complex.exp c - (∑ j ∈ Finset.range (n + 1), c ^ j / (j.factorial : ℂ))‖ ≤
      ‖c‖ ^ (n + 1) * Real.exp (max 0 c.re) := by
  rw [cexp_sub_partialSum, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (norm_cexpRemainderFactor_le c n) (by positivity)

end AmericanPut
