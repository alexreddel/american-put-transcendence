import AmericanPut.Analysis.BankTransfer
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Ordinary ray kernels for polynomial coefficients

Multiplying the differential equation by `h³` ensures that every coefficient
kernel vanishes at zero. Its zero extension is continuous, and both it and
its conjugate have quadrant continuations.
-/

open Finset PowerSeries
open scoped ComplexConjugate Polynomial PowerSeries

namespace AmericanPut.Formal

/-- The inverse Laplace kernel of `h³ p(h)` with continuous zero extension. -/
noncomputable def polynomialKernel (p : ℂ[X]) (x : ℝ) : ℂ :=
  ∑ j ∈ p.support, (p.coeff j / gammaWeight (j + 3)) * (Real.sqrt x : ℂ) ^ (j + 1)

theorem continuous_polynomialKernel (p : ℂ[X]) : Continuous (polynomialKernel p) := by
  unfold polynomialKernel
  fun_prop

theorem polynomialKernel_eq_zero_of_nonpos (p : ℂ[X]) {x : ℝ} (hx : x ≤ 0) : polynomialKernel p x = 0 := by
  simp [polynomialKernel, Real.sqrt_eq_zero_of_nonpos hx]

private theorem hasQuadrantContinuation_sqrt_pow (a : ℂ) (j : ℕ) :
    HasQuadrantContinuation (fun x ↦ a * (Real.sqrt x : ℂ) ^ j) := by
  refine ⟨fun z ↦ a * (z ^ (1 / 2 : ℂ)) ^ j, ?_, ?_, ?_⟩
  · have h : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) upperRightQuadrant :=
      analyticOnNhd_id.cpow analyticOnNhd_const (fun z hz ↦ by
        rw [Complex.mem_slitPlane_iff]; exact Or.inl hz.1)
    exact analyticOnNhd_const.mul (h.pow _)
  · have h : ContinuousOn (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) closedUpperRightQuadrant := by
      intro z hz
      exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inl hz.1) (by norm_num)).continuousWithinAt
    exact continuousOn_const.mul (h.pow _)
  · intro x hx
    simp only
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
    norm_num

theorem hasQuadrantContinuation_polynomialKernel (p : ℂ[X]) : HasQuadrantContinuation (polynomialKernel p) :=
  HasQuadrantContinuation.finset_sum _ fun _ _ ↦ hasQuadrantContinuation_sqrt_pow _ _

theorem hasQuadrantContinuation_conj_polynomialKernel (p : ℂ[X]) :
    HasQuadrantContinuation (fun x ↦ conj (polynomialKernel p x)) := by
  simp only [polynomialKernel, map_sum, map_mul, map_pow, Complex.conj_ofReal]
  exact HasQuadrantContinuation.finset_sum _ fun _ _ ↦ hasQuadrantContinuation_sqrt_pow _ _

private theorem coefficient_kernel_halfPowerExpansion (a : ℂ) (j : ℕ) (r : ℝ) :
    HasHalfPowerExpansion (fun x ↦ a * (Real.sqrt x : ℂ) ^ j) (monomial (j + 2) a) r := by
  refine ⟨fun n hn ↦ by rw [coeff_monomial, ite_eq_right (by omega)], fun x _ ↦ ?_⟩
  have he (n : ℕ) : coeff (n + 2) (monomial (j + 2) a) = if n = j then a else 0 := by
    simp only [coeff_monomial, add_right_cancel_iff]
  have hsum (n : ℕ) : (if n = j then a else 0) * (Real.sqrt x : ℂ) ^ n =
      if n = j then a * (Real.sqrt x : ℂ) ^ j else 0 := by by_cases h : n = j <;> simp [h]
  have habs (n : ℕ) : ‖if n = j then a else 0‖ * (Real.sqrt x) ^ n =
      if n = j then ‖a‖ * (Real.sqrt x) ^ j else 0 := by by_cases h : n = j <;> simp [h]
  simp only [he, hsum, habs]
  exact ⟨hasSum_ite_eq _ _, (hasSum_ite_eq _ _).summable⟩

private theorem formalBorel_X_cube_polynomial (p : ℂ[X]) :
    formalBorel (X ^ 3 * (p : ℂ⟦X⟧)) = ∑ j ∈ p.support,
      monomial (j + 3) (p.coeff j / gammaWeight (j + 3)) := by
  ext n
  simp only [coeff_formalBorel, coeff_X_pow_mul', Polynomial.coeff_coe, map_sum, coeff_monomial]
  by_cases hn : 3 ≤ n
  · rw [ite_eq_left hn]
    rw [sum_eq_single (n - 3)]
    · rw [ite_eq_left (Nat.sub_add_cancel hn).symm, Nat.sub_add_cancel hn]
    · intro j _ hne
      rw [ite_eq_right (by omega)]
    · intro hnot
      rw [ite_eq_left (Nat.sub_add_cancel hn).symm, Polynomial.notMem_support_iff.mp hnot, zero_div]
  · rw [ite_eq_right hn, zero_div]
    exact (sum_eq_zero fun j _ ↦ ite_eq_right (by omega)).symm

theorem polynomialKernel_hasHalfPowerExpansion (p : ℂ[X]) (r : ℝ) :
    HasHalfPowerExpansion (polynomialKernel p) (formalBorel (X ^ 3 * (p : ℂ⟦X⟧))) r := by
  rw [formalBorel_X_cube_polynomial]
  unfold polynomialKernel
  refine HasHalfPowerExpansion.finset_sum _ fun j _ ↦ ?_
  exact coefficient_kernel_halfPowerExpansion (p.coeff j / gammaWeight (j + 3)) (j + 1) r

/-- Under the analytic two-bank hypotheses, the zeroth series satisfies no nonzero
differential polynomial with polynomial coefficients in `h`. Coefficient kernels are
constructed explicitly after multiplying the equation by `h³`. -/
theorem no_polynomial_baseEquation_of_bankIdentities {m : ℕ} (ρ : ℂ) (hsq : ρ ^ 2 ≠ 1)
    {Yplus Yminus D : ℝ → ℂ} {A base : ℂ⟦X⟧} {c : ℂ} {r : ℝ}
    (hc : c ≠ 0) (hr : 0 < r) (hbase : coeff 0 base = 1)
    (hYplus : HasHalfPowerExpansion Yplus A r) (hA : formalLaplace A = C c * X ^ 3 * base)
    (hYplus_c : Continuous Yplus) (hYplus₀ : Yplus 0 = 0)
    (hYplus_q : HasQuadrantContinuation Yplus)
    (hYminus_q : HasQuadrantContinuation (fun x ↦ conj (Yminus x)))
    (hagree : Set.EqOn Yplus Yminus (Set.Iio r)) (hYminus₀ : ∀ x ≤ 0, Yminus x = 0)
    (hD₀ : ∀ x ≤ 0, D x = 0)
    (hplus : ∀ x > 0, D x = Yplus x + jumpOperator (bankKernel ρ Complex.I) D x)
    (hminus : ∀ x > 0, D x = Yminus x + jumpOperator (bankKernel ρ (-Complex.I)) D x) :
    ¬ ∃ P : MvPolynomial (Fin m) ℂ[X], P ≠ 0 ∧
      P.eval₂ Polynomial.coeToPowerSeries.ringHom
        (fun j ↦ ((rawSectorDeriv 0)^[j.val]) ((C c * X ^ 3) * base)) = 0 := by
  let v (j : Fin m) := ((rawSectorDeriv 0)^[j.val]) ((C c * X ^ 3) * base)
  let f : ℂ[X] →+* ℂ⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  intro he
  obtain ⟨Q, _, hQ, i, hi⟩ := exists_relation_with_nonzero_partial f (Polynomial.coe_injective ℂ) v he
  let P : MvPolynomial (Fin m) ℂ⟦X⟧ := MvPolynomial.C (X ^ 3) * MvPolynomial.map f Q
  let K (e : Fin m →₀ ℕ) := polynomialKernel (Q.coeff e)
  have hcoeff (e : Fin m →₀ ℕ) : P.coeff e = X ^ 3 * (Q.coeff e : ℂ⟦X⟧) := by
    simp only [P, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, f,
      Polynomial.coeToPowerSeries.ringHom_apply]
  have hP₀ (e : Fin m →₀ ℕ) : coeff 0 (P.coeff e) = 0 := by
    rw [hcoeff, coeff_X_pow_mul', ite_eq_right (by decide)]
  have hK (e : Fin m →₀ ℕ) : HasHalfPowerExpansion (K e) (formalBorel (P.coeff e)) r := by
    rw [hcoeff]
    exact polynomialKernel_hasHalfPowerExpansion _ _
  have hsep : (MvPolynomial.pderiv i P).eval v ≠ 0 := by
    simp only [P, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_map, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_map]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hi
  have hEq : P.eval v = 0 := by
    simp only [P, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_map, hQ, mul_zero]
  exact baseEquation_ne_zero_of_bankIdentities ρ hsq hc hr hbase hYplus hA hYplus_c hYplus₀
    hYplus_q hYminus_q hagree hYminus₀ hD₀ hplus hminus P K (fun e _ ↦ hP₀ e) (fun e _ ↦ hK e)
    (fun e _ ↦ continuous_polynomialKernel (Q.coeff e))
    (fun e _ _ hx ↦ polynomialKernel_eq_zero_of_nonpos (Q.coeff e) hx)
    (fun e _ ↦ hasQuadrantContinuation_polynomialKernel (Q.coeff e))
    (fun e _ ↦ hasQuadrantContinuation_conj_polynomialKernel (Q.coeff e)) ⟨i, hsep⟩ hEq

end AmericanPut.Formal
