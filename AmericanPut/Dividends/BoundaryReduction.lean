import AmericanPut.Analysis.PriceBoundaryJump
import AmericanPut.Analysis.PolynomialKernels
import AmericanPut.Formal.PriceField

/-! # Formal obstruction for the unweighted boundary cut

The leading coefficients of the iterated quadratic jump recover every
natural square root when there is no spatial multiplier.
-/

namespace AmericanPut.Dividends

open Arithmetic Finset Formal PowerSeries Set
open scoped PowerSeries

private theorem exists_fg_polynomial_coefficients {m : ℕ}
    (Q : MvPolynomial (Fin m) (Polynomial ℂ)) :
    ∃ F : IntermediateField ℚ ℂ, F.FG ∧ Complex.I ∈ F ∧ ∀ e l, (Q.coeff e).coeff l ∈ F := by
  classical
  let coefficients := Q.support.biUnion
    fun e ↦ (range ((Q.coeff e).natDegree + 1)).image (Q.coeff e).coeff
  let generators := insert Complex.I coefficients
  let F := IntermediateField.adjoin ℚ (generators : Set ℂ)
  refine ⟨F, IntermediateField.fg_adjoin_of_finite generators.finite_toSet,
    IntermediateField.subset_adjoin _ _ (by simp [generators]), fun e l ↦ ?_⟩
  by_cases he : e ∈ Q.support
  · by_cases hl : l ≤ (Q.coeff e).natDegree
    · apply IntermediateField.subset_adjoin ℚ _
      have hm : (Q.coeff e).coeff l ∈ coefficients := mem_biUnion.mpr
        ⟨e, he, mem_image.mpr ⟨l, mem_range.mpr (by omega), rfl⟩⟩
      simp [generators, hm]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hl)]
      exact F.zero_mem
  · rw [MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero]
    exact F.zero_mem

private theorem all_natural_sqrt_mem_of_leading_coefficients (E : IntermediateField ℚ ℂ)
    (hi : Complex.I ∈ E) {c : ℂ} (hc : c ≠ 0)
    (hlead : ∀ n, priceLeadingCoefficient c n ∈ E) (n : ℕ) : natSqrt n ∈ E := by
  have hcE : c ∈ E := by simpa [priceLeadingCoefficient] using hlead 0
  have hamplitude (j : ℕ) : (priceAmplitude j : ℂ) ∈ E := by
    have hscale : Complex.I ^ j * c ^ (j + 1) ∈ E :=
      E.mul_mem (pow_mem hi j) (pow_mem hcE (j + 1))
    have hnscale : Complex.I ^ j * c ^ (j + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ hc)
    have hdiv := E.div_mem (hlead j) hscale
    rwa [priceLeadingCoefficient, mul_div_cancel_left₀ _ hnscale] at hdiv
  rcases n with _ | k
  · simpa only [natSqrt_zero] using E.zero_mem
  let s := ∑ ij ∈ Finset.antidiagonal k, (priceAmplitude ij.1 : ℂ) * (priceAmplitude ij.2 : ℂ)
  have hs : s ∈ E := E.sum_mem fun ij _ ↦ E.mul_mem (hamplitude ij.1) (hamplitude ij.2)
  have hrec : (priceAmplitude (k + 1) : ℂ) = s / natSqrt (k + 1) :=
    ofReal_priceAmplitude_succ k
  have hne : s ≠ 0 := by
    intro hz
    rw [hz, zero_div] at hrec
    exact (Complex.ofReal_ne_zero.mpr (priceAmplitude_pos (k + 1)).ne') hrec
  have hdiv := E.div_mem hs (hamplitude (k + 1))
  rwa [hrec, div_div_cancel₀ hne] at hdiv

/-- The unweighted first jump precludes a polynomial differential equation
with polynomial coefficients for the initial boundary series. -/
theorem boundary_no_polynomial_baseEquation_of_first_jump {m : ℕ} {radius : ℝ}
    (hradius : 0 < radius) (Y : PriceTracePair radius)
    (hJump : ∀ x ∈ Ioo (0 : ℝ) (min radius 1), Y.lower (x + 1) - Y.upper (x + 1) =
      Complex.I * (Real.sqrt (x + 1) : ℂ) * rayConvolution Y.upper Y.upper x)
    {A base : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r) (hY : HasHalfPowerExpansion Y.upper A r)
    (hbase : formalLaplace A = X ^ 3 * base) (hlead : coeff 0 base ≠ 0) :
    ¬ ∃ Q : MvPolynomial (Fin m) (Polynomial ℂ), Q ≠ 0 ∧
      Q.eval₂ Polynomial.coeToPowerSeries.ringHom
        (fun j ↦ (rawSectorDeriv 0)^[j.val] (formalLaplace A)) = 0 := by
  classical
  obtain ⟨R, hR, _, hU⟩ := boundaryPriceJumpFamily_formalLaplace Y hJump hr hY hbase
  let U := betaJumpShiftFamily priceQuadraticKernel A
  have hU₀ : U 0 = A := by simp [U, betaJumpShiftFamily_eq]
  let v (j : Fin m) := (rawSectorDeriv 0)^[j.val] (formalLaplace (U 0))
  let f : Polynomial ℂ →+* ℂ⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  intro he
  rw [← hU₀] at he
  obtain ⟨Q, _, hQ, i, hi⟩ := exists_relation_with_nonzero_partial f
    (Polynomial.coe_injective ℂ) v he
  let P : MvPolynomial (Fin m) ℂ⟦X⟧ := MvPolynomial.C (X ^ 3) * MvPolynomial.map f Q
  let K (e : Fin m →₀ ℕ) := polynomialKernel (Q.coeff e)
  have hcoeff (e : Fin m →₀ ℕ) : P.coeff e = X ^ 3 * (Q.coeff e : ℂ⟦X⟧) := by
    simp only [P, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, f,
      Polynomial.coeToPowerSeries.ringHom_apply]
  have hP₀ (e : Fin m →₀ ℕ) : coeff 0 (P.coeff e) = 0 := by
    rw [hcoeff, coeff_X_pow_mul', ite_eq_right (by decide)]
  have hK (e : Fin m →₀ ℕ) : HasHalfPowerExpansion (K e) (formalBorel (P.coeff e)) R := by
    rw [hcoeff]
    exact polynomialKernel_hasHalfPowerExpansion _ _
  have hsep : (MvPolynomial.pderiv i P).eval v ≠ 0 := by
    simp only [P, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_map, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_map]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hi
  have hEq : P.eval v = 0 := by
    simp only [P, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_map, hQ, mul_zero]
  have hEqAll := rawSectorEquation_of_initial_price_jump hR hradius P (boundaryPriceJumpFamily Y hJump)
    (fun e _ ↦ hP₀ e) (fun e _ ↦ hK e) (fun e _ ↦ continuous_polynomialKernel (Q.coeff e))
    (fun e _ _ hx ↦ polynomialKernel_eq_zero_of_nonpos (Q.coeff e) hx)
    (fun e _ ↦ hasQuadrantContinuation_polynomialKernel (Q.coeff e))
    (fun e _ ↦ hasQuadrantContinuation_conj_polynomialKernel (Q.coeff e))
    (fun n ↦ (hU n).1) hEq
  obtain ⟨F, hF, hiF, hQF⟩ := exists_fg_polynomial_coefficients Q
  have hPF (e : Fin m →₀ ℕ) (l : ℕ) : coeff l (P.coeff e) ∈ F := by
    rw [hcoeff, coeff_X_pow_mul']
    split_ifs
    · rw [Polynomial.coeff_coe]
      exact hQF _ _
    · exact F.zero_mem
  obtain ⟨E, hE, hFE, hAll⟩ := exists_fg_field_of_rawSectorEquation P
    (fun n ↦ formalLaplace (U n)) F hF hPF ⟨i, hsep⟩ hEqAll
  have hLeading (n : ℕ) : priceLeadingCoefficient (coeff 0 base) n ∈ E := by
    have hm := hAll n (0 + 3 * (n + 1))
    change coeff (0 + 3 * (n + 1)) (formalLaplace (betaJumpShiftFamily priceQuadraticKernel A n)) ∈ E
      at hm
    rwa [(hU n).2, coeff_X_pow_mul, coeff_zero_upperSector_priceQuadraticKernel] at hm
  apply not_all_price_prime_sqrt_mem hE
  intro p _ _
  exact le_radicalField E p (all_natural_sqrt_mem_of_leading_coefficients E (hFE hiF) hlead hLeading p)

end AmericanPut.Dividends
