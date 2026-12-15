import AmericanPut.Analysis.PriceBoundaryJump
import AmericanPut.Analysis.PriceMultiplierExpansion
import AmericanPut.Analysis.PolynomialKernels
import AmericanPut.Formal.PriceField

/-! # Differential obstruction for the sine-weighted initial cut -/

namespace AmericanPut.Formal

open Arithmetic Finset PowerSeries Set
open scoped ComplexConjugate PowerSeries

private theorem conj_priceJumpMultiplier (d : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    conj (priceJumpMultiplier d (x : ℂ)) = priceJumpMultiplier d (x : ℂ) := by
  rcases eq_or_lt_of_le hx with h | h
  · simp [← h]
  · rw [priceJumpMultiplier_eq_sin_div d h, Complex.conj_ofReal]

private theorem hasQuadrantContinuation_priceMultiplier (d : ℝ) (κ : ℂ) (n : ℕ) :
    HasQuadrantContinuation (fun x ↦ κ * priceJumpMultiplier d ((x + n : ℝ) : ℂ)) := by
  let a := priceJumpMultiplier d
  have hA : AnalyticOnNhd ℂ (fun z : ℂ ↦ a (z + n)) univ :=
    (analyticOnNhd_priceJumpMultiplier d).comp (analyticOnNhd_id.add analyticOnNhd_const)
      (mapsTo_univ _ _)
  have hh : AnalyticOnNhd ℂ (fun z : ℂ ↦ κ * a (z + n)) univ := analyticOnNhd_const.mul hA
  exact ⟨_, hh.mono (subset_univ _), hh.continuousOn.mono (subset_univ _),
    fun x _ ↦ by push_cast; rfl⟩

private theorem hasQuadrantContinuation_conj_priceMultiplier (d : ℝ) (κ : ℂ) (n : ℕ) :
    HasQuadrantContinuation (fun x ↦ conj (κ * priceJumpMultiplier d ((x + n : ℝ) : ℂ))) := by
  obtain ⟨f, hfa, hfc, hf⟩ := hasQuadrantContinuation_priceMultiplier d (conj κ) n
  refine ⟨f, hfa, hfc, fun x hx ↦ ?_⟩
  rw [hf x hx]
  change conj κ * priceJumpMultiplier d ((x + n : ℝ) : ℂ) =
    conj (κ * priceJumpMultiplier d ((x + n : ℝ) : ℂ))
  rw [map_mul, conj_priceJumpMultiplier d (by positivity : 0 ≤ x + (n : ℝ))]

private theorem exists_fg_polynomialField {m : ℕ} (Q : MvPolynomial (Fin m) (Polynomial ℂ))
    (d : ℝ) (κ : ℂ) : ∃ F : IntermediateField ℚ ℂ, F.FG ∧ (d : ℂ) ∈ F ∧ κ ∈ F ∧
      Complex.I ∈ F ∧ ∀ e l, (Q.coeff e).coeff l ∈ F := by
  classical
  let s := Q.support.biUnion fun e ↦ (range ((Q.coeff e).natDegree + 1)).image (Q.coeff e).coeff
  let t := insert (d : ℂ) (insert κ (insert Complex.I s))
  let F := IntermediateField.adjoin ℚ (t : Set ℂ)
  refine ⟨F, IntermediateField.fg_adjoin_of_finite t.finite_toSet,
    IntermediateField.subset_adjoin _ _ (by simp [t]),
    IntermediateField.subset_adjoin _ _ (by simp [t]),
    IntermediateField.subset_adjoin _ _ (by simp [t]), fun e l ↦ ?_⟩
  by_cases he : e ∈ Q.support
  · by_cases hl : l ≤ (Q.coeff e).natDegree
    · apply IntermediateField.subset_adjoin ℚ _
      have hm : (Q.coeff e).coeff l ∈ s := mem_biUnion.mpr
        ⟨e, he, mem_image.mpr ⟨l, mem_range.mpr (by omega), rfl⟩⟩
      simp [t, hm]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hl)]
      exact F.zero_mem
  · rw [MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero]
    exact F.zero_mem

/-- The first boundary jump forces differential transcendence of the initial
price germ after multiplication by the entire spatial kernel. -/
theorem price_no_polynomial_baseEquation_of_first_jump {m : ℕ} {radius : ℝ}
    (hradius : 0 < radius) (d : ℝ) (hd : d ≠ 0)
    (κ : ℂ) (hκ : κ ≠ 0) (Y : PriceTracePair radius)
    (hJump : ∀ x ∈ Ioo (0 : ℝ) (min radius 1), Y.lower (x + 1) - Y.upper (x + 1) =
      Complex.I * (Real.sqrt (x + 1) : ℂ) * rayConvolution Y.upper Y.upper x)
    {A base : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r) (hY : HasHalfPowerExpansion Y.upper A r)
    (hA : formalLaplace A = X ^ 3 * base) (hc : coeff 0 base ≠ 0) :
    ¬ ∃ Q : MvPolynomial (Fin m) (Polynomial ℂ), Q ≠ 0 ∧
      Q.eval₂ Polynomial.coeToPowerSeries.ringHom (fun j ↦ (rawSectorDeriv 0)^[j.val]
        (formalLaplace (evenKernel (fun k ↦ κ * priceMultiplierTaylor d 0 k) * A))) = 0 := by
  classical
  obtain ⟨R, hR, _, hU⟩ := boundaryPriceJumpFamily_formalLaplace Y hJump hr hY hA
  let g (n k : ℕ) := κ * priceMultiplierTaylor d n k
  let U := betaJumpShiftFamily priceQuadraticKernel A
  let B (n : ℕ) := evenKernel (g n) * U n
  have hcont : Continuous (fun x : ℝ ↦ κ * priceJumpMultiplier d (x : ℂ)) :=
    continuous_const.mul ((continuousOn_univ.mp (analyticOnNhd_priceJumpMultiplier d).continuousOn).comp
      Complex.continuous_ofReal)
  let G := (boundaryPriceJumpFamily Y hJump).translateMul
    (fun x ↦ κ * priceJumpMultiplier d (x : ℂ)) hcont
    (hasQuadrantContinuation_priceMultiplier d κ) (hasQuadrantContinuation_conj_priceMultiplier d κ)
  have hB (n : ℕ) : HasHalfPowerExpansion (G.trace n).upper (B n) R := by
    have hm' : HasHalfPowerExpansion (fun x ↦ κ * priceJumpMultiplier d ((n : ℂ) + x))
        (X ^ 2 * evenKernel (g n)) R := priceMultiplierTaylor_const_mul_expansion d κ n R
    refine (hm'.pointwise_mul (hU n).1).congr fun x _ ↦ ?_
    simp only [G, PriceJumpFamily.translateMul, PriceTracePair.mul, Complex.ofReal_add, Complex.ofReal_natCast]
    rw [add_comm (n : ℂ)]
  have hB₀ : B 0 = evenKernel (g 0) * A := by
    simp [B, U, betaJumpShiftFamily_eq]
  let v (j : Fin m) := (rawSectorDeriv 0)^[j.val] (formalLaplace (B 0))
  let f : Polynomial ℂ →+* ℂ⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  intro he
  rw [← show B 0 = _ from hB₀] at he
  obtain ⟨Q, _, hQ, i, hi⟩ := exists_relation_with_nonzero_partial f (Polynomial.coe_injective ℂ) v he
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
  have hEqAll := rawSectorEquation_of_initial_price_jump hR hradius P G
    (fun e _ ↦ hP₀ e) (fun e _ ↦ hK e) (fun e _ ↦ continuous_polynomialKernel (Q.coeff e))
    (fun e _ _ hx ↦ polynomialKernel_eq_zero_of_nonpos (Q.coeff e) hx)
    (fun e _ ↦ hasQuadrantContinuation_polynomialKernel (Q.coeff e))
    (fun e _ ↦ hasQuadrantContinuation_conj_polynomialKernel (Q.coeff e)) hB hEq
  obtain ⟨F, hF, hdF, hκF, hiF, hQF⟩ := exists_fg_polynomialField Q d κ
  have hPF (e : Fin m →₀ ℕ) (l : ℕ) : coeff l (P.coeff e) ∈ F := by
    rw [hcoeff, coeff_X_pow_mul']
    split_ifs
    · rw [Polynomial.coeff_coe]
      exact hQF _ _
    · exact F.zero_mem
  obtain ⟨E, hE, hFE, hFEall⟩ := exists_fg_field_of_rawSectorEquation P
    (fun n ↦ formalLaplace (B n)) F hF hPF ⟨i, hsep⟩ hEqAll
  apply price_quadratic_coefficients_obstruction E hE hd (hFE hdF) (hFE hiF) base hc
    (priceMultiplierTaylor d) (priceMultiplierTaylor_zero d) (fun _ hn ↦ priceMultiplierTaylor_one d hn)
    (priceMultiplierTaylor_one_zero d)
  intro n l _
  let k := 3 * (n + 1)
  let s := upperSector base priceQuadraticKernel n
  have hForm : formalLaplace (U n) = X ^ k * s := (hU n).2
  have hU₀ : coeff 0 (U n) = 0 := (hU n).1.1 0 (by decide)
  have hNorm : formalLaplace (B n) = X ^ k * kernelAction k (g n) s := by
    change formalLaplace (evenKernel (g n) * U n) = _
    rw [← formalBorel_formalLaplace (U n) hU₀, hForm]
    exact formalLaplace_evenKernel_mul_formalBorel _ (show 0 < k by dsimp [k]; omega) _
  have hm := hFEall n (l + k)
  rw [hNorm, coeff_X_pow_mul, show kernelAction k (g n) s =
    C κ * kernelAction k (priceMultiplierTaylor d n) s from kernelAction_const_mul_kernel _ _ _ _,
    coeff_C_mul] at hm
  have hdiv := E.div_mem hm (hFE hκF)
  rwa [mul_div_cancel_left₀ _ hκ] at hdiv

end AmericanPut.Formal
