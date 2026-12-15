import AmericanPut.Analysis.BankKernelExpansion
import AmericanPut.Analysis.PowerSeriesTransfer
import AmericanPut.Formal.Obstruction

/-!
# The differential obstruction from the two bank identities

Given the bank identities and their quadrant continuations, a regular polynomial
relation for the common initial germ would continue to the opposite trace and
transfer to all formal sectors. This contradicts the prime-radical obstruction.
-/

open Finset MeasureTheory PowerSeries Set
open scoped ComplexConjugate PowerSeries

namespace AmericanPut

theorem HasQuadrantContinuation.eq_zero_of_zero_interval {f : ℝ → ℂ}
    (h : HasQuadrantContinuation f) {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ x ∈ Ioo (0 : ℝ) δ, f x = 0) : ∀ x > 0, f x = 0 := by
  obtain ⟨F, hFa, hFc, hF⟩ := h
  intro x hx
  rw [← hF x hx.le]
  exact trace_eq_zero_of_zero_interval hFa (hFc.mono fun _ hz' ↦ ⟨hz'.1.le, hz'.2⟩) hδ
    (fun y hy ↦ (hF y hy.1.le).trans (hz y hy)) x hx

private theorem HasQuadrantContinuation.rayJet' {f : ℝ → ℂ}
    (hf : HasQuadrantContinuation f) (j : ℕ) : HasQuadrantContinuation (rayJet j f) := by
  have hpoly : HasQuadrantContinuation (fun x : ℝ ↦ (-(x : ℂ)) ^ j) :=
    ⟨fun z ↦ (-z) ^ j, analyticOnNhd_id.neg.pow j, (continuous_id.neg.pow j).continuousOn,
      fun _ _ ↦ rfl⟩
  exact hpoly.mul hf

private theorem hasQuadrantContinuation_convolutionPolynomial {ι : Type*} (s : Finset ι)
    {K : ι → ℝ → ℂ} (jets : ι → List ℕ) {Y : ℝ → ℂ}
    (hK : ∀ i ∈ s, HasQuadrantContinuation (K i)) (hY : HasQuadrantContinuation Y) :
    HasQuadrantContinuation (convolutionPolynomial s K jets Y) := by
  refine HasQuadrantContinuation.finset_sum _ fun i hi ↦ ?_
  have hmon (js : List ℕ) : HasQuadrantContinuation (convolutionMonomial (K i) Y js) := by
    induction js with
    | nil => exact hK i hi
    | cons j js ih => exact (hY.rayJet' j).rayConvolution ih
  exact hmon (jets i)

theorem conj_rayConvolution (f g : ℝ → ℂ) (x : ℝ) :
    conj (rayConvolution f g x) = rayConvolution (fun y ↦ conj (f y)) (fun y ↦ conj (g y)) x := by
  by_cases hx : 0 < x
  · simp only [rayConvolution, posConvolution, indicator_of_mem (Set.mem_Ioi.mpr hx),
      ContinuousLinearMap.mul_apply', intervalIntegral, map_sub, ← integral_conj, map_mul]
  · simp [rayConvolution_apply_of_nonpos _ _ (le_of_not_gt hx)]

private theorem conj_convolutionPolynomial {ι : Type*} (s : Finset ι) (K : ι → ℝ → ℂ)
    (jets : ι → List ℕ) (Y : ℝ → ℂ) (x : ℝ) :
    conj (convolutionPolynomial s K jets Y x) =
      convolutionPolynomial s (fun i y ↦ conj (K i y)) jets (fun y ↦ conj (Y y)) x := by
  have hmon (L : ℝ → ℂ) (js : List ℕ) : ∀ x,
      conj (convolutionMonomial L Y js x) =
        convolutionMonomial (fun y ↦ conj (L y)) (fun y ↦ conj (Y y)) js x := by
    induction js with
    | nil => intro x; rfl
    | cons j js ih =>
      intro y
      rw [convolutionMonomial, convolutionMonomial, conj_rayConvolution, funext ih]
      congr 1
      ext t
      simp [rayJet]
  simp only [convolutionPolynomial, map_sum, hmon]

private theorem convolutionPolynomial_congr_at {ι : Type*} (s : Finset ι) (K : ι → ℝ → ℂ)
    (jets : ι → List ℕ) {Y Z : ℝ → ℂ} {x : ℝ} (hYZ : EqOn Y Z (Iic x)) :
    convolutionPolynomial s K jets Y x = convolutionPolynomial s K jets Z x := by
  have hmon (L : ℝ → ℂ) (js : List ℕ) : EqOn (convolutionMonomial L Y js) (convolutionMonomial L Z js) (Iic x) := by
    induction js with
    | nil => intro y _; rfl
    | cons j js ih =>
      intro y hy
      rw [convolutionMonomial, convolutionMonomial]
      refine rayConvolution_congr_at (fun t ht ↦ ?_)
        (fun t ht ↦ ih (mem_Iic.mpr ((mem_Iic.mp ht).trans (mem_Iic.mp hy))))
      simp only [rayJet, hYZ (mem_Iic.mpr ((mem_Iic.mp ht).trans (mem_Iic.mp hy)))]
  exact sum_congr rfl fun i _ ↦ hmon (K i) (jets i) (mem_Iic.mpr le_rfl)

private theorem convolutionPolynomialCoeffs_eq_zero_via_boundary {ι : Type*} (s : Finset ι)
    {K : ι → ℝ → ℂ} (jets : ι → List ℕ) {W : ℕ → ℝ → ℂ}
    (hK : ∀ i ∈ s, Continuous (K i)) (hK0 : ∀ i ∈ s, ∀ x ≤ 0, K i x = 0)
    (hW : ∀ n, Continuous (W n)) (hW0 : ∀ n, W n 0 = 0)
    (hKq : ∀ i ∈ s, HasQuadrantContinuation (K i)) (hWq : ∀ n, HasQuadrantContinuation (W n))
    (hpoly : ∀ x > 0, convolutionPolynomial s K jets (integerShiftSum W) x = 0) :
    ∀ n x, 0 < x → convolutionPolynomialCoeffs s K jets W n x = 0 := by
  apply eq_zero_of_sum_integerShift _ (fun n ↦
    (hasQuadrantContinuation_convolutionPolynomialCoeffs s jets hKq hWq n).eq_zero_of_zero_interval zero_lt_one)
  intro n x hx
  have hsum := hpoly x ((Nat.cast_nonneg n).trans_lt hx.1)
  rw [convolutionPolynomial_integerShiftSum s jets hK hK0 hW hW0,
    integerShiftSum_eq_sum (N := n + 1) (by simpa only [Nat.cast_add, Nat.cast_one] using hx.2.le)] at hsum
  exact hsum

namespace Formal

/-- The obstruction for the initial sector under the analytic two-bank hypotheses.
The conjugated opposite trace has an upper-quadrant representative, which records
the actual lower-quadrant continuation of the opposite trace. -/
theorem baseEquation_ne_zero_of_bankIdentities {m : ℕ} (ρ : ℂ) (hsq : ρ ^ 2 ≠ 1)
    {Yplus Yminus D : ℝ → ℂ} {A base : ℂ⟦X⟧} {c : ℂ} {r : ℝ}
    (hc : c ≠ 0) (hr : 0 < r) (hbase : coeff 0 base = 1)
    (hYplus : HasHalfPowerExpansion Yplus A r) (hA : formalLaplace A = C c * X ^ 3 * base)
    (hYplus_c : Continuous Yplus) (hYplus₀ : Yplus 0 = 0)
    (hYplus_q : HasQuadrantContinuation Yplus)
    (hYminus_q : HasQuadrantContinuation (fun x ↦ conj (Yminus x)))
    (hagree : EqOn Yplus Yminus (Iio r)) (hYminus₀ : ∀ x ≤ 0, Yminus x = 0)
    (hD₀ : ∀ x ≤ 0, D x = 0)
    (hplus : ∀ x > 0, D x = Yplus x + jumpOperator (bankKernel ρ Complex.I) D x)
    (hminus : ∀ x > 0, D x = Yminus x + jumpOperator (bankKernel ρ (-Complex.I)) D x)
    (P : MvPolynomial (Fin m) ℂ⟦X⟧) (K : (Fin m →₀ ℕ) → ℝ → ℂ)
    (hP : ∀ e ∈ P.support, coeff 0 (P.coeff e) = 0)
    (hK : ∀ e ∈ P.support, HasHalfPowerExpansion (K e) (formalBorel (P.coeff e)) r)
    (hKc : ∀ e ∈ P.support, Continuous (K e)) (hK₀ : ∀ e ∈ P.support, ∀ x ≤ 0, K e x = 0)
    (hKq : ∀ e ∈ P.support, HasQuadrantContinuation (K e))
    (hKq_conj : ∀ e ∈ P.support, HasQuadrantContinuation (fun x ↦ conj (K e x)))
    (hsep : ∃ i, (MvPolynomial.pderiv i P).eval
      (fun j ↦ ((rawSectorDeriv 0)^[j.val]) ((C c * X ^ 3) * base)) ≠ 0) :
    P.eval (fun j ↦ ((rawSectorDeriv 0)^[j.val]) ((C c * X ^ 3) * base)) ≠ 0 := by
  intro hEq
  let plus := bankKernel ρ Complex.I
  let minus := bankKernel ρ (-Complex.I)
  let W := oppositeTraceFamily plus minus Yplus
  have hshift := (shift_expansions_of_jump_equations (bankKernel_zero ρ Complex.I)
    (continuous_bankKernel ρ Complex.I) hYplus_c hYplus₀ hD₀ hplus hminus).2
  have hshiftAll : Yminus = integerShiftSum W := by
    ext x
    by_cases hx : 0 < x
    · exact hshift x hx
    · rw [hYminus₀ x (le_of_not_gt hx), integerShiftSum_apply_of_nonpos _ (le_of_not_gt hx)]
  have hlocalPlus := convolutionPolynomial_eq_zero_of_baseEquation P hP hK hYplus
    (by rw [hA]; exact hEq)
  have hlocalMinus (x : ℝ) (hx : x ∈ Ioo 0 r) : convolutionPolynomial P.support K jetList Yminus x = 0 := by
    have he := convolutionPolynomial_congr_at P.support K jetList (Y := Yplus) (Z := Yminus)
      (x := x) (fun _ hy ↦ hagree ((mem_Iic.mp hy).trans_lt hx.2))
    exact he.symm.trans (hlocalPlus x ⟨hx.1.le, hx.2⟩)
  have hQminus := hasQuadrantContinuation_convolutionPolynomial P.support jetList hKq_conj hYminus_q
  have hglobal (x : ℝ) (hx : 0 < x) : convolutionPolynomial P.support K jetList Yminus x = 0 := by
    have he := hQminus.eq_zero_of_zero_interval hr (fun y hy ↦ by
      rw [← conj_convolutionPolynomial, hlocalMinus y hy, map_zero]) x hx
    rw [← conj_convolutionPolynomial] at he
    simpa using congrArg conj he
  have hcoeff := convolutionPolynomialCoeffs_eq_zero_via_boundary P.support jetList hKc hK₀
    (continuous_oppositeTraceFamily (continuous_bankKernel ρ Complex.I) (continuous_bankKernel ρ (-Complex.I)) hYplus_c)
    (oppositeTraceFamily_apply_zero (bankKernel_zero ρ Complex.I) (bankKernel_zero ρ (-Complex.I)) hYplus₀)
    hKq (hasQuadrantContinuation_oppositeTraceFamily (hasQuadrantContinuation_bankKernel ρ Complex.I)
      (hasQuadrantContinuation_bankKernel ρ (-Complex.I)) hYplus_q) (hshiftAll ▸ hglobal)
  obtain ⟨R, B, hR, hRr, hB⟩ := oppositeTraceFamily_bankKernels ρ hr hYplus hA
  have hEqall := rawSectorEquation_of_convolutionCoeffs_eq_zero hR P hP
    (fun e he ↦ (hK e he).mono_radius hRr) (fun n ↦ (hB n).1) (fun n x hx ↦ hcoeff n x hx.1)
  have hB' := funext fun n ↦ (hB n).2
  rw [hB'] at hEqall
  exact rawPutDifferenceSector_equation_ne_zero ρ hsq base hbase hc P hsep hEqall

end Formal

end AmericanPut
