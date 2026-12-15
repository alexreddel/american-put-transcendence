import AmericanPut.Analysis.PriceJump

/-!
# The normalized iterates of the boundary first jump

The quadratic recurrence reconstructs a pair of analytic traces at every
index. Its factorial-normalized first jump follows from the convolution
product rule, and its Laplace coefficients match the formal recursion.
-/

open Finset Set PowerSeries
open scoped ComplexConjugate PowerSeries

namespace AmericanPut

open Arithmetic Formal

private noncomputable def quadraticTraceKernel (n : ℕ) (x : ℝ) : ℂ :=
  Complex.I * (Real.sqrt (x + n) : ℂ) / n

private theorem continuous_quadraticTraceKernel (n : ℕ) : Continuous (quadraticTraceKernel n) := by
  unfold quadraticTraceKernel
  fun_prop

private theorem quadraticTraceKernel_quadrant (n : ℕ) (hn : 0 < n) (ω : ℂ) :
    HasQuadrantContinuation (fun x : ℝ ↦ ω * (Real.sqrt (x + n) : ℂ) / n) := by
  have hslit (z : ℂ) (hz : 0 ≤ z.re) : z + (n : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, Complex.add_re, Complex.natCast_re]
    exact Or.inl (add_pos_of_nonneg_of_pos hz (by exact_mod_cast hn))
  refine ⟨fun z : ℂ ↦ ω * (z + n) ^ (1 / 2 : ℂ) / n, ?_, ?_, ?_⟩
  · have ha : AnalyticOnNhd ℂ (fun z : ℂ ↦ (z + (n : ℂ)) ^ (1 / 2 : ℂ)) upperRightQuadrant :=
      (analyticOnNhd_id.add analyticOnNhd_const).cpow analyticOnNhd_const
        (fun z hz ↦ hslit z hz.1.le)
    exact (analyticOnNhd_const.mul ha).div_const
  · have hc : ContinuousOn (fun z : ℂ ↦ (z + (n : ℂ)) ^ (1 / 2 : ℂ)) closedUpperRightQuadrant :=
      (continuous_id.add continuous_const).continuousOn.cpow_const (fun z hz ↦ hslit z hz.1)
    exact (continuousOn_const.mul hc).div_const _
  · intro x hx
    dsimp only
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (add_nonneg hx (Nat.cast_nonneg _))]
    simp

private theorem quadraticTraceKernel_quad (n : ℕ) (hn : 0 < n) :
    HasQuadrantContinuation (quadraticTraceKernel n) :=
  quadraticTraceKernel_quadrant n hn Complex.I

private theorem quadraticTraceKernel_quad_conj (n : ℕ) (hn : 0 < n) :
    HasQuadrantContinuation (fun x ↦ conj (quadraticTraceKernel n x)) := by
  simpa only [quadraticTraceKernel, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_natCast] using quadraticTraceKernel_quadrant n hn (-Complex.I)

variable {radius : ℝ}

private noncomputable def boundaryPriceTrace (Y : PriceTracePair radius) (n : ℕ) : PriceTracePair radius :=
  match n with
  | 0 => Y
  | k + 1 =>
    (PriceTracePair.sum (Finset.antidiagonal k) fun ij ↦
      if _h : ij ∈ Finset.antidiagonal k then
        (boundaryPriceTrace Y ij.1).convolve (boundaryPriceTrace Y ij.2)
      else Y).mul (quadraticTraceKernel (k + 1)) (continuous_quadraticTraceKernel _)
        (quadraticTraceKernel_quad _ k.succ_pos) (quadraticTraceKernel_quad_conj _ k.succ_pos)
termination_by n
decreasing_by
  · exact Finset.Nat.antidiagonal.fst_lt _h
  · exact Finset.Nat.antidiagonal.snd_lt _h

@[simp] private theorem boundaryPriceTrace_zero (Y : PriceTracePair radius) :
    boundaryPriceTrace Y 0 = Y := by rw [boundaryPriceTrace]

private theorem PriceTracePair.sum_congr {ι : Type*} (s : Finset ι)
    {A B : ι → PriceTracePair radius} (h : ∀ i ∈ s, A i = B i) :
    PriceTracePair.sum s A = PriceTracePair.sum s B := by
  have hu : (PriceTracePair.sum s A).upper = (PriceTracePair.sum s B).upper := by
    ext x
    exact Finset.sum_congr rfl fun i hi ↦ congrArg (fun P : PriceTracePair radius ↦ P.upper x) (h i hi)
  have hl : (PriceTracePair.sum s A).lower = (PriceTracePair.sum s B).lower := by
    ext x
    exact Finset.sum_congr rfl fun i hi ↦ congrArg (fun P : PriceTracePair radius ↦ P.lower x) (h i hi)
  generalize hA : PriceTracePair.sum s A = P at hu hl ⊢
  generalize hB : PriceTracePair.sum s B = Q at hu hl ⊢
  cases P
  cases Q
  cases hu
  cases hl
  rfl

private theorem boundaryPriceTrace_succ (Y : PriceTracePair radius) (k : ℕ) :
    boundaryPriceTrace Y (k + 1) =
      (PriceTracePair.sum (Finset.antidiagonal k) fun ij ↦
        (boundaryPriceTrace Y ij.1).convolve (boundaryPriceTrace Y ij.2)).mul
        (quadraticTraceKernel (k + 1)) (continuous_quadraticTraceKernel _)
        (quadraticTraceKernel_quad _ k.succ_pos) (quadraticTraceKernel_quad_conj _ k.succ_pos) := by
  rw [boundaryPriceTrace]
  congr 1
  exact PriceTracePair.sum_congr _ fun ij hij ↦ dite_eq_left hij

private theorem boundaryPriceTrace_jump (Y : PriceTracePair radius)
    (hY : ∀ x ∈ Ioo (0 : ℝ) (min radius 1), Y.lower (x + 1) - Y.upper (x + 1) =
      Complex.I * (Real.sqrt (x + 1) : ℂ) * rayConvolution Y.upper Y.upper x)
    (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (min radius 1)) :
    (boundaryPriceTrace Y n).lower (x + 1) - (boundaryPriceTrace Y n).upper (x + 1) =
      ((n : ℂ) + 1) * (boundaryPriceTrace Y (n + 1)).upper x := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases n with _ | k
    · rw [boundaryPriceTrace_zero, hY x hx, boundaryPriceTrace_succ]
      simp [PriceTracePair.mul, PriceTracePair.sum, PriceTracePair.convolve,
        quadraticTraceKernel]
    · have haux := PriceJumpFamily.convolve_trace_jump (boundaryPriceTrace Y) (boundaryPriceTrace Y) k
        (fun i hi ↦ ih i (by omega)) (fun i hi ↦ ih i (by omega)) x hx
      rw [boundaryPriceTrace_succ Y (k + 1), boundaryPriceTrace_succ Y k]
      simp only [PriceTracePair.mul, ← mul_sub]
      rw [haux]
      have he : quadraticTraceKernel (k + 1) (x + 1) * ((k : ℂ) + 1) =
          ((k + 1 : ℕ) + 1 : ℂ) * quadraticTraceKernel (k + 2) x := by
        simp only [quadraticTraceKernel, Nat.cast_add, Nat.cast_one]
        have ha : x + 1 + ((k : ℝ) + 1) = x + ((k : ℝ) + 2) := by ring
        rw [ha]
        have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
        have hk₂ : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
        push_cast
        have heq : (k : ℂ) + 1 + 1 = (k : ℂ) + 2 := by ring
        rw [heq]
        field_simp
      rw [← mul_assoc, he, mul_assoc]

/-- A boundary trace pair with the unit quadratic jump, and its normalized
iterates in the convolution algebra. -/
noncomputable def boundaryPriceJumpFamily (Y : PriceTracePair radius)
    (hY : ∀ x ∈ Ioo (0 : ℝ) (min radius 1), Y.lower (x + 1) - Y.upper (x + 1) =
      Complex.I * (Real.sqrt (x + 1) : ℂ) * rayConvolution Y.upper Y.upper x) : PriceJumpFamily radius where
  trace := boundaryPriceTrace Y
  jump := boundaryPriceTrace_jump Y hY

@[simp] theorem boundaryPriceJumpFamily_upper_zero (Y : PriceTracePair radius) (hY) :
    ((boundaryPriceJumpFamily Y hY).trace 0).upper = Y.upper := by
  simp [boundaryPriceJumpFamily]

/-- The two bank identities supply the continuous analytic trace pair used for
the iterated price jump. -/
noncomputable def priceTracePair_of_bank_identities (ρ : ℂ) (Yplus Yminus D : ℝ → ℂ)
    (hYplus : Continuous Yplus) (hYplus₀ : Yplus 0 = 0)
    (hYplusQ : HasQuadrantContinuation Yplus)
    (hYminusQ : HasQuadrantContinuation (fun x ↦ conj (Yminus x)))
    (hY : EqOn Yplus Yminus (Iio (1 : ℝ))) (hY₀ : ∀ x ≤ 0, Yminus x = 0)
    (hD₀ : ∀ x ≤ 0, D x = 0)
    (hplus : ∀ x > 0, D x = Yplus x + jumpOperator (bankKernel ρ Complex.I) D x)
    (hminus : ∀ x > 0, D x = Yminus x + jumpOperator (bankKernel ρ (-Complex.I)) D x) :
    PriceTracePair := by
  have hlowercont : Continuous Yminus := by
    let W := oppositeTraceFamily (bankKernel ρ Complex.I) (bankKernel ρ (-Complex.I)) Yplus
    have hshift := (shift_expansions_of_jump_equations (bankKernel_zero ρ Complex.I)
      (continuous_bankKernel ρ Complex.I) hYplus hYplus₀ hD₀ hplus hminus).2
    have heq : Yminus = integerShiftSum W := by
      ext x
      by_cases hx : 0 < x
      · exact hshift x hx
      · rw [hY₀ x (le_of_not_gt hx), integerShiftSum_apply_of_nonpos _ (le_of_not_gt hx)]
    rw [heq]
    exact continuous_integerShiftSum
      (continuous_oppositeTraceFamily (continuous_bankKernel ρ Complex.I)
        (continuous_bankKernel ρ (-Complex.I)) hYplus)
      (oppositeTraceFamily_apply_zero (bankKernel_zero ρ Complex.I)
        (bankKernel_zero ρ (-Complex.I)) hYplus₀)
  refine ⟨Yplus, Yminus, hYplus, hlowercont, hYplusQ.truncate _, hYminusQ.truncate _, ?_, hY₀, ?_⟩
  · intro x hx
    rw [hY (show x < 1 by linarith), hY₀ x hx]
  · have hh : closure (Iio (1 : ℝ)) ⊆ {x | Yplus x = Yminus x} :=
      closure_minimal hY (isClosed_eq hYplus hlowercont)
    rwa [closure_Iio] at hh

namespace Formal

private theorem quadraticTraceKernel_expansion :
    ∃ r > 0, ∀ n > 0, HasHalfPowerExpansion (quadraticTraceKernel n)
      (X ^ 2 * evenKernel (priceQuadraticKernel n 2)) r := by
  obtain ⟨r, hr, hK⟩ := bankKernel_hasHalfPowerExpansion 0 Complex.I
  refine ⟨r, hr, fun n hn ↦ ?_⟩
  have hw : weight ℂ 2 = 1 / 2 := by rw [weight_eq]; norm_num [Nat.factorial]
  have hjer : priceQuadraticKernel n 2 =
      fun k ↦ (2 / (n : ℂ)) * continuationKernel 0 complexOffset n 2 k := by
    funext k
    rw [priceQuadraticKernel_eq_offset]
    simp only [continuationKernel, map_zero, zero_add, show 2 - 1 = 1 by decide, pow_one,
      coeff_C_mul, complexOffset, hw]
    ring
  rw [hjer, evenKernel_const_mul, mul_left_comm (X ^ 2)]
  refine ((hK n 2 (by simp; omega)).const_mul (2 / (n : ℂ))).congr (fun x _ ↦ ?_)
  simp only [bankKernel, show 2 - 1 = 1 by decide, Nat.one_ne_zero, ite_false, zero_add,
    gapTaylorWeight, quadraticTraceKernel]
  norm_num

private theorem betaSectorSum_priceQuadraticKernel (U : ℕ → ℂ⟦X⟧) (k : ℕ) :
    betaSectorSum priceQuadraticKernel U (k + 1) =
      evenKernel (priceQuadraticKernel (k + 1) 2) *
        ∑ ij ∈ Finset.antidiagonal k, betaConvolution (U ij.1) (U ij.2) := by
  unfold betaSectorSum
  rw [sum_eq_single_of_mem 2 (by simp)]
  · rw [show k + 1 + 1 - 2 = k by omega]
    rfl
  · intro j _ hj
    have heq : evenKernel (priceQuadraticKernel (k + 1) j) = 0 := by
      ext m
      simp [evenKernel, priceQuadraticKernel, hj]
    rw [heq, zero_mul]

/-- The analytic family has the exact normalized quadratic sectors after Laplace transform. -/
theorem boundaryPriceJumpFamily_formalLaplace (Y : PriceTracePair radius) (hY)
    {A base : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r) (hA : HasHalfPowerExpansion Y.upper A r)
    (hbase : formalLaplace A = X ^ 3 * base) :
    ∃ R > 0, R ≤ r ∧ ∀ n,
      HasHalfPowerExpansion ((boundaryPriceJumpFamily Y hY).trace n).upper
        (betaJumpShiftFamily priceQuadraticKernel A n) R ∧
      formalLaplace (betaJumpShiftFamily priceQuadraticKernel A n) =
        X ^ (3 * (n + 1)) * upperSector base priceQuadraticKernel n := by
  obtain ⟨s, hs, hK⟩ := quadraticTraceKernel_expansion
  let R := min r s
  let U := betaJumpShiftFamily priceQuadraticKernel A
  have hU (n : ℕ) : HasHalfPowerExpansion (boundaryPriceTrace Y n).upper (U n) R := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | k
      · simpa only [boundaryPriceTrace_zero, U, betaJumpShiftFamily_eq, ite_true] using
          hA.mono_radius (min_le_left r s)
      · change HasHalfPowerExpansion (boundaryPriceTrace Y (k + 1)).upper
          (betaJumpShiftFamily priceQuadraticKernel A (k + 1)) R
        rw [boundaryPriceTrace_succ, betaJumpShiftFamily_eq, ite_eq_right k.succ_ne_zero,
          betaSectorSum_priceQuadraticKernel]
        have hterm (ij : ℕ × ℕ) (hij : ij ∈ Finset.antidiagonal k) :
            HasHalfPowerExpansion ((boundaryPriceTrace Y ij.1).convolve (boundaryPriceTrace Y ij.2)).upper
              (betaConvolution (U ij.1) (U ij.2)) R :=
          (ih ij.1 (Finset.Nat.antidiagonal.fst_lt hij)).rayConvolution
            (ih ij.2 (Finset.Nat.antidiagonal.snd_lt hij))
        simpa only [PriceTracePair.mul, PriceTracePair.sum] using
          ((hK (k + 1) k.succ_pos).mono_radius (min_le_right r s)).pointwise_mul
            (HasHalfPowerExpansion.finset_sum _ hterm)
  refine ⟨R, lt_min hr hs, min_le_left r s, fun n ↦ ⟨hU n, ?_⟩⟩
  have hU₀ : formalLaplace (U 0) = C 1 * X ^ 3 * base := by
    simpa only [U, betaJumpShiftFamily_eq, ite_true, map_one, one_mul] using hbase
  have hrec (n : ℕ) (hn : 0 < n) : U n = betaSectorSum priceQuadraticKernel U n := by
    change betaJumpShiftFamily priceQuadraticKernel A n = _
    conv_lhs => rw [betaJumpShiftFamily_eq, ite_eq_right hn.ne']
  simpa only [map_one, one_mul, pow_mul] using formalLaplace_upperSector_of_betaRecurrence
    1 base priceQuadraticKernel U hU₀ (fun n ↦ (hU n).1 0 (by decide)) hrec n

end Formal

end AmericanPut
