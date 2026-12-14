import AmericanPut.Analysis.BankKernel
import AmericanPut.Analysis.CutSectorExpansion
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Taylor coefficients of the translated bank kernels

The analytic square root and the formal binomial series have the same square and
the same constant coefficient. This identifies their convergent local expansions
without a separate binomial-series convergence theorem. Rescaling keeps the same
positive window at every integer shift.
-/

open Finset PowerSeries
open scoped PowerSeries

namespace AmericanPut.Formal

open Arithmetic

private noncomputable def doubleSubst : ℂ⟦X⟧ →ₐ[ℂ] ℂ⟦X⟧ :=
  substAlgHom (a := (X : ℂ⟦X⟧) ^ 2) (.X_pow (by decide))

private theorem doubleSubst_C (c : ℂ) : doubleSubst (C c) = C c := doubleSubst.commutes c

private theorem doubleSubst_X : doubleSubst X = (X : ℂ⟦X⟧) ^ 2 := substAlgHom_X _

private theorem evenKernel_eq_doubleSubst (A : ℂ⟦X⟧) :
    evenKernel (fun j ↦ coeff j A) = doubleSubst A := by
  ext n
  rw [evenKernel, coeff_mk, doubleSubst, coe_substAlgHom, coeff_subst_X_pow (by decide)]
  simp [Nat.dvd_iff_mod_eq_zero]

private theorem doubleSubst_rescale (n : ℕ) (A : ℂ⟦X⟧) :
    doubleSubst (rescale ((n : ℂ)⁻¹) A) = rescale (natSqrt n)⁻¹ (doubleSubst A) := by
  ext d
  simp only [← evenKernel_eq_doubleSubst, evenKernel, coeff_mk, coeff_rescale]
  split_ifs with hd
  · have hd' : d / 2 * 2 = d := by omega
    have h : (natSqrt n)⁻¹ ^ d = ((n : ℂ)⁻¹) ^ (d / 2) := by
      conv_lhs => rw [← hd', mul_comm, pow_mul, inv_pow, natSqrt_sq]
    rw [h]
  · rw [mul_zero]

private theorem sqrt_one_add_expansion :
    ∃ r > 0, HasHalfPowerExpansion (fun x ↦ (Real.sqrt (1 + x) : ℂ))
      (X ^ 2 * doubleSubst (binomialSeries ℂ ((1 : ℚ) / 2))) r := by
  let F : ℂ → ℂ := fun z ↦ (1 + z ^ 2) ^ (1 / 2 : ℂ)
  have hF : AnalyticAt ℂ F 0 := by
    have h : AnalyticAt ℂ (fun z : ℂ ↦ 1 + z ^ 2) 0 := by fun_prop
    exact h.cpow analyticAt_const (by norm_num [Complex.mem_slitPlane_iff])
  obtain ⟨B, r, hr, hB⟩ := HasHalfPowerExpansion.of_analyticAt_sqrt hF
  let A := mk fun j ↦ coeff (j + 2) B
  have hAB : B = X ^ 2 * A := by
    ext j
    rw [coeff_X_pow_mul']
    by_cases hj : 2 ≤ j
    · rw [ite_eq_left hj, show coeff (j - 2) A = coeff (j - 2 + 2) B from coeff_mk _ _,
        Nat.sub_add_cancel hj]
    · rw [ite_eq_right hj, hB.1 j (by omega)]
  have hRoot : HasHalfPowerExpansion (fun x ↦ (Real.sqrt (1 + x) : ℂ)) (X ^ 2 * A) r := by
    rw [← hAB]
    refine hB.congr fun x hx ↦ ?_
    change (1 + (Real.sqrt x : ℂ) ^ (2 : ℕ)) ^ (1 / 2 : ℂ) = (Real.sqrt (1 + x) : ℂ)
    have hz : (1 : ℂ) + (Real.sqrt x : ℂ) ^ (2 : ℕ) = ((1 + x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hx.1, Complex.ofReal_add, Complex.ofReal_one]
    rw [hz, Real.sqrt_eq_rpow, Complex.ofReal_cpow (add_nonneg zero_le_one hx.1)]
    norm_num
  have hA₀ : coeff 0 A = 1 := by
    have h := (hRoot.2 0 ⟨le_rfl, hr⟩).1.tsum_eq
    simp only [coeff_X_pow_mul, Real.sqrt_zero, Complex.ofReal_zero, add_zero, Real.sqrt_one,
      Complex.ofReal_one] at h
    rwa [tsum_eq_single 0 (fun i hi ↦ by rw [zero_pow hi, mul_zero]), pow_zero, mul_one] at h
  have hRootSq : HasHalfPowerExpansion (fun x ↦ (1 : ℂ) + (x : ℂ)) (X ^ 2 * A ^ 2) r := by
    refine (hRoot.pointwise_pow 2).congr fun x hx ↦ ?_
    change (Real.sqrt (1 + x) : ℂ) ^ (2 : ℕ) = (1 : ℂ) + (x : ℂ)
    rw [← Complex.ofReal_pow, Real.sq_sqrt (add_nonneg zero_le_one hx.1), Complex.ofReal_add,
      Complex.ofReal_one]
  have hPoly : HasHalfPowerExpansion (fun x ↦ (1 : ℂ) + (x : ℂ)) (X ^ 2 * (1 + X ^ 2)) r := by
    have h := (HasHalfPowerExpansion.const 1 r).add (HasHalfPowerExpansion.const 1 r).mul_x
    simpa only [mul_one, map_one, mul_add, pow_two, mul_assoc] using h
  have hSq : A ^ 2 = 1 + X ^ 2 := by
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) (hRootSq.eq_series_of_eqOn hr hPoly (fun _ _ ↦ rfl))
  let Q := binomialSeries ℂ ((1 : ℚ) / 2)
  have hQSq : Q ^ 2 = 1 + X := by
    dsimp only [Q]
    rw [pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num,
      binomialSeries_nat, pow_one]
  have hDoubleSq : doubleSubst Q ^ 2 = 1 + X ^ 2 := by
    rw [← map_pow, hQSq, map_add, map_one, doubleSubst_X]
  have hDouble₀ : coeff 0 (doubleSubst Q) = 1 := by
    rw [← evenKernel_eq_doubleSubst, evenKernel, coeff_mk]
    simpa only [Nat.zero_mod, ite_true, Nat.zero_div, coeff_zero_eq_constantCoeff_apply, Q] using
      (binomialSeries_constantCoeff (A := ℂ) ((1 : ℚ) / 2))
  have hsum : A + doubleSubst Q ≠ 0 := by
    intro h
    have he := congrArg (coeff 0) h
    rw [map_add, map_zero, hA₀, hDouble₀] at he
    norm_num at he
  have hmul : (A - doubleSubst Q) * (A + doubleSubst Q) = 0 := by
    calc
      _ = A ^ 2 - doubleSubst Q ^ 2 := by ring
      _ = _ := by rw [hSq, hDoubleSq, sub_self]
  have hA : A = doubleSubst Q := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsum)
  exact ⟨r, hr, hA ▸ hRoot⟩

/-- The translated bank kernels have the exact Taylor coefficients of `continuationKernel`,
with one common strictly positive expansion interval for all positive integer shifts. -/
theorem bankKernel_hasHalfPowerExpansion (ρ ω : ℂ) :
    ∃ r > 0, ∀ n : ℕ, ∀ j ∈ Icc 2 (n + 1),
      HasHalfPowerExpansion (fun x ↦ AmericanPut.bankKernel ρ ω (j - 1) (x + n))
        (X ^ 2 * evenKernel (continuationKernel ρ (fun m ↦ ω * natSqrt m) n j)) r := by
  obtain ⟨r, hr, hroot⟩ := sqrt_one_add_expansion
  refine ⟨r, hr, fun n j hj ↦ ?_⟩
  have hj' := mem_Icc.mp hj
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hscaled := hroot.comp_div hn
  change HasHalfPowerExpansion _ (X ^ 2 * rescale (natSqrt n)⁻¹ _) r at hscaled
  rw [← doubleSubst_rescale n] at hscaled
  change HasHalfPowerExpansion _ (X ^ 2 * doubleSubst (squareRootFactor n)) r at hscaled
  have hlin : HasHalfPowerExpansion (fun x ↦ ρ + (ω * natSqrt n) * (Real.sqrt (1 + x / n) : ℂ))
      (X ^ 2 * (C ρ + C (ω * natSqrt n) * doubleSubst (squareRootFactor n))) r := by
    convert (HasHalfPowerExpansion.const ρ r).add (hscaled.const_mul (ω * natSqrt n)) using 1
    ring
  have hcoeff : HasHalfPowerExpansion (fun x ↦ weight ℂ j *
      (ρ + (ω * natSqrt n) * (Real.sqrt (1 + x / n) : ℂ)) ^ (j - 1))
      (X ^ 2 * evenKernel (continuationKernel ρ (fun m ↦ ω * natSqrt m) n j)) r := by
    convert (hlin.pointwise_pow (j - 1)).const_mul (weight ℂ j) using 1
    change X ^ 2 * evenKernel (fun ℓ ↦ coeff ℓ (C (weight ℂ j) *
      (C ρ + C (ω * natSqrt n) * squareRootFactor n) ^ (j - 1))) = _
    simp only [evenKernel_eq_doubleSubst, map_mul, map_add, map_pow, doubleSubst_C]
    ring
  refine hcoeff.congr fun x hx ↦ ?_
  have hroot_add : natSqrt n * (Real.sqrt (1 + x / n) : ℂ) = (Real.sqrt (x + n) : ℂ) := by
    rw [natSqrt, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg n)]
    congr 2
    have hn₀ : (n : ℝ) ≠ 0 := (zero_lt_one.trans_le hn).ne'
    field_simp
    ring
  change weight ℂ j * (ρ + (ω * natSqrt n) * (Real.sqrt (1 + x / n) : ℂ)) ^ (j - 1) = _
  rw [mul_assoc ω, hroot_add, AmericanPut.bankKernel, ite_eq_right (by omega),
    show j - 1 + 1 = j by omega, AmericanPut.gapTaylorWeight, weight_eq]
  ring

private theorem evenKernel_sub (a b : ℕ → ℂ) :
    evenKernel (fun ℓ ↦ a ℓ - b ℓ) = evenKernel a - evenKernel b := by
  ext n
  simp only [evenKernel, coeff_mk, map_sub]
  split_ifs <;> simp

/-- Once the unshifted trace is given, the actual delayed bank kernels produce both
the convergent local opposite-bank sectors and the precise normalized formal recurrence. -/
theorem oppositeTraceFamily_bankKernels (ρ : ℂ) {Y : ℝ → ℂ} {A : ℂ⟦X⟧} {r : ℝ}
    (hr : 0 < r) (hY : HasHalfPowerExpansion Y A r) {c : ℂ} {base : ℂ⟦X⟧}
    (hA : formalLaplace A = C c * X ^ 3 * base) :
    ∃ (R : ℝ) (B : ℕ → ℂ⟦X⟧), 0 < R ∧ R ≤ r ∧ ∀ n,
      HasHalfPowerExpansion (AmericanPut.oppositeTraceFamily (AmericanPut.bankKernel ρ Complex.I)
        (AmericanPut.bankKernel ρ (-Complex.I)) Y n) (B n) R ∧
      formalLaplace (B n) = (C c * X ^ 3) ^ (n + 1) * putDifferenceSector ρ base n := by
  obtain ⟨rPlus, hrPlus, hPlus⟩ := bankKernel_hasHalfPowerExpansion ρ Complex.I
  obtain ⟨rMinus, hrMinus, hMinus⟩ := bankKernel_hasHalfPowerExpansion ρ (-Complex.I)
  let R := min r (min rPlus rMinus)
  let upper := continuationKernel ρ complexOffset
  let lower := continuationKernel ρ (fun n ↦ -complexOffset n)
  let difference (n j ℓ : ℕ) := upper n j ℓ - lower n j ℓ
  have hR : 0 < R := lt_min hr (lt_min hrPlus hrMinus)
  have hRr : R ≤ r := min_le_left _ _
  have hRplus : R ≤ rPlus := (min_le_right _ _).trans (min_le_left _ _)
  have hRminus : R ≤ rMinus := (min_le_right _ _).trans (min_le_right _ _)
  have hKplus (n : ℕ) (j : ℕ) (hj : j ∈ Icc 2 (n + 1)) :
      HasHalfPowerExpansion (fun x ↦ AmericanPut.bankKernel ρ Complex.I (j - 1) (x + n))
        (X ^ 2 * evenKernel (upper n j)) R := (hPlus n j hj).mono_radius hRplus
  have hKminus (n : ℕ) (j : ℕ) (hj : j ∈ Icc 2 (n + 1)) :
      HasHalfPowerExpansion (fun x ↦ AmericanPut.bankKernel ρ (-Complex.I) (j - 1) (x + n))
        (X ^ 2 * evenKernel (lower n j)) R := by
    simpa only [lower, complexOffset, neg_mul] using (hMinus n j hj).mono_radius hRminus
  have hKdiff (n : ℕ) (j : ℕ) (hj : j ∈ Icc 2 (n + 1)) : HasHalfPowerExpansion
      (fun x ↦ AmericanPut.bankKernel ρ Complex.I (j - 1) (x + n) -
        AmericanPut.bankKernel ρ (-Complex.I) (j - 1) (x + n))
      (X ^ 2 * evenKernel (difference n j)) R := by
    convert (hKplus n j hj).add ((hKminus n j hj).const_mul (-1)) using 1
    · ext x
      ring
    · simp only [difference, evenKernel_sub, map_neg, map_one, neg_one_mul]
      ring
  refine ⟨R, betaOppositeTraceFamily upper difference A, hR, hRr, fun n ↦ ⟨?_, ?_⟩⟩
  · exact oppositeTraceFamily_hasHalfPowerExpansion (AmericanPut.bankKernel_zero ρ Complex.I)
      (AmericanPut.bankKernel_zero ρ (-Complex.I)) (hY.mono_radius hRr) hKplus hKdiff n
  · exact oppositeTraceFamily_formalLaplace (AmericanPut.bankKernel_zero ρ Complex.I)
      (hY.mono_radius hRr) hA hKplus n

end AmericanPut.Formal
