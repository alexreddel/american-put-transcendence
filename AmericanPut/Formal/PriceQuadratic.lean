import AmericanPut.Formal.ShiftRecurrence
import AmericanPut.Arithmetic.PriceObstruction
import AmericanPut.Arithmetic.PricePrimeRoots

/-!
# Formal quadratic jump recurrence for the price argument

The index is the number of iterations of the first jump. The normalized
series have the common factor `h^(3(n+1))` removed at index `n`.
-/

namespace AmericanPut.Formal

open Arithmetic Finset IntermediateField PowerSeries
open scoped PowerSeries

/-- The Taylor coefficients of `i √(n + x) / n` at positive indices,
with only the quadratic convolution term present. -/
noncomputable def priceQuadraticKernel (n j k : ℕ) : ℂ :=
  if j = 2 then Complex.I / natSqrt n * coeff k (squareRootFactor n) else 0

theorem priceQuadraticKernel_mem (F : IntermediateField ℚ ℂ) {n j k : ℕ}
    (hi : Complex.I ∈ F) (hsqrt : natSqrt n ∈ F) :
    priceQuadraticKernel n j k ∈ F := by
  unfold priceQuadraticKernel
  split
  · exact F.mul_mem (F.div_mem hi hsqrt) (coefficientsIn_squareRootFactor F k n k le_rfl)
  · exact F.zero_mem

theorem priceQuadraticKernel_eq_offset (n k : ℕ) :
    priceQuadraticKernel n 2 k =
      Complex.I * natSqrt n / (n : ℂ) * coeff k (squareRootFactor n) := by
  rw [priceQuadraticKernel, ite_eq_left rfl, ← natSqrt_sq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hne : natSqrt n ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  field_simp

theorem upperSector_priceQuadraticKernel_succ (base : ℂ⟦X⟧) (k : ℕ) :
    upperSector base priceQuadraticKernel (k + 1) =
      kernelAction (3 * (k + 2)) (priceQuadraticKernel (k + 1) 2)
        (∑ ij ∈ Finset.antidiagonal k,
          upperSector base priceQuadraticKernel ij.1 * upperSector base priceQuadraticKernel ij.2) := by
  rw [upperSector_eq k.succ_pos]
  rw [sum_eq_single_of_mem 2 (by simp)]
  · congr 1
    rw [coeffAt, show k + 1 + 1 - 2 = k by omega, pow_two, coeff_mul]
    simp only [coeff_mk]
  · intro j _ hj
    have heq : priceQuadraticKernel (k + 1) j = fun _ ↦ 0 := by
      funext m
      simp only [priceQuadraticKernel, ite_eq_right hj]
    rw [heq, kernelAction_zero_kernel]

private theorem priceLeadingCoefficient_succ (c : ℂ) (k : ℕ) :
    priceLeadingCoefficient c (k + 1) =
      (Complex.I / natSqrt (k + 1)) *
        ∑ ij ∈ Finset.antidiagonal k, priceLeadingCoefficient c ij.1 * priceLeadingCoefficient c ij.2 := by
  unfold priceLeadingCoefficient
  rw [ofReal_priceAmplitude_succ]
  have hsum : (∑ ij ∈ Finset.antidiagonal k, Complex.I ^ ij.1 * c ^ (ij.1 + 1) *
       (priceAmplitude ij.1 : ℂ) * (Complex.I ^ ij.2 * c ^ (ij.2 + 1) * (priceAmplitude ij.2 : ℂ))) =
      (Complex.I ^ k * c ^ (k + 2)) *
        ∑ ij ∈ Finset.antidiagonal k, (priceAmplitude ij.1 : ℂ) * (priceAmplitude ij.2 : ℂ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro ij hij
    have h := mem_antidiagonal.mp hij
    rw [← h, pow_add Complex.I, show ij.1 + ij.2 + 2 = (ij.1 + 1) + (ij.2 + 1) by omega,
      pow_add c]
    ring
  rw [hsum, pow_succ Complex.I]
  ring

theorem coeff_zero_upperSector_priceQuadraticKernel (base : ℂ⟦X⟧) (n : ℕ) :
    coeff 0 (upperSector base priceQuadraticKernel n) = priceLeadingCoefficient (coeff 0 base) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · simp [priceLeadingCoefficient]
    rw [upperSector_priceQuadraticKernel_succ, coeff_zero_kernelAction, priceQuadraticKernel,
      ite_eq_left rfl, coeff_zero_squareRootFactor, mul_one, priceLeadingCoefficient_succ]
    congr 1
    rw [map_sum]
    exact sum_congr rfl fun ij hij ↦ by
      rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff_apply,
        ← coeff_zero_eq_constantCoeff_apply,
        ih _ (Finset.Nat.antidiagonal.fst_lt hij), ih _ (Finset.Nat.antidiagonal.snd_lt hij)]
      simp only [coeff_zero_eq_constantCoeff_apply]

theorem coefficientsIn_priceQuadraticSector {F : IntermediateField ℚ ℂ} {d : ℕ}
    {base : ℂ⟦X⟧} (hi : Complex.I ∈ F) (hb : CoefficientsIn F d base) (n : ℕ) :
    CoefficientsIn (radicalField F (n + 1)) d (upperSector base priceQuadraticKernel n) :=
  coefficientsIn_upperSector (hb.mono (le_radicalField F _)) fun m hm _ _ _ ↦
    priceQuadraticKernel_mem _ (le_radicalField F _ hi) (natSqrt_mem_radicalField F (by omega))

/-- The two low coefficients at each index, including the exceptional
possibility that the multiplier itself vanishes. -/
theorem price_quadratic_coefficients_obstruction
    (F : IntermediateField ℚ ℂ) (hF : F.FG) {d : ℝ} (hd : d ≠ 0) (hdF : (d : ℂ) ∈ F)
    (hiF : Complex.I ∈ F) (base : ℂ⟦X⟧) (hc : coeff 0 base ≠ 0)
    (g : ℕ → ℕ → ℂ) (hg : ∀ n, g n 0 = priceMultiplier d n)
    (hg' : ∀ n > 0, g n 1 = priceMultiplierSlope d n)
    (hg'₀ : g 0 1 = -(d : ℂ) ^ 3 / 6)
    (hZ : ∀ n, CoefficientsIn F 2 (kernelAction (3 * (n + 1)) (g n)
      (upperSector base priceQuadraticKernel n))) : False := by
  let c := coeff 0 base
  have hcF : c ∈ F := by
    have h := hZ 0 0 (by decide)
    simp only [coeff_zero_kernelAction, upperSector_zero, hg, priceMultiplier, ite_true] at h
    have hdiv := F.div_mem h hdF
    rwa [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hd)] at hdiv
  have hb : CoefficientsIn F 2 base := by
    intro m hm
    interval_cases m
    · exact hcF
    · have h := hZ 0 1 (by decide)
      simp only [coeff_one_kernelAction, upperSector_zero, hg, priceMultiplier, ite_true] at h
      have hdiv := F.div_mem h hdF
      rwa [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hd)] at hdiv
    · have h := hZ 0 2 (by decide)
      simp only [coeff_two_kernelAction, upperSector_zero, hg, hg'₀, priceMultiplier, ite_true,
        Nat.zero_add, Nat.mul_one, Nat.cast_ofNat] at h
      have hh := F.mul_mem (F.mul_mem (F.div_mem (ofNat_mem F 3) (ofNat_mem F 2))
        (F.div_mem (F.neg_mem (pow_mem hdF 3)) (ofNat_mem F 6))) hcF
      have hdiv := F.div_mem (F.sub_mem h hh) hdF
      rwa [add_sub_cancel_right, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hd)] at hdiv
  apply not_all_price_prime_sqrt_mem hF
  intro p _ hp
  apply price_prime_sqrt_mem hc hd hcF hdF hiF
    (fun n ↦ coeff 2 (upperSector base priceQuadraticKernel n))
    (fun n ↦ coefficientsIn_priceQuadraticSector hiF hb n 2 le_rfl) _ _ hp
  · intro n _
    simpa only [coeff_zero_kernelAction, hg, coeff_zero_upperSector_priceQuadraticKernel] using
      hZ n 0 (by decide)
  · intro n hn
    simpa only [coeff_two_kernelAction, hg, hg' n hn, coeff_zero_upperSector_priceQuadraticKernel,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using hZ n 2 le_rfl

end AmericanPut.Formal
