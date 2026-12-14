import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Formal Laplace transform for half-integer exponents

At index `n > 0`, the input represents the monomial `x^(n/2 - 1)` and the
output represents `t^(-n/2)`. The same index on the output is the ordinary
degree in `h = t^(-1/2)`. The beta integral gives the multiplication rule,
and the gamma recurrence gives the action of multiplication by `x`.
-/

open Finset MeasureTheory PowerSeries
open scoped PowerSeries

namespace AmericanPut.Formal

/-- The exponent parameter of the monomial at index `n`. -/
noncomputable def halfExponent (n : ℕ) : ℂ := (n : ℂ) / 2

theorem halfExponent_add (i j : ℕ) : halfExponent (i + j) = halfExponent i + halfExponent j := by
  simp only [halfExponent, Nat.cast_add, add_div]

@[simp] theorem halfExponent_re (n : ℕ) : (halfExponent n).re = (n : ℝ) / 2 := by
  rw [halfExponent, ← Complex.ofReal_natCast n, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    Complex.ofReal_re]

theorem halfExponent_re_pos {n : ℕ} (hn : 0 < n) : 0 < (halfExponent n).re := by
  rw [halfExponent_re]
  positivity

/-- The factor acquired on taking the Laplace transform of a monomial. -/
noncomputable def gammaWeight (n : ℕ) : ℂ := Complex.Gamma (halfExponent n)

@[simp] theorem gammaWeight_zero : gammaWeight 0 = 0 := by
  simp [gammaWeight, halfExponent, Complex.Gamma_zero]

theorem gammaWeight_ne_zero {n : ℕ} (hn : 0 < n) : gammaWeight n ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (halfExponent_re_pos hn)

theorem gammaWeight_add_two {n : ℕ} (hn : 0 < n) :
    gammaWeight (n + 2) = halfExponent n * gammaWeight n := by
  have h₂ : halfExponent 2 = 1 := by norm_num [halfExponent]
  have hn' : halfExponent n ≠ 0 := fun h ↦ (halfExponent_re_pos hn).ne' (by simp [h])
  rw [gammaWeight, halfExponent_add, h₂, Complex.Gamma_add_one _ hn', gammaWeight]

/-- The factor acquired on convolving two monomials. -/
noncomputable def betaWeight (i j : ℕ) : ℂ :=
  Complex.betaIntegral (halfExponent i) (halfExponent j)

theorem gammaWeight_mul_betaWeight {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    gammaWeight (i + j) * betaWeight i j = gammaWeight i * gammaWeight j := by
  unfold gammaWeight betaWeight
  rw [halfExponent_add, ← Complex.Gamma_mul_Gamma_eq_betaIntegral
    (halfExponent_re_pos hi) (halfExponent_re_pos hj)]

/-- The positive-ray Laplace transform of one monomial. -/
theorem laplace_halfMonomial {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ in Set.Ioi 0, (x : ℂ) ^ (halfExponent n - 1) * Complex.exp (-((t : ℂ) * x)) =
      gammaWeight n * (t : ℂ) ^ (-halfExponent n) := by
  rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi (halfExponent_re_pos hn) ht,
    gammaWeight, mul_comm, Complex.cpow_neg, one_div, Complex.inv_cpow]
  rw [Complex.arg_ofReal_of_nonneg ht.le]
  exact Real.pi_pos.ne

/-- Convolution of two monomials on a positive real segment. -/
theorem convolve_halfMonomial (i j : ℕ) {x : ℝ} (hx : 0 < x) :
    ∫ v : ℝ in 0..x, (v : ℂ) ^ (halfExponent i - 1) * ((x : ℂ) - v) ^ (halfExponent j - 1) =
      (x : ℂ) ^ (halfExponent (i + j) - 1) * betaWeight i j := by
  rw [betaWeight, halfExponent_add]
  exact Complex.betaIntegral_scaled _ _ hx

/-- The coefficientwise formal Laplace transform `L₀`. Positive indices are the
domain of the monomial model, so the constant coefficient of the output is zero. -/
noncomputable def formalLaplace : ℂ⟦X⟧ →ₗ[ℂ] ℂ⟦X⟧ where
  toFun a := mk fun n ↦ gammaWeight n * coeff n a
  map_add' a b := by ext n; simp [coeff_mk, mul_add]
  map_smul' c a := by ext n; simp [coeff_mk, smul_eq_mul, mul_left_comm]

@[simp] theorem coeff_formalLaplace (a : ℂ⟦X⟧) (n : ℕ) :
    coeff n (formalLaplace a) = gammaWeight n * coeff n a := by
  change coeff n (mk fun i ↦ gammaWeight i * coeff i a) = _
  rw [coeff_mk]

/-- The inverse formal Borel transform on series of zero constant coefficient. -/
noncomputable def formalBorel (a : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  mk fun n ↦ coeff n a / gammaWeight n

@[simp] theorem coeff_formalBorel (a : ℂ⟦X⟧) (n : ℕ) :
    coeff n (formalBorel a) = coeff n a / gammaWeight n := coeff_mk _ _

theorem formalLaplace_formalBorel (a : ℂ⟦X⟧) (ha : coeff 0 a = 0) :
    formalLaplace (formalBorel a) = a := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ha]
  · rw [coeff_formalLaplace, coeff_formalBorel, mul_comm, div_mul_cancel₀ _ (gammaWeight_ne_zero hn)]

theorem formalBorel_formalLaplace (a : ℂ⟦X⟧) (ha : coeff 0 a = 0) :
    formalBorel (formalLaplace a) = a := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ha]
  · rw [coeff_formalBorel, coeff_formalLaplace, mul_comm, mul_div_cancel_right₀ _ (gammaWeight_ne_zero hn)]

theorem formalLaplace_injective_on_zero_constant :
    Set.InjOn formalLaplace {a : ℂ⟦X⟧ | coeff 0 a = 0} := by
  intro a ha b hb h
  rw [← formalBorel_formalLaplace a ha, ← formalBorel_formalLaplace b hb, h]

/-- Formal coefficient convolution of the monomial kernels. -/
noncomputable def betaConvolution (a b : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  mk fun n ↦ ∑ ij ∈ antidiagonal n, betaWeight ij.1 ij.2 * (coeff ij.1 a * coeff ij.2 b)

theorem formalLaplace_betaConvolution (a b : ℂ⟦X⟧) (ha : coeff 0 a = 0) (hb : coeff 0 b = 0) :
    formalLaplace (betaConvolution a b) = formalLaplace a * formalLaplace b := by
  ext n
  simp only [coeff_formalLaplace, betaConvolution, coeff_mk, coeff_mul, mul_sum]
  refine sum_congr rfl fun (i, j) hij ↦ ?_
  have hij' : i + j = n := mem_antidiagonal.mp hij
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [ha]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hb]
  rw [← hij', ← mul_assoc, gammaWeight_mul_betaWeight hi hj]
  ring

/-- Multiplication by `x` shifts a half-integer exponent by two indices and corresponds
under `L₀` to `-∂t = (h³ / 2) ∂h`. -/
theorem formalLaplace_mul_X_sq (a : ℂ⟦X⟧) (ha : coeff 0 a = 0) :
    formalLaplace (X ^ 2 * a) = C (1 / 2 : ℂ) * (X ^ 3 * derivative (formalLaplace a)) := by
  ext n
  simp only [coeff_formalLaplace, coeff_X_pow_mul', coeff_C_mul, coeff_derivative]
  by_cases h₃ : 3 ≤ n
  · have h₂ : 2 ≤ n := by omega
    have hd : n - 3 + 1 = n - 2 := by omega
    have hc : ((n - 3 : ℕ) : ℂ) + 1 = ((n - 2 : ℕ) : ℂ) := by exact_mod_cast hd
    have hΓ : gammaWeight n = halfExponent (n - 2) * gammaWeight (n - 2) := by
      conv_lhs => rw [show n = n - 2 + 2 by omega, gammaWeight_add_two (by omega)]
    rw [ite_eq_left h₂, ite_eq_left h₃, hd, hc, hΓ, halfExponent]
    ring
  · by_cases h₂ : 2 ≤ n
    · have hn : n = 2 := by omega
      simp [hn, ha]
    · simp [h₂, h₃]

end AmericanPut.Formal
