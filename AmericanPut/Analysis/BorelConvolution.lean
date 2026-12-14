import AmericanPut.Formal.Borel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Termwise convolution of convergent half-power kernels

On a positive real segment, absolute summability at the outer endpoint dominates
the entire product family uniformly. This justifies replacing the convolution by
the sum of the beta-integral monomial contributions.
-/

open Finset MeasureTheory PowerSeries Set
open scoped Interval PowerSeries

namespace AmericanPut.Formal

theorem halfMonomial_eq_sqrt_pow (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (y : ℂ) ^ (halfExponent (n + 2) - 1) = (Real.sqrt y : ℂ) ^ n := by
  have h : halfExponent (n + 2) - 1 = (((1 / 2 : ℝ) * n : ℝ) : ℂ) := by
    simp only [halfExponent, Nat.cast_add, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast]
    ring
  rw [h, ← Complex.ofReal_cpow hy, Real.rpow_mul_natCast hy, ← Real.sqrt_eq_rpow, Complex.ofReal_pow]

private theorem norm_mul_sqrt_pow_le (a : ℂ) (n : ℕ) {x y : ℝ} (hy : y ≤ x) :
    ‖a * (Real.sqrt y : ℂ) ^ n‖ ≤ ‖a‖ * (Real.sqrt x) ^ n := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg y)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg y) (Real.sqrt_le_sqrt hy) _) (norm_nonneg _)

theorem summable_prod_of_summable_nonneg {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ j, 0 ≤ b j) : Summable (fun ij : ℕ × ℕ ↦ a ij.1 * b ij.2) := by
  rw [summable_prod_of_nonneg (fun ij ↦ mul_nonneg (ha₀ ij.1) (hb₀ ij.2))]
  refine ⟨fun i ↦ hb.mul_left (a i), ?_⟩
  simp_rw [tsum_mul_left]
  exact ha.mul_right _

/-- Termwise integration of the forward convolution of two half-power series.
The monomials here have exponents `i / 2` and `j / 2` because their positive
Laplace indices are `i + 2` and `j + 2`. -/
theorem convolution_halfPower_series (a b : ℕ → ℂ) {x : ℝ} (hx : 0 < x)
    (ha : Summable fun i ↦ ‖a i‖ * (Real.sqrt x) ^ i)
    (hb : Summable fun j ↦ ‖b j‖ * (Real.sqrt x) ^ j) :
    HasSum (fun ij : ℕ × ℕ ↦ a ij.1 * b ij.2 * betaWeight (ij.1 + 2) (ij.2 + 2) *
      (Real.sqrt x : ℂ) ^ (ij.1 + ij.2 + 2))
    (∫ y : ℝ in 0..x, (∑' i, a i * (Real.sqrt y : ℂ) ^ i) *
      (∑' j, b j * (Real.sqrt (x - y) : ℂ) ^ j)) ∧
    Summable (fun ij : ℕ × ℕ ↦ ‖a ij.1 * b ij.2 * betaWeight (ij.1 + 2) (ij.2 + 2) *
      (Real.sqrt x : ℂ) ^ (ij.1 + ij.2 + 2)‖) := by
  let f (i : ℕ) (y : ℝ) := a i * (Real.sqrt y : ℂ) ^ i
  let g (j : ℕ) (y : ℝ) := b j * (Real.sqrt (x - y) : ℂ) ^ j
  let integrand (ij : ℕ × ℕ) (y : ℝ) := f ij.1 y * g ij.2 y
  let bound (ij : ℕ × ℕ) := (‖a ij.1‖ * (Real.sqrt x) ^ ij.1) * (‖b ij.2‖ * (Real.sqrt x) ^ ij.2)
  have hbound : Summable bound := by
    dsimp only [bound]
    exact summable_prod_of_summable_nonneg
      (a := fun i ↦ ‖a i‖ * (Real.sqrt x) ^ i) (b := fun j ↦ ‖b j‖ * (Real.sqrt x) ^ j) ha hb
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg x) _))
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg x) _))
  have hle (y : ℝ) (hy : y ∈ Ι (0 : ℝ) x) (ij : ℕ × ℕ) : ‖integrand ij y‖ ≤ bound ij := by
    rw [uIoc_of_le hx.le] at hy
    have hxy : x - y ≤ x := sub_le_self x hy.1.le
    simp only [integrand, norm_mul, bound]
    exact mul_le_mul (norm_mul_sqrt_pow_le (a ij.1) ij.1 hy.2)
      (norm_mul_sqrt_pow_le (b ij.2) ij.2 hxy) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg x) _))
  have hsum : HasSum (fun ij ↦ ∫ y in 0..x, integrand ij y)
      (∫ y in 0..x, (∑' i, f i y) * (∑' j, g j y)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := volume) (F := integrand) (f := fun y ↦ (∑' i, f i y) * (∑' j, g j y))
      (fun ij _ ↦ bound ij) (fun ij ↦ ?_) (fun ij ↦ ae_of_all _ fun y hy ↦ hle y hy ij)
      (ae_of_all _ fun _ _ ↦ hbound) intervalIntegrable_const (ae_of_all _ fun y hy ↦ ?_)
    · have hcont : Continuous (integrand ij) := by
        dsimp only [integrand, f, g]
        fun_prop
      exact hcont.aestronglyMeasurable
    · have hy' := (uIoc_of_le hx.le ▸ hy)
      have hfs : Summable (fun i ↦ f i y) :=
        .of_norm_bounded ha (fun i ↦ norm_mul_sqrt_pow_le (a i) i hy'.2)
      have hgs : Summable (fun j ↦ g j y) :=
        .of_norm_bounded hb (fun j ↦ norm_mul_sqrt_pow_le (b j) j (sub_le_self x hy'.1.le))
      have hp : Summable (fun ij ↦ integrand ij y) := Summable.of_norm_bounded hbound (hle y hy)
      exact HasSum.mul (f := fun i : ℕ ↦ f i y) (g := fun j : ℕ ↦ g j y)
        hfs.hasSum hgs.hasSum hp
  have heq (ij : ℕ × ℕ) :
      a ij.1 * b ij.2 * betaWeight (ij.1 + 2) (ij.2 + 2) * (Real.sqrt x : ℂ) ^ (ij.1 + ij.2 + 2) =
        ∫ y in 0..x, integrand ij y := by
    have hxexp : ij.1 + 2 + (ij.2 + 2) = ij.1 + ij.2 + 2 + 2 := by omega
    calc
      _ = (a ij.1 * b ij.2) * ((x : ℂ) ^ (halfExponent (ij.1 + 2 + (ij.2 + 2)) - 1) *
          betaWeight (ij.1 + 2) (ij.2 + 2)) := by
        rw [hxexp, halfMonomial_eq_sqrt_pow _ hx.le]
        ring
      _ = _ := by
        rw [← convolve_halfMonomial _ _ hx, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le hx.le] at hy
        rw [halfMonomial_eq_sqrt_pow _ hy.1, ← Complex.ofReal_sub,
          halfMonomial_eq_sqrt_pow _ (sub_nonneg.mpr hy.2)]
        dsimp only [integrand, f, g]
        ring
  simp only [heq]
  refine ⟨hsum, .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ij ↦ ?_) (hbound.mul_right |x - 0|)⟩
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ hle y hy ij

/-- Convolution adds the two lower bounds of two on the Laplace indices. -/
theorem coeff_betaConvolution_of_lt_four (a b : ℂ⟦X⟧)
    (ha : ∀ i < 2, coeff i a = 0) (hb : ∀ j < 2, coeff j b = 0) {n : ℕ} (hn : n < 4) :
    coeff n (betaConvolution a b) = 0 := by
  rw [betaConvolution, coeff_mk]
  refine sum_eq_zero fun ij hij ↦ ?_
  have hij' := mem_antidiagonal.mp hij
  by_cases h : ij.1 < 2
  · rw [ha _ h, zero_mul, mul_zero]
  · rw [hb _ (by omega), mul_zero, mul_zero]

private theorem coeff_betaConvolution_shift (a b : ℂ⟦X⟧)
    (ha : ∀ i < 2, coeff i a = 0) (hb : ∀ j < 2, coeff j b = 0) (n : ℕ) :
    coeff (n + 4) (betaConvolution a b) = ∑ ij ∈ antidiagonal n,
      betaWeight (ij.1 + 2) (ij.2 + 2) * (coeff (ij.1 + 2) a * coeff (ij.2 + 2) b) := by
  let e : (ℕ × ℕ) ↪ ℕ × ℕ := ⟨fun ij ↦ (ij.1 + 2, ij.2 + 2), fun ij kl h ↦
    Prod.ext (by have := congrArg Prod.fst h; dsimp at this; omega)
      (by have := congrArg Prod.snd h; dsimp at this; omega)⟩
  have he : (antidiagonal n).map e = {ij ∈ antidiagonal (n + 4) | 2 ≤ ij.1 ∧ 2 ≤ ij.2} := by
    ext ij
    simp only [mem_map, mem_filter, mem_antidiagonal]
    constructor
    · rintro ⟨kl, hkl, rfl⟩
      change (kl.1 + 2) + (kl.2 + 2) = n + 4 ∧ 2 ≤ kl.1 + 2 ∧ 2 ≤ kl.2 + 2
      omega
    · rintro ⟨hs, h₁, h₂⟩
      refine ⟨(ij.1 - 2, ij.2 - 2), by omega, ?_⟩
      change (ij.1 - 2 + 2, ij.2 - 2 + 2) = ij
      exact Prod.ext (by omega) (by omega)
  rw [betaConvolution, coeff_mk]
  let term (ij : ℕ × ℕ) := betaWeight ij.1 ij.2 * (coeff ij.1 a * coeff ij.2 b)
  change (∑ ij ∈ antidiagonal (n + 4), term ij) = ∑ ij ∈ antidiagonal n, term (e ij)
  rw [← sum_map, he, sum_filter]
  refine sum_congr rfl fun ij _ ↦ ?_
  split_ifs with h
  · rfl
  · rcases not_and_or.mp h with h₁ | h₂
    · simp [term, ha _ (by omega : ij.1 < 2)]
    · simp [term, hb _ (by omega : ij.2 < 2)]

/-- A convergent pair of half-power kernels convolves to the kernel with the formal beta
coefficients. The hypotheses express absolute convergence at `x` and the absence of terms
with Laplace index below two, so the input kernels are ordinary continuous functions. -/
theorem betaConvolution_evaluates (a b : ℂ⟦X⟧) {x : ℝ} (hx : 0 < x)
    (ha₀ : ∀ i < 2, coeff i a = 0) (hb₀ : ∀ j < 2, coeff j b = 0)
    (ha : Summable fun i ↦ ‖coeff (i + 2) a‖ * (Real.sqrt x) ^ i)
    (hb : Summable fun j ↦ ‖coeff (j + 2) b‖ * (Real.sqrt x) ^ j) :
    HasSum (fun n ↦ coeff (n + 2) (betaConvolution a b) * (Real.sqrt x : ℂ) ^ n)
      (∫ y : ℝ in 0..x, (∑' i, coeff (i + 2) a * (Real.sqrt y : ℂ) ^ i) *
        (∑' j, coeff (j + 2) b * (Real.sqrt (x - y) : ℂ) ^ j)) ∧
    Summable (fun n ↦ ‖coeff (n + 2) (betaConvolution a b)‖ * (Real.sqrt x) ^ n) := by
  let value := ∫ y : ℝ in 0..x, (∑' i, coeff (i + 2) a * (Real.sqrt y : ℂ) ^ i) *
    (∑' j, coeff (j + 2) b * (Real.sqrt (x - y) : ℂ) ^ j)
  let term (ij : ℕ × ℕ) := coeff (ij.1 + 2) a * coeff (ij.2 + 2) b *
    betaWeight (ij.1 + 2) (ij.2 + 2) * (Real.sqrt x : ℂ) ^ (ij.1 + ij.2 + 2)
  have hprod : HasSum term value ∧ Summable (fun ij ↦ ‖term ij‖) :=
    convolution_halfPower_series (fun i ↦ coeff (i + 2) a) (fun j ↦ coeff (j + 2) b) hx ha hb
  let e : (Σ n : ℕ, antidiagonal n) ≃ ℕ × ℕ := HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hσ := (e.hasSum_iff (f := term)).mpr hprod.1
  have hdiag : HasSum (fun n ↦ ∑ ij ∈ antidiagonal n, term ij) value := by
    refine HasSum.sigma hσ fun n ↦ ?_
    change HasSum (fun ij : antidiagonal n ↦ term ij) (∑ ij ∈ antidiagonal n, term ij)
    simpa only [sum_coe_sort] using hasSum_fintype (fun ij : antidiagonal n ↦ term ij)
  let f (n : ℕ) := coeff (n + 2) (betaConvolution a b) * (Real.sqrt x : ℂ) ^ n
  have he (n : ℕ) : f (n + 2) = ∑ ij ∈ antidiagonal n, term ij := by
    change coeff (n + 4) (betaConvolution a b) * _ = _
    rw [coeff_betaConvolution_shift a b ha₀ hb₀ n, sum_mul]
    refine sum_congr rfl fun ij hij ↦ ?_
    simp only [term, mem_antidiagonal.mp hij]
    ring
  have hf : HasSum (fun n ↦ f (n + 2)) value := by simpa only [he] using hdiag
  have hhead : (∑ i ∈ range 2, f i) = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    simp only [f, coeff_betaConvolution_of_lt_four a b ha₀ hb₀ (show i + 2 < 4 by omega), zero_mul]
  constructor
  · simpa only [hhead, add_zero] using (hasSum_nat_add_iff (f := f) 2).mp hf
  · have hσnorm := (e.hasSum_iff (f := fun ij ↦ ‖term ij‖)).mpr hprod.2.hasSum
    have hdiagsum : Summable (fun n ↦ ∑ ij ∈ antidiagonal n, ‖term ij‖) := by
      refine (HasSum.sigma hσnorm (g := fun n ↦ ∑ ij ∈ antidiagonal n, ‖term ij‖) fun n ↦ ?_).summable
      change HasSum (fun ij : antidiagonal n ↦ ‖term ij‖) (∑ ij ∈ antidiagonal n, ‖term ij‖)
      rw [← sum_coe_sort (antidiagonal n) (fun ij ↦ ‖term ij‖)]
      exact hasSum_fintype (fun ij : antidiagonal n ↦ ‖term ij‖)
    have htail : Summable (fun n ↦ ‖f (n + 2)‖) :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ he n ▸ norm_sum_le _ _) hdiagsum
    have hfull := (summable_nat_add_iff (f := fun n ↦ ‖f n‖) 2).mp htail
    simpa only [f, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x)]
      using hfull

end AmericanPut.Formal
