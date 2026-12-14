import AmericanPut.Analysis.BorelConvolution
import AmericanPut.Analysis.ShiftSums
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Convergent local half-power expansions

These expansions represent ordinary kernels at the positive-ray endpoint. The two
identically zero coefficients at Laplace indices zero and one ensure that evaluation
is an ordinary power series in `√x`. The representing coefficients are unique by
the theorem of isolated zeros.
-/

open Finset MeasureTheory PowerSeries Set
open scoped ENNReal PowerSeries NNReal Topology

namespace AmericanPut.Formal

/-- A function on `[0,r)` represented by an absolutely convergent half-power expansion. -/
def HasHalfPowerExpansion (f : ℝ → ℂ) (a : ℂ⟦X⟧) (r : ℝ) : Prop :=
  (∀ i < 2, coeff i a = 0) ∧ ∀ x ∈ Ico 0 r,
    HasSum (fun i ↦ coeff (i + 2) a * (Real.sqrt x : ℂ) ^ i) (f x) ∧
      Summable (fun i ↦ ‖coeff (i + 2) a‖ * (Real.sqrt x) ^ i)

namespace HasHalfPowerExpansion

/-- The leading two coefficients of the expansion are the value and first derivative
in the analytic square-root variable. -/
theorem of_analyticAt_sqrt_coefficients {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    ∃ a : ℂ⟦X⟧, ∃ r > 0, HasHalfPowerExpansion (fun x ↦ F (Real.sqrt x)) a r ∧
      coeff 2 a = F 0 ∧ coeff 3 a = deriv F 0 := by
  obtain ⟨p, R, hp⟩ := hF
  obtain ⟨s, hs, hsR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hs' : 0 < (s : ℝ) := ENNReal.coe_pos.mp hs
  let c (n : ℕ) := p n (fun _ ↦ 1)
  refine ⟨X ^ 2 * mk c, (s : ℝ) ^ 2, by positivity, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    rw [coeff_X_pow_mul', ite_eq_right (by omega)]
  · intro x hx
    let q : ℝ≥0 := ⟨Real.sqrt x, Real.sqrt_nonneg _⟩
    have hq : q < s := by
      change Real.sqrt x < (s : ℝ)
      apply (sq_lt_sq₀ (Real.sqrt_nonneg _) s.prop).mp
      rw [Real.sq_sqrt hx.1]
      exact hx.2
    have hqR : (q : ℝ≥0∞) < R := (ENNReal.coe_lt_coe.mpr hq).trans hsR
    have hy : (Real.sqrt x : ℂ) ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      change ENNReal.ofReal (q : ℝ) < R
      simpa only [ENNReal.ofReal_coe_nnreal] using hqR
    have hcoeff (n : ℕ) : coeff (n + 2) (X ^ 2 * mk c) = c n := by
      rw [coeff_X_pow_mul, coeff_mk]
    simp only [hcoeff]
    constructor
    · have he (n : ℕ) : p n (fun _ ↦ (Real.sqrt x : ℂ)) = c n * (Real.sqrt x : ℂ) ^ n := by
        simp [c, smul_eq_mul, mul_comm]
      simpa only [he, zero_add] using hp.hasSum hy
    · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        (p.summable_norm_mul_pow (r := q) (hqR.trans_le hp.r_le))
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Real.sqrt_nonneg x) _)
      simp [c]
  · change coeff (0 + 2) (X ^ 2 * mk c) = F 0
    rw [coeff_X_pow_mul, coeff_mk]
    exact hp.coeff_zero _
  · change coeff (1 + 2) (X ^ 2 * mk c) = deriv F 0
    rw [coeff_X_pow_mul, coeff_mk]
    exact hp.hasFPowerSeriesAt.deriv.symm

/-- Every analytic germ in the square-root variable gives an ordinary half-power expansion. -/
theorem of_analyticAt_sqrt {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    ∃ a : ℂ⟦X⟧, ∃ r > 0, HasHalfPowerExpansion (fun x ↦ F (Real.sqrt x)) a r := by
  obtain ⟨a, r, hr, ha, _, _⟩ := of_analyticAt_sqrt_coefficients hF
  exact ⟨a, r, hr, ha⟩

theorem mono_radius {f : ℝ → ℂ} {a : ℂ⟦X⟧} {r s : ℝ}
    (ha : HasHalfPowerExpansion f a r) (hs : s ≤ r) : HasHalfPowerExpansion f a s :=
  ⟨ha.1, fun x hx ↦ ha.2 x ⟨hx.1, hx.2.trans_le hs⟩⟩

theorem congr {f g : ℝ → ℂ} {a : ℂ⟦X⟧} {r : ℝ}
    (ha : HasHalfPowerExpansion f a r) (hg : EqOn f g (Ico 0 r)) : HasHalfPowerExpansion g a r :=
  ⟨ha.1, fun x hx ↦ ⟨hg hx ▸ (ha.2 x hx).1, (ha.2 x hx).2⟩⟩

theorem zero (r : ℝ) : HasHalfPowerExpansion (fun _ ↦ 0) 0 r := by
  refine ⟨fun i _ ↦ map_zero _, fun x _ ↦ ?_⟩
  simp only [map_zero, zero_mul, norm_zero]
  exact ⟨hasSum_zero, summable_zero⟩

theorem const (c : ℂ) (r : ℝ) : HasHalfPowerExpansion (fun _ ↦ c) (X ^ 2 * C c) r := by
  refine ⟨fun i hi ↦ by rw [coeff_X_pow_mul', ite_eq_right (by omega)], fun x _ ↦ ?_⟩
  have h (i : ℕ) : coeff i (C c) * (Real.sqrt x : ℂ) ^ i = if i = 0 then c else 0 := by
    by_cases hi : i = 0 <;> simp [coeff_C, hi]
  have hn (i : ℕ) : ‖coeff i (C c)‖ * (Real.sqrt x) ^ i = if i = 0 then ‖c‖ else 0 := by
    by_cases hi : i = 0 <;> simp [coeff_C, hi]
  simp only [coeff_X_pow_mul, h, hn]
  exact ⟨hasSum_ite_eq 0 c, (hasSum_ite_eq 0 ‖c‖).summable⟩

theorem add {f g : ℝ → ℂ} {a b : ℂ⟦X⟧} {r : ℝ}
    (ha : HasHalfPowerExpansion f a r) (hb : HasHalfPowerExpansion g b r) :
    HasHalfPowerExpansion (fun x ↦ f x + g x) (a + b) r := by
  refine ⟨fun i hi ↦ by rw [map_add, ha.1 i hi, hb.1 i hi, add_zero], fun x hx ↦ ?_⟩
  constructor
  · simpa only [map_add, add_mul] using (ha.2 x hx).1.add (hb.2 x hx).1
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
      ((ha.2 x hx).2.add (hb.2 x hx).2)
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg (Real.sqrt_nonneg _) _)

theorem finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a : ι → ℂ⟦X⟧} {r : ℝ}
    (h : ∀ i ∈ s, HasHalfPowerExpansion (f i) (a i) r) :
    HasHalfPowerExpansion (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, a i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero r
  | insert i s hi ih =>
    simpa only [sum_insert hi] using (h i (mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem const_mul {f : ℝ → ℂ} {a : ℂ⟦X⟧} {r : ℝ} (ha : HasHalfPowerExpansion f a r) (c : ℂ) :
    HasHalfPowerExpansion (fun x ↦ c * f x) (C c * a) r := by
  refine ⟨fun i hi ↦ by rw [coeff_C_mul, ha.1 i hi, mul_zero], fun x hx ↦ ?_⟩
  constructor
  · simpa only [coeff_C_mul, mul_assoc] using (ha.2 x hx).1.mul_left c
  · simpa only [coeff_C_mul, norm_mul, mul_assoc] using (ha.2 x hx).2.mul_left ‖c‖

/-- Multiplication by the ray variable is a shift by two indices in the expansion. -/
theorem mul_x {f : ℝ → ℂ} {a : ℂ⟦X⟧} {r : ℝ} (ha : HasHalfPowerExpansion f a r) :
    HasHalfPowerExpansion (fun x ↦ (x : ℂ) * f x) (X ^ 2 * a) r := by
  refine ⟨fun i hi ↦ by rw [coeff_X_pow_mul', ite_eq_right (by omega)], fun x hx ↦ ?_⟩
  let u (j : ℕ) := coeff j a * (Real.sqrt x : ℂ) ^ j
  have hsq : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx.1]
  have he (j : ℕ) : u (j + 2) = (x : ℂ) * (coeff (j + 2) a * (Real.sqrt x : ℂ) ^ j) := by
    dsimp only [u]
    rw [pow_add, hsq]
    ring
  have hhead : (∑ j ∈ range 2, u j) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    dsimp only [u]
    rw [ha.1 j (mem_range.mp hj), zero_mul]
  simp only [coeff_X_pow_mul]
  constructor
  · have htail : HasSum (fun j ↦ u (j + 2)) ((x : ℂ) * f x) := by
      simpa only [he] using (ha.2 x hx).1.mul_left (x : ℂ)
    simpa only [hhead, add_zero, u] using (hasSum_nat_add_iff (f := u) 2).mp htail
  · have htail : Summable (fun j ↦ ‖u (j + 2)‖) := by
      simpa only [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_assoc] using (ha.2 x hx).2.mul_left ‖(x : ℂ)‖
    have hsum := (summable_nat_add_iff (f := fun j ↦ ‖u j‖) 2).mp htail
    simpa only [u, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hsum

private theorem hasSum_antidiagonal {E : Type*} [NormedAddCommGroup E] {g : ℕ × ℕ → E} {v : E}
    (h : HasSum g v) : HasSum (fun n ↦ ∑ ij ∈ antidiagonal n, g ij) v := by
  let e : (Σ n : ℕ, antidiagonal n) ≃ ℕ × ℕ := HasAntidiagonal.sigmaAntidiagonalEquivProd
  refine HasSum.sigma ((e.hasSum_iff (f := g)).mpr h) fun n ↦ ?_
  change HasSum (fun ij : antidiagonal n ↦ g ij) (∑ ij ∈ antidiagonal n, g ij)
  rw [← sum_coe_sort (antidiagonal n) g]
  exact hasSum_fintype (fun ij : antidiagonal n ↦ g ij)

/-- Multiplying by a kernel with half-power series `A` acts by ordinary series
multiplication on the Laplace-index series of the other factor. The first factor
has an extra shift `X²` in `HasHalfPowerExpansion` because its indices begin at two. -/
theorem pointwise_mul {f g : ℝ → ℂ} {A B : ℂ⟦X⟧} {r : ℝ}
    (ha : HasHalfPowerExpansion f (X ^ 2 * A) r) (hb : HasHalfPowerExpansion g B r) :
    HasHalfPowerExpansion (fun x ↦ f x * g x) (A * B) r := by
  let b := mk fun j ↦ coeff (j + 2) B
  have hb' : B = X ^ 2 * b := by
    ext j
    rw [coeff_X_pow_mul']
    by_cases hj : 2 ≤ j
    · rw [ite_eq_left hj, show coeff (j - 2) b = coeff (j - 2 + 2) B from coeff_mk _ _,
        Nat.sub_add_cancel hj]
    · rw [ite_eq_right hj, hb.1 j (by omega)]
  rw [hb', mul_left_comm A]
  refine ⟨fun i hi ↦ by rw [coeff_X_pow_mul', ite_eq_right (by omega)], fun x hx ↦ ?_⟩
  let w : ℂ := Real.sqrt x
  have hwa (n : ℕ) : ‖w ^ n‖ = (Real.sqrt x) ^ n := by
    simp only [w, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have haSum : HasSum (fun i ↦ coeff i A * w ^ i) (f x) := by
    simpa only [coeff_X_pow_mul, w] using (ha.2 x hx).1
  have hbSum : HasSum (fun j ↦ coeff j b * w ^ j) (g x) := by
    simpa only [b, coeff_mk, w] using (hb.2 x hx).1
  have haNorm : Summable (fun i ↦ ‖coeff i A‖ * (Real.sqrt x) ^ i) := by
    simpa only [coeff_X_pow_mul] using (ha.2 x hx).2
  have hbNorm : Summable (fun j ↦ ‖coeff j b‖ * (Real.sqrt x) ^ j) := by
    simpa only [b, coeff_mk] using (hb.2 x hx).2
  let term (ij : ℕ × ℕ) := (coeff ij.1 A * w ^ ij.1) * (coeff ij.2 b * w ^ ij.2)
  have hterm : Summable (fun ij ↦ ‖term ij‖) := by
    simpa only [term, norm_mul, hwa] using summable_prod_of_summable_nonneg
      (a := fun i ↦ ‖coeff i A‖ * (Real.sqrt x) ^ i)
      (b := fun j ↦ ‖coeff j b‖ * (Real.sqrt x) ^ j) haNorm hbNorm
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))
  have hprod : HasSum term (f x * g x) :=
    HasSum.mul (f := fun i : ℕ ↦ coeff i A * w ^ i) (g := fun j : ℕ ↦ coeff j b * w ^ j)
      haSum hbSum hterm.of_norm
  have he (n : ℕ) : (∑ ij ∈ antidiagonal n, term ij) = coeff n (A * b) * w ^ n := by
    rw [coeff_mul, sum_mul]
    refine sum_congr rfl fun ij hij ↦ ?_
    rw [← mem_antidiagonal.mp hij, pow_add]
    dsimp only [term]
    ring
  constructor
  · simpa only [he, coeff_X_pow_mul, w] using hasSum_antidiagonal hprod
  · have hnorm : Summable (fun n ↦ ‖∑ ij ∈ antidiagonal n, term ij‖) :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sum_le _ _)
        (hasSum_antidiagonal hterm.hasSum).summable
    simpa only [he, norm_mul, hwa, coeff_X_pow_mul] using hnorm

theorem pointwise_pow {f : ℝ → ℂ} {A : ℂ⟦X⟧} {r : ℝ}
    (h : HasHalfPowerExpansion f (X ^ 2 * A) r) (n : ℕ) :
    HasHalfPowerExpansion (fun x ↦ f x ^ n) (X ^ 2 * A ^ n) r := by
  induction n with
  | zero => simpa only [pow_zero, map_one] using const 1 r
  | succ n ih =>
    have he : (fun x ↦ f x ^ (n + 1)) = fun x ↦ f x * f x ^ n := funext fun x ↦ pow_succ' (f x) n
    rw [he, pow_succ' A, ← mul_left_comm A (X ^ 2)]
    exact h.pointwise_mul (A := A) (B := X ^ 2 * A ^ n) ih

theorem comp_div {f : ℝ → ℂ} {A : ℂ⟦X⟧} {r d : ℝ}
    (h : HasHalfPowerExpansion f (X ^ 2 * A) r) (hd : 1 ≤ d) :
    HasHalfPowerExpansion (fun x ↦ f (x / d)) (X ^ 2 * rescale ((Real.sqrt d : ℂ)⁻¹) A) r := by
  have hd₀ : 0 ≤ d := (zero_le_one : (0 : ℝ) ≤ 1).trans hd
  refine ⟨fun i hi ↦ by rw [coeff_X_pow_mul', ite_eq_right (by omega)], fun x hx ↦ ?_⟩
  have hxd : x / d ∈ Ico 0 r := ⟨div_nonneg hx.1 hd₀, (div_le_self hx.1 hd).trans_lt hx.2⟩
  have hs := (h.2 (x / d) hxd).1
  have hn := (h.2 (x / d) hxd).2
  simp only [coeff_X_pow_mul, coeff_rescale]
  constructor
  · have he (i : ℕ) : coeff i A * (Real.sqrt (x / d) : ℂ) ^ i =
        ((Real.sqrt d : ℂ)⁻¹) ^ i * coeff i A * (Real.sqrt x : ℂ) ^ i := by
      rw [Real.sqrt_div hx.1, Complex.ofReal_div, div_pow, div_eq_mul_inv, inv_pow]
      ring
    simpa only [coeff_X_pow_mul, he] using hs
  · have he (i : ℕ) : ‖coeff i A‖ * (Real.sqrt (x / d)) ^ i =
        ‖((Real.sqrt d : ℂ)⁻¹) ^ i * coeff i A‖ * (Real.sqrt x) ^ i := by
      rw [Real.sqrt_div hx.1, div_pow, norm_mul, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv, inv_pow]
      ring
    simpa only [coeff_X_pow_mul, he] using hn

theorem rayConvolution {f g : ℝ → ℂ} {a b : ℂ⟦X⟧} {r : ℝ}
    (hf : HasHalfPowerExpansion f a r) (hg : HasHalfPowerExpansion g b r) :
    HasHalfPowerExpansion (AmericanPut.rayConvolution f g) (betaConvolution a b) r := by
  refine ⟨fun i hi ↦ coeff_betaConvolution_of_lt_four a b hf.1 hg.1 (by omega), fun x hx ↦ ?_⟩
  rcases hx.1.eq_or_lt with hzero | hpos
  · subst x
    rw [AmericanPut.rayConvolution_apply_of_nonpos _ _ le_rfl, Real.sqrt_zero]
    have hcoeff : coeff 2 (betaConvolution a b) = 0 :=
      coeff_betaConvolution_of_lt_four a b hf.1 hg.1 (by decide)
    constructor
    · convert hasSum_zero (α := ℂ) (β := ℕ) using 1
      funext i
      cases i <;> simp [hcoeff]
    · convert summable_zero (α := ℝ) (β := ℕ) using 1
      funext i
      cases i <;> simp [hcoeff]
  · have hconv := betaConvolution_evaluates a b hpos hf.1 hg.1 (hf.2 x hx).2 (hg.2 x hx).2
    refine ⟨?_, hconv.2⟩
    have heq : AmericanPut.rayConvolution f g x =
        ∫ y in 0..x, (∑' i, coeff (i + 2) a * (Real.sqrt y : ℂ) ^ i) *
          (∑' j, coeff (j + 2) b * (Real.sqrt (x - y) : ℂ) ^ j) := by
      simp only [AmericanPut.rayConvolution, posConvolution, indicator_of_mem (Set.mem_Ioi.mpr hpos),
        ContinuousLinearMap.mul_apply']
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hpos.le] at hy
      have hy₀ : y ∈ Ico 0 r := ⟨hy.1, hy.2.trans_lt hx.2⟩
      have hxy₀ : x - y ∈ Ico 0 r := ⟨sub_nonneg.mpr hy.2, (sub_le_self _ hy.1).trans_lt hx.2⟩
      rw [(hf.2 y hy₀).1.tsum_eq, (hg.2 (x - y) hxy₀).1.tsum_eq]
    exact heq ▸ hconv.1

theorem eq_zero {f : ℝ → ℂ} {a : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (ha : HasHalfPowerExpansion f a r) (h : ∀ x ∈ Ioo 0 r, f x = 0) : a = 0 := by
  let c (n : ℕ) := coeff (n + 2) a
  let p := FormalMultilinearSeries.ofScalars ℂ c
  let R : ℝ≥0 := ⟨Real.sqrt r / 2, by positivity⟩
  have hR : 0 < (R : ℝ) := div_pos (Real.sqrt_pos.mpr hr) zero_lt_two
  have hRlt : (R : ℝ) < Real.sqrt r := div_lt_self (Real.sqrt_pos.mpr hr) one_lt_two
  have hRsq : (R : ℝ) ^ 2 ∈ Ico 0 r := ⟨sq_nonneg _,
    ((sq_lt_sq₀ R.prop (Real.sqrt_nonneg _)).mpr hRlt).trans_eq (Real.sq_sqrt hr.le)⟩
  have hs : (R : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_summable_norm ?_
    have hsum := (ha.2 ((R : ℝ) ^ 2) hRsq).2
    rw [Real.sqrt_sq hR.le] at hsum
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, c] using hsum
  have hG := (p.hasFPowerSeriesOnBall (ENNReal.coe_pos.mpr (show 0 < R from hR) |>.trans_le hs)).hasFPowerSeriesAt
  have hp : p = 0 := by
    by_contra hne
    obtain ⟨d, hd, hpunctured⟩ := Metric.mem_nhdsWithin_iff.mp (hG.locally_ne_zero hne)
    let y := min (d / 2) (R : ℝ)
    have hy : 0 < y := lt_min (div_pos hd zero_lt_two) hR
    have hyd : y < d := (min_le_left _ _).trans_lt (div_lt_self hd one_lt_two)
    have hyR : y ≤ (R : ℝ) := min_le_right _ _
    have hysq : y ^ 2 ∈ Ioo 0 r := ⟨by positivity,
      ((pow_le_pow_left₀ hy.le hyR 2).trans_lt hRsq.2)⟩
    have hyB : (y : ℂ) ∈ Metric.ball (0 : ℂ) d := by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hy.le] using hyd
    have hynz : (y : ℂ) ∈ ({0} : Set ℂ)ᶜ := by simpa using hy.ne'
    have hh := (ha.2 (y ^ 2) ⟨hysq.1.le, hysq.2⟩).1.tsum_eq
    have hy_sum : p.sum (y : ℂ) = 0 := by
      change FormalMultilinearSeries.ofScalarsSum c (y : ℂ) = 0
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      simpa only [Real.sqrt_sq hy.le, ← smul_eq_mul, c, h _ hysq] using hh
    exact hpunctured ⟨hyB, hynz⟩ hy_sum
  have hz (n : ℕ) : c n = 0 := by
    have he := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q n (fun _ ↦ 1)) hp
    simpa [p, FormalMultilinearSeries.ofScalars_apply_eq] using he
  ext n
  rw [map_zero]
  by_cases hn : n < 2
  · exact ha.1 n hn
  · simpa only [c, Nat.sub_add_cancel (le_of_not_gt hn)] using hz (n - 2)

theorem eq_series_of_eqOn {f g : ℝ → ℂ} {a b : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (ha : HasHalfPowerExpansion f a r) (hb : HasHalfPowerExpansion g b r) (he : EqOn f g (Ioo 0 r)) :
    a = b := by
  have hh : a + C (-1) * b = 0 := (ha.add (hb.const_mul (-1))).eq_zero hr fun x hx ↦ by
    rw [he hx, neg_one_mul, add_neg_cancel]
  simpa only [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] using hh

end HasHalfPowerExpansion

end AmericanPut.Formal
