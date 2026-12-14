import AmericanPut.Arithmetic.RadicalField
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Recovering a prime radical from the price coefficients

The first two coefficients at the quarter index recover both trigonometric
values. The double-angle formulas transfer these values to the target index.
Using both coefficients lets the argument apply at a zero of the sine.
-/

namespace AmericanPut.Arithmetic

open Finset IntermediateField

/-- The positive amplitudes of the leading terms of the iterated jumps. -/
noncomputable def priceAmplitude (n : ℕ) : ℝ :=
  match n with
  | 0 => 1
  | k + 1 => (∑ ij ∈ Finset.antidiagonal k, if _h : ij ∈ Finset.antidiagonal k then
      priceAmplitude ij.1 * priceAmplitude ij.2 else 0) / Real.sqrt (k + 1 : ℕ)
termination_by n
decreasing_by
  · exact Finset.Nat.antidiagonal.fst_lt _h
  · exact Finset.Nat.antidiagonal.snd_lt _h

@[simp] theorem priceAmplitude_zero : priceAmplitude 0 = 1 := by rw [priceAmplitude]

theorem priceAmplitude_succ (k : ℕ) :
    priceAmplitude (k + 1) =
      (∑ ij ∈ Finset.antidiagonal k, priceAmplitude ij.1 * priceAmplitude ij.2) /
        Real.sqrt (k + 1 : ℕ) := by
  rw [priceAmplitude]
  congr 1
  apply sum_congr rfl
  intro ij hij
  rw [dite_eq_left hij]

theorem priceAmplitude_pos (n : ℕ) : 0 < priceAmplitude n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · simp
    rw [priceAmplitude_succ]
    apply div_pos _ (Real.sqrt_pos.2 (by positivity))
    have hh (ij : ℕ × ℕ) (hij : ij ∈ Finset.antidiagonal k) :
        0 < priceAmplitude ij.1 * priceAmplitude ij.2 :=
      mul_pos (ih _ (Finset.Nat.antidiagonal.fst_lt hij)) (ih _ (Finset.Nat.antidiagonal.snd_lt hij))
    exact Finset.sum_pos (fun ij hij ↦ hh ij hij) ⟨(0,k), by simp⟩

theorem ofReal_priceAmplitude_succ (k : ℕ) :
    (priceAmplitude (k + 1) : ℂ) =
      (∑ ij ∈ Finset.antidiagonal k, (priceAmplitude ij.1 : ℂ) * (priceAmplitude ij.2 : ℂ)) /
        natSqrt (k + 1) := by
  rw [priceAmplitude_succ]
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul, natSqrt]

theorem priceAmplitude_mem {F : IntermediateField ℚ ℂ} {n : ℕ}
    (hsqrt : ∀ m ≤ n, natSqrt m ∈ F) : (priceAmplitude n : ℂ) ∈ F := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · simp
    rw [ofReal_priceAmplitude_succ]
    apply F.div_mem _ (hsqrt _ le_rfl)
    exact sum_mem fun ij hij ↦ F.mul_mem
      (ih _ (Finset.Nat.antidiagonal.fst_lt hij) fun m hm ↦
        hsqrt m (hm.trans (Finset.Nat.antidiagonal.fst_lt hij).le))
      (ih _ (Finset.Nat.antidiagonal.snd_lt hij) fun m hm ↦
        hsqrt m (hm.trans (Finset.Nat.antidiagonal.snd_lt hij).le))

/-- The actual leading coefficient at shift `n` when the leading constant is `c`. -/
noncomputable def priceLeadingCoefficient (c : ℂ) (n : ℕ) : ℂ :=
  Complex.I ^ n * c ^ (n + 1) * priceAmplitude n

theorem priceLeadingCoefficient_ne_zero {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    priceLeadingCoefficient c n ≠ 0 := by
  unfold priceLeadingCoefficient
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ hc))
    (Complex.ofReal_ne_zero.mpr (priceAmplitude_pos n).ne')

/-- The value at an integer of the entire multiplier from the price transform. -/
noncomputable def priceMultiplier (d : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then d else Real.sin (d * Real.sqrt n) / Real.sqrt n

/-- The derivative at a positive integer of the entire multiplier. -/
noncomputable def priceMultiplierSlope (d : ℝ) (n : ℕ) : ℂ :=
  ((d : ℂ) * (Real.cos (d * Real.sqrt n) : ℂ) - priceMultiplier d n) / (2 * n)

private theorem priceMultiplier_mul_sqrt (d : ℝ) {n : ℕ} (hn : 0 < n) :
    priceMultiplier d n * natSqrt n = (Real.sin (d * Real.sqrt n) : ℂ) := by
  rw [priceMultiplier, ite_eq_right hn.ne', natSqrt]
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne')

private theorem mul_priceMultiplierSlope (d : ℝ) {n : ℕ} (hn : 0 < n) :
    (2 * (n : ℂ)) * priceMultiplierSlope d n =
      (d : ℂ) * (Real.cos (d * Real.sqrt n) : ℂ) - priceMultiplier d n := by
  rw [priceMultiplierSlope, mul_div_cancel₀]
  exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn.ne')

private theorem priceMultiplierSlope_ne_zero {d : ℝ} (hd : d ≠ 0)
    {n : ℕ} (hn : 0 < n) (hg : priceMultiplier d n = 0) :
    priceMultiplierSlope d n ≠ 0 := by
  have hsin := priceMultiplier_mul_sqrt d hn
  rw [hg, zero_mul] at hsin
  have hs : Real.sin (d * Real.sqrt n) = 0 := Complex.ofReal_eq_zero.mp hsin.symm
  have hc : Real.cos (d * Real.sqrt n) ≠ 0 := by
    intro h
    have := Real.sin_sq_add_cos_sq (d * Real.sqrt n)
    norm_num [hs, h] at this
  intro h
  have heq := mul_priceMultiplierSlope d hn
  rw [h, hg, mul_zero, sub_zero] at heq
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) (Complex.ofReal_ne_zero.mpr hc) heq.symm

private theorem priceMultiplier_mem_at_four_mul {F : IntermediateField ℚ ℂ}
    {d : ℝ} (hd : d ≠ 0) (hdF : (d : ℂ) ∈ F) {m : ℕ} (hm : 0 < m)
    (hsqrt : natSqrt m ∈ F) (hg : priceMultiplier d m ∈ F) (hg' : priceMultiplierSlope d m ∈ F) :
    priceMultiplier d (4 * m) ∈ F ∧ priceMultiplierSlope d (4 * m) ∈ F := by
  have hs : (Real.sin (d * Real.sqrt m) : ℂ) ∈ F :=
    priceMultiplier_mul_sqrt d hm ▸ F.mul_mem hg hsqrt
  have hc : (Real.cos (d * Real.sqrt m) : ℂ) ∈ F := by
    have heq := mul_priceMultiplierSlope d hm
    have heq' : (d : ℂ) * (Real.cos (d * Real.sqrt m) : ℂ) =
        priceMultiplier d m + (2 * (m : ℂ)) * priceMultiplierSlope d m := by
      linear_combination -heq
    have hmem := F.add_mem hg (F.mul_mem (F.mul_mem (ofNat_mem F 2) (_root_.natCast_mem F m)) hg')
    rw [← heq'] at hmem
    have hdiv := F.div_mem hmem hdF
    rwa [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hd)] at hdiv
  have hn : 0 < 4 * m := by omega
  have hsqrt' : Real.sqrt (↑(4 * m) : ℝ) = 2 * Real.sqrt m := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (show 0 ≤ (4 : ℝ) by norm_num),
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num : 0 ≤ (2 : ℝ))).2 (by norm_num)]
  have harg : d * Real.sqrt (↑(4 * m) : ℝ) = 2 * (d * Real.sqrt m) := by rw [hsqrt']; ring
  have hs' : (Real.sin (d * Real.sqrt (↑(4 * m) : ℝ)) : ℂ) ∈ F := by
    rw [harg, Real.sin_two_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact F.mul_mem (F.mul_mem (ofNat_mem F 2) hs) hc
  have hc' : (Real.cos (d * Real.sqrt (↑(4 * m) : ℝ)) : ℂ) ∈ F := by
    rw [harg, Real.cos_two_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    exact F.sub_mem (F.mul_mem (ofNat_mem F 2) (_root_.pow_mem hc 2)) F.one_mem
  have hg₄ : priceMultiplier d (4 * m) ∈ F := by
    rw [priceMultiplier, ite_eq_right hn.ne']
    have hroot : (Real.sqrt (↑(4 * m) : ℝ) : ℂ) ∈ F := by
      simpa only [hsqrt', Complex.ofReal_mul, Complex.ofReal_ofNat, natSqrt] using
        F.mul_mem (ofNat_mem F 2) hsqrt
    exact F.div_mem hs' hroot
  exact ⟨hg₄, F.div_mem (F.sub_mem (F.mul_mem hdF hc') hg₄)
    (F.mul_mem (ofNat_mem F 2) (_root_.natCast_mem F _))⟩

/-- Recover `√p` for each of the primes selected by the double-angle argument.
The two coefficient identities are supplied by the formal Laplace calculation. -/
theorem price_prime_sqrt_mem {F : IntermediateField ℚ ℂ} {c : ℂ} {d : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hcF : c ∈ F) (hdF : (d : ℂ) ∈ F) (hiF : Complex.I ∈ F)
    (next : ℕ → ℂ)
    (hnext : ∀ n, next n ∈ radicalField F (n + 1))
    (hcoeff : ∀ n > 0, priceMultiplier d n * priceLeadingCoefficient c n ∈ F)
    (hcoeff₂ : ∀ n > 0, priceMultiplier d n * next n +
      (3 * (n + 1) / 2 : ℂ) * priceMultiplierSlope d n * priceLeadingCoefficient c n ∈ F)
    {p : ℕ} (hp : p % 4 = 3) : natSqrt p ∈ radicalField F p := by
  let E := radicalField F p
  let m := (p + 1) / 4
  have hp₀ : 0 < p := by omega
  have hm₀ : 0 < m := by dsimp [m]; omega
  have hm : m < p := by dsimp [m]; omega
  have hn : 4 * m = p + 1 := by dsimp [m]; omega
  have hFE : F ≤ E := le_radicalField F p
  have hmem (n : ℕ) (hn : n < p) : (priceAmplitude n : ℂ) ∈ E :=
    priceAmplitude_mem fun _ hj ↦ natSqrt_mem_radicalField F (hj.trans_lt hn)
  have hαm : priceLeadingCoefficient c m ∈ E :=
    E.mul_mem (E.mul_mem (_root_.pow_mem (hFE hiF) m) (_root_.pow_mem (hFE hcF) (m + 1))) (hmem m hm)
  have hβm : next m ∈ E :=
    radicalField_le hFE (fun _ h ↦ natSqrt_mem_radicalField F (by omega)) (hnext m)
  have hg : priceMultiplier d m ∈ E := by
    have hh := E.div_mem (hFE (hcoeff m hm₀)) hαm
    rwa [mul_div_cancel_right₀ _ (priceLeadingCoefficient_ne_zero hc m)] at hh
  have hscale (n : ℕ) : (3 * (n + 1) / 2 : ℂ) ∈ E :=
    E.div_mem (E.mul_mem (ofNat_mem E 3) (E.add_mem (_root_.natCast_mem E n) E.one_mem))
      (ofNat_mem E 2)
  have hscale_ne (n : ℕ) : (3 * (n + 1) / 2 : ℂ) ≠ 0 := by
    have hh : (↑(n + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_add, Nat.cast_one] at hh
    exact div_ne_zero (mul_ne_zero (by norm_num) hh) (by norm_num)
  have hg' : priceMultiplierSlope d m ∈ E := by
    have hh := E.sub_mem (hFE (hcoeff₂ m hm₀)) (E.mul_mem hg hβm)
    rw [add_sub_cancel_left] at hh
    have hh' := E.div_mem (E.div_mem hh hαm) (hscale m)
    rwa [mul_div_cancel_right₀ _ (priceLeadingCoefficient_ne_zero hc m),
      mul_comm (3 * (m + 1) / 2 : ℂ), mul_div_cancel_right₀ _ (hscale_ne m)] at hh'
  obtain ⟨hgn, hgn'⟩ := priceMultiplier_mem_at_four_mul hd (hFE hdF) hm₀
    (natSqrt_mem_radicalField F hm) hg hg'
  rw [hn] at hgn hgn'
  have hα : priceLeadingCoefficient c (p + 1) ∈ E := by
    by_cases hg₀ : priceMultiplier d (p + 1) = 0
    · have hh := hFE (hcoeff₂ (p + 1) (by omega))
      rw [hg₀, zero_mul, zero_add] at hh
      have hh' := E.div_mem hh (E.mul_mem (hscale (p + 1)) hgn')
      rwa [mul_comm _ (priceLeadingCoefficient c (p + 1)),
        mul_div_cancel_right₀ _ (mul_ne_zero (hscale_ne (p + 1))
          (priceMultiplierSlope_ne_zero hd (by omega) hg₀))] at hh'
    · have hh := E.div_mem (hFE (hcoeff (p + 1) (by omega))) hgn
      rwa [mul_comm, mul_div_cancel_right₀ _ hg₀] at hh
  have hap₁ : (priceAmplitude (p + 1) : ℂ) ∈ E := by
    unfold priceLeadingCoefficient at hα
    have hh := E.div_mem hα
      (E.mul_mem (_root_.pow_mem (hFE hiF) (p + 1)) (_root_.pow_mem (hFE hcF) (p + 1 + 1)))
    rwa [mul_comm _ (priceAmplitude (p + 1) : ℂ),
      mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
        (pow_ne_zero _ hc))] at hh
  have hs : natSqrt (p + 1) ∈ E := by
    rw [← hn, natSqrt_mul, show natSqrt 4 = 2 by
      have heq : Real.sqrt 4 = 2 :=
        (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
      simpa only [natSqrt, Nat.cast_ofNat, Complex.ofReal_ofNat] using congrArg Complex.ofReal heq]
    exact E.mul_mem (ofNat_mem E 2) (natSqrt_mem_radicalField F hm)
  have hsum : (∑ ij ∈ Finset.antidiagonal p,
      (priceAmplitude ij.1 : ℂ) * (priceAmplitude ij.2 : ℂ)) ∈ E := by
    rw [ofReal_priceAmplitude_succ] at hap₁
    have hh := E.mul_mem hap₁ hs
    have hne : natSqrt (p + 1) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast Nat.succ_pos p)).ne'
    rwa [div_mul_cancel₀ _ hne] at hh
  have hap : (priceAmplitude p : ℂ) ∈ E := by
    have heq : p = p - 2 + 2 := by omega
    have hsplit : (∑ ij ∈ Finset.antidiagonal p,
        (priceAmplitude ij.1 : ℂ) * (priceAmplitude ij.2 : ℂ)) =
        (priceAmplitude 0 : ℂ) * (priceAmplitude p : ℂ) +
          ((priceAmplitude p : ℂ) * (priceAmplitude 0 : ℂ) +
            ∑ ij ∈ Finset.antidiagonal (p - 2),
              (priceAmplitude (ij.1 + 1) : ℂ) * (priceAmplitude (ij.2 + 1) : ℂ)) := by
      conv_lhs => rw [heq, Finset.Nat.antidiagonal_succ_succ', sum_cons, sum_cons, sum_map]
      simp only [← heq]
      rfl
    rw [hsplit] at hsum
    have hrest : (∑ ij ∈ Finset.antidiagonal (p - 2),
        (priceAmplitude (ij.1 + 1) : ℂ) * (priceAmplitude (ij.2 + 1) : ℂ)) ∈ E := by
      exact sum_mem fun ij hij ↦ E.mul_mem
        (hmem _ (by have := Finset.mem_antidiagonal.mp hij; omega))
        (hmem _ (by have := Finset.mem_antidiagonal.mp hij; omega))
    rw [priceAmplitude_zero, Complex.ofReal_one, one_mul, mul_one] at hsum
    have hh := E.sub_mem hsum hrest
    rw [← add_assoc, add_sub_cancel_right, ← two_mul] at hh
    have hh' := E.div_mem hh (ofNat_mem E 2 : (2 : ℂ) ∈ E)
    rwa [mul_comm, mul_div_cancel_right₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at hh'
  have hsum₀ : (∑ ij ∈ Finset.antidiagonal (p - 1),
      (priceAmplitude ij.1 : ℂ) * (priceAmplitude ij.2 : ℂ)) ∈ E :=
    sum_mem fun ij hij ↦ E.mul_mem
      (hmem _ (by have := Finset.mem_antidiagonal.mp hij; omega))
      (hmem _ (by have := Finset.mem_antidiagonal.mp hij; omega))
  have heq := ofReal_priceAmplitude_succ (p - 1)
  have hp_eq : p - 1 + 1 = p := by omega
  rw [hp_eq] at heq
  have hne : natSqrt p ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  rw [← (eq_div_iff hne).mp heq] at hsum₀
  have hh := E.div_mem hsum₀ hap
  rwa [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (priceAmplitude_pos p).ne')] at hh

end AmericanPut.Arithmetic
