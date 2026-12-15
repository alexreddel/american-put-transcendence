import AmericanPut.Analysis.BankTransfer
import AmericanPut.Analysis.TruncatedQuadrantContinuation
import AmericanPut.Formal.PriceQuadratic

/-!
# Iterating the first jump of a continued price trace

A family records the upper and lower continuations of each normalized
iterated jump. Its first-jump formula encodes the factorial normalization.
The convolution rule follows by keeping only shifts zero and one.
-/

open Finset MeasureTheory Set
open scoped ComplexConjugate Interval

namespace AmericanPut

private theorem jumpOperator_eq_quadratic_before_two {C : ℕ → ℝ → ℂ}
    (hC : ∀ y, C 0 y = 0) (D : ℝ → ℂ)
    {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    jumpOperator C D (x + 1) = C 1 (x + 1) * rayConvolution D D x := by
  have hlt : (1 : ℝ) < x + 1 := by linarith
  rw [jumpOperator, integerShiftSum_eq_sum (N := 2) (by norm_num; linarith)]
  simp [sum_range_succ, integerShift, hlt, rayConvolutionPower, hC]

/-- Before the second shift, only the quadratic coefficient of each delayed
kernel enters the difference of the two bank identities. -/
theorem first_boundary_jump_from_kernels {Cplus Cminus : ℕ → ℝ → ℂ}
    (hCplus : ∀ y, Cplus 0 y = 0) (hCminus : ∀ y, Cminus 0 y = 0)
    {Yplus Yminus D : ℝ → ℂ}
    (hY : EqOn Yplus Yminus (Iio (1 : ℝ))) (hY₀ : ∀ x ≤ 0, Yminus x = 0)
    (hD₀ : ∀ x ≤ 0, D x = 0)
    (hplus : ∀ x > 0, D x = Yplus x + jumpOperator Cplus D x)
    (hminus : ∀ x > 0, D x = Yminus x + jumpOperator Cminus D x)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Yminus (x + 1) - Yplus (x + 1) =
      (Cplus 1 (x + 1) - Cminus 1 (x + 1)) * rayConvolution Yplus Yplus x := by
  have hEq : EqOn D Yplus (Iic x) := by
    intro y hy
    by_cases h : 0 < y
    · rw [hplus y h, jumpOperator_eq_zero_of_le_one hCplus ((mem_Iic.mp hy).trans hx.2.le),
        add_zero]
    · rw [hD₀ y (le_of_not_gt h), hY (show y < 1 by linarith), hY₀ y (le_of_not_gt h)]
  have hp := hplus (x + 1) (by linarith [hx.1])
  have hm := hminus (x + 1) (by linarith [hx.1])
  rw [jumpOperator_eq_quadratic_before_two hCplus D hx.1 hx.2,
    rayConvolution_congr_at hEq hEq] at hp
  rw [jumpOperator_eq_quadratic_before_two hCminus D hx.1 hx.2,
    rayConvolution_congr_at hEq hEq] at hm
  linear_combination hp - hm

/-- On the first unit after the initial cut, the trace difference is precisely
the quadratic term in the difference of the zero-dividend bank identities. -/
theorem first_boundary_jump_from_bank_identities (ρ : ℂ) {Yplus Yminus D : ℝ → ℂ}
    (hY : EqOn Yplus Yminus (Iio (1 : ℝ))) (hY₀ : ∀ x ≤ 0, Yminus x = 0)
    (hD₀ : ∀ x ≤ 0, D x = 0)
    (hplus : ∀ x > 0, D x = Yplus x + jumpOperator (bankKernel ρ Complex.I) D x)
    (hminus : ∀ x > 0, D x = Yminus x + jumpOperator (bankKernel ρ (-Complex.I)) D x)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Yminus (x + 1) - Yplus (x + 1) =
      Complex.I * (Real.sqrt (x + 1) : ℂ) * rayConvolution Yplus Yplus x := by
  rw [first_boundary_jump_from_kernels (bankKernel_zero _ _) (bankKernel_zero _ _)
    hY hY₀ hD₀ hplus hminus hx]
  congr 1
  simp only [bankKernel, Nat.one_ne_zero, ite_false, gapTaylorWeight]
  norm_num
  ring

/-- The two actual traces of a continuation across the first singularity. -/
structure PriceTracePair (radius : ℝ := 1) where
  upper : ℝ → ℂ
  lower : ℝ → ℂ
  upper_continuous : Continuous upper
  lower_continuous : Continuous lower
  upper_quad : HasTruncatedQuadrantContinuation (1 + radius) upper
  lower_quad : HasTruncatedQuadrantContinuation (1 + radius) (fun x ↦ conj (lower x))
  upper_zero : ∀ x ≤ 0, upper x = 0
  lower_zero : ∀ x ≤ 0, lower x = 0
  agree : EqOn upper lower (Iic 1)

namespace PriceTracePair

variable {radius : ℝ}

noncomputable def convolve (P Q : PriceTracePair radius) : PriceTracePair radius where
  upper := rayConvolution P.upper Q.upper
  lower := rayConvolution P.lower Q.lower
  upper_continuous := continuous_rayConvolution P.upper_continuous Q.upper_continuous
  lower_continuous := continuous_rayConvolution P.lower_continuous Q.lower_continuous
  upper_quad := P.upper_quad.rayConvolution Q.upper_quad
  lower_quad := by
    simp_rw [conj_rayConvolution]
    exact P.lower_quad.rayConvolution Q.lower_quad
  upper_zero _ hx := rayConvolution_apply_of_nonpos _ _ hx
  lower_zero _ hx := rayConvolution_apply_of_nonpos _ _ hx
  agree x hx := rayConvolution_congr_at
    (P.agree.mono (Iic_subset_Iic.mpr hx)) (Q.agree.mono (Iic_subset_Iic.mpr hx))

noncomputable def sum {ι : Type*} (s : Finset ι) (A : ι → PriceTracePair radius) : PriceTracePair radius where
  upper x := ∑ i ∈ s, (A i).upper x
  lower x := ∑ i ∈ s, (A i).lower x
  upper_continuous := continuous_finsetSum _ fun i _ ↦ (A i).upper_continuous
  lower_continuous := continuous_finsetSum _ fun i _ ↦ (A i).lower_continuous
  upper_quad := HasTruncatedQuadrantContinuation.finset_sum _ fun i _ ↦ (A i).upper_quad
  lower_quad := by
    simp only [map_sum]
    exact HasTruncatedQuadrantContinuation.finset_sum _ fun i _ ↦ (A i).lower_quad
  upper_zero x hx := sum_eq_zero fun i _ ↦ (A i).upper_zero x hx
  lower_zero x hx := sum_eq_zero fun i _ ↦ (A i).lower_zero x hx
  agree x hx := sum_congr rfl fun i _ ↦ (A i).agree hx

/-- Multiplication by a single holomorphic multiplier on both traces. -/
noncomputable def mul (P : PriceTracePair radius) (a : ℝ → ℂ)
    (ha : Continuous a) (haQ : HasQuadrantContinuation a)
    (haQc : HasQuadrantContinuation (fun x ↦ conj (a x))) : PriceTracePair radius where
  upper x := a x * P.upper x
  lower x := a x * P.lower x
  upper_continuous := ha.mul P.upper_continuous
  lower_continuous := ha.mul P.lower_continuous
  upper_quad := (haQ.truncate (1 + radius)).mul P.upper_quad
  lower_quad := by
    simp only [map_mul]
    exact (haQc.truncate (1 + radius)).mul P.lower_quad
  upper_zero x hx := by rw [P.upper_zero x hx, mul_zero]
  lower_zero x hx := by rw [P.lower_zero x hx, mul_zero]
  agree x hx := congrArg (a x * ·) (P.agree hx)

/-- Vanishing on the upper trace carries to the lower trace on the truncated ray. -/
theorem lower_eq_zero_of_upper_eq_zero (P : PriceTracePair radius) (hradius : 0 < radius)
    (h : ∀ x ∈ Ioo (0 : ℝ) (1 + radius), P.upper x = 0) :
    ∀ x ∈ Ioo (0 : ℝ) (1 + radius), P.lower x = 0 := by
  have h' := P.lower_quad.eq_zero_of_zero_interval zero_lt_one (fun x hx ↦ by
    rw [← P.agree (mem_Iic.mpr hx.2.le), h x ⟨hx.1, by linarith [hx.2]⟩, map_zero])
  intro x hx
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp (h' x hx.1 hx.2)

end PriceTracePair

private theorem rayConvolution_const_mul_left (a : ℂ) (f g : ℝ → ℂ) (x : ℝ) :
    rayConvolution (fun y ↦ a * f y) g x = a * rayConvolution f g x := by
  by_cases hx : 0 < x
  · simp [rayConvolution, posConvolution, hx, mul_assoc, intervalIntegral.integral_const_mul]
  · simp [le_of_not_gt hx]

private theorem rayConvolution_const_mul_right (a : ℂ) (f g : ℝ → ℂ) (x : ℝ) :
    rayConvolution f (fun y ↦ a * g y) x = a * rayConvolution f g x := by
  by_cases hx : 0 < x
  · simp [rayConvolution, posConvolution, hx, mul_left_comm, intervalIntegral.integral_const_mul]
  · simp [le_of_not_gt hx]

variable {radius : ℝ}

/-- The first jump is a derivation for convolution. -/
theorem PriceTracePair.jump_convolve (P Q : PriceTracePair radius) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (hP : ∀ x ∈ Ioo (0 : ℝ) (min radius 1), P.lower (x + 1) - P.upper (x + 1) = f x)
    (hQ : ∀ x ∈ Ioo (0 : ℝ) (min radius 1), Q.lower (x + 1) - Q.upper (x + 1) = g x)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (min radius 1)) :
    (P.convolve Q).lower (x + 1) - (P.convolve Q).upper (x + 1) =
      rayConvolution f Q.upper x + rayConvolution P.upper g x := by
  let A (n : ℕ) : ℝ → ℂ := if n = 0 then P.upper else if n = 1 then f else 0
  let B (n : ℕ) : ℝ → ℂ := if n = 0 then Q.upper else if n = 1 then g else 0
  have hlocal (T : PriceTracePair radius) (v : ℝ → ℂ)
      (hT : ∀ y ∈ Ioo (0 : ℝ) (min radius 1), T.lower (y + 1) - T.upper (y + 1) = v y) :
      EqOn T.lower (integerShiftSum (fun n ↦ if n = 0 then T.upper else if n = 1 then v else 0))
        (Iic (x + 1)) := by
    intro y hy
    rw [integerShiftSum_eq_sum (N := 2) (by
      have := mem_Iic.mp hy
      norm_num
      linarith [hx.2.trans_le (min_le_right radius 1)]), sum_range_succ, sum_range_one]
    by_cases hy₁ : 1 < y
    · have hh := hT (y - 1) (by
        have := mem_Iic.mp hy
        exact ⟨by linarith, by linarith [hx.2]⟩)
      rw [sub_add_cancel] at hh
      simp only [integerShift, Nat.cast_zero, Nat.cast_one, ite_eq_left (zero_lt_one.trans hy₁),
        ite_eq_left hy₁, sub_zero, ite_true, Nat.one_ne_zero, ite_false]
      linear_combination hh
    · have h := T.agree (mem_Iic.mpr (le_of_not_gt hy₁))
      by_cases hy₀ : 0 < y
      · simpa only [integerShift, Nat.cast_zero, Nat.cast_one, ite_eq_left hy₀,
          ite_eq_right hy₁, sub_zero, ite_true, add_zero] using h.symm
      · simp [integerShift, hy₀, hy₁, T.lower_zero y (le_of_not_gt hy₀)]
  have hA : EqOn P.lower (integerShiftSum A) (Iic (x + 1)) := hlocal P f hP
  have hB : EqOn Q.lower (integerShiftSum B) (Iic (x + 1)) := hlocal Q g hQ
  have hAc (n : ℕ) : Continuous (A n) := by unfold A; split_ifs; exacts [P.upper_continuous, hf, continuous_const]
  have hBc (n : ℕ) : Continuous (B n) := by unfold B; split_ifs; exacts [Q.upper_continuous, hg, continuous_const]
  have hA₀ (n : ℕ) : A n 0 = 0 := by unfold A; split_ifs <;> simp [P.upper_zero 0 le_rfl, hf₀]
  have hB₀ (n : ℕ) : B n 0 = 0 := by unfold B; split_ifs <;> simp [Q.upper_zero 0 le_rfl, hg₀]
  change rayConvolution P.lower Q.lower (x + 1) - _ = _
  rw [rayConvolution_congr_at hA hB, rayConvolution_integerShiftSum hAc hBc hA₀ hB₀,
    integerShiftSum_eq_sum (N := 2) (by norm_num; linarith [hx.2.trans_le (min_le_right radius 1)]), sum_range_succ, sum_range_one]
  simp [shiftConvolution, Finset.Nat.antidiagonal_succ, integerShift, A, B, PriceTracePair.convolve,
    show (1 : ℝ) < x + 1 from (by linarith [hx.1]), show (0 : ℝ) < x + 1 from (by linarith [hx.1]) ]
  exact add_comm _ _

/-- A family encoding the normalized powers of the first-jump derivation. -/
structure PriceJumpFamily (radius : ℝ := 1) where
  trace : ℕ → PriceTracePair radius
  jump (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (min radius 1)) :
    (trace n).lower (x + 1) - (trace n).upper (x + 1) = ((n : ℂ) + 1) * (trace (n + 1)).upper x

namespace PriceJumpFamily

theorem upper_eq_zero (F : PriceJumpFamily radius) (hradius : 0 < radius) {r : ℝ} (hr : 0 < r)
    (h₀ : ∀ x ∈ Ioo (0 : ℝ) r, (F.trace 0).upper x = 0) :
    ∀ n x, x ∈ Ioo (0 : ℝ) (1 + radius) → (F.trace n).upper x = 0 := by
  intro n
  induction n with
  | zero =>
    intro x hx
    exact (F.trace 0).upper_quad.eq_zero_of_zero_interval hr h₀ x hx.1 hx.2
  | succ n ih =>
    have hlower := (F.trace n).lower_eq_zero_of_upper_eq_zero hradius ih
    have hstep (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (min radius 1)) : (F.trace (n + 1)).upper x = 0 := by
      have hx' : x + 1 ∈ Ioo (0 : ℝ) (1 + radius) :=
        ⟨by linarith [hx.1], by linarith [hx.2.trans_le (min_le_left radius 1)]⟩
      have h := F.jump n x hx
      rw [hlower _ hx', ih _ hx', sub_zero] at h
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
      exact (mul_eq_zero.mp h.symm).resolve_left hn
    intro x hx
    exact (F.trace (n + 1)).upper_quad.eq_zero_of_zero_interval
      (lt_min hradius zero_lt_one) hstep x hx.1 hx.2

noncomputable def sum {ι : Type*} (s : Finset ι) (A : ι → PriceJumpFamily radius) : PriceJumpFamily radius where
  trace n := PriceTracePair.sum s fun i ↦ (A i).trace n
  jump n x hx := by
    simp only [PriceTracePair.sum, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ ↦ (A i).jump n x hx

private theorem sum_antidiagonal_jump (n : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ ij ∈ Finset.antidiagonal n,
      (((ij.1 : ℂ) + 1) * f (ij.1 + 1) ij.2 + ((ij.2 : ℂ) + 1) * f ij.1 (ij.2 + 1))) =
      ((n : ℂ) + 1) * ∑ ij ∈ Finset.antidiagonal (n + 1), f ij.1 ij.2 := by
  have h₁ : (∑ ij ∈ Finset.antidiagonal n, ((ij.1 : ℂ) + 1) * f (ij.1 + 1) ij.2) =
      ∑ ij ∈ Finset.antidiagonal (n + 1), (ij.1 : ℂ) * f ij.1 ij.2 := by
    simp [Finset.Nat.antidiagonal_succ, Nat.cast_succ]
  have h₂ : (∑ ij ∈ Finset.antidiagonal n, ((ij.2 : ℂ) + 1) * f ij.1 (ij.2 + 1)) =
      ∑ ij ∈ Finset.antidiagonal (n + 1), (ij.2 : ℂ) * f ij.1 ij.2 := by
    simp [Finset.Nat.antidiagonal_succ', Nat.cast_succ]
  rw [sum_add_distrib, h₁, h₂, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro ij hij
  have he : (ij.1 : ℂ) + ij.2 = (n : ℂ) + 1 := by exact_mod_cast mem_antidiagonal.mp hij
  rw [← add_mul, he]

theorem convolve_trace_jump (F G : ℕ → PriceTracePair radius) (n : ℕ)
    (hF : ∀ i ≤ n, ∀ x ∈ Ioo (0 : ℝ) (min radius 1),
      (F i).lower (x + 1) - (F i).upper (x + 1) = ((i : ℂ) + 1) * (F (i + 1)).upper x)
    (hG : ∀ i ≤ n, ∀ x ∈ Ioo (0 : ℝ) (min radius 1),
      (G i).lower (x + 1) - (G i).upper (x + 1) = ((i : ℂ) + 1) * (G (i + 1)).upper x)
    (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (min radius 1)) :
    (PriceTracePair.sum (Finset.antidiagonal n) fun ij ↦ (F ij.1).convolve (G ij.2)).lower (x + 1) -
      (PriceTracePair.sum (Finset.antidiagonal n) fun ij ↦ (F ij.1).convolve (G ij.2)).upper (x + 1) =
      ((n : ℂ) + 1) *
      (PriceTracePair.sum (Finset.antidiagonal (n + 1)) fun ij ↦ (F ij.1).convolve (G ij.2)).upper x := by
  let f (i j : ℕ) := rayConvolution (F i).upper (G j).upper x
  simp only [PriceTracePair.sum, ← sum_sub_distrib]
  change _ = ((n : ℂ) + 1) * ∑ ij ∈ Finset.antidiagonal (n + 1), f ij.1 ij.2
  rw [← sum_antidiagonal_jump n f]
  refine sum_congr rfl fun ij hij ↦ ?_
  have h := mem_antidiagonal.mp hij
  rw [(F ij.1).jump_convolve (G ij.2)
    (f := fun y ↦ ((ij.1 : ℂ) + 1) * (F (ij.1 + 1)).upper y)
    (g := fun y ↦ ((ij.2 : ℂ) + 1) * (G (ij.2 + 1)).upper y)
    (continuous_const.mul (F _).upper_continuous)
    (continuous_const.mul (G _).upper_continuous)
    (by simp [(F (ij.1 + 1)).upper_zero 0 le_rfl])
    (by simp [(G (ij.2 + 1)).upper_zero 0 le_rfl])
    (hF _ (by omega)) (hG _ (by omega)) hx, rayConvolution_const_mul_left,
    rayConvolution_const_mul_right]

noncomputable def convolve (F G : PriceJumpFamily radius) : PriceJumpFamily radius where
  trace n := PriceTracePair.sum (Finset.antidiagonal n) fun ij ↦ (F.trace ij.1).convolve (G.trace ij.2)
  jump n x hx := convolve_trace_jump F.trace G.trace n (fun i _ ↦ F.jump i) (fun i _ ↦ G.jump i) x hx

/-- A multiplier at the translated argument sends the (n)th family member
to the multiplier evaluated at (x+n). -/
noncomputable def translateMul (F : PriceJumpFamily radius) (a : ℝ → ℂ) (ha : Continuous a)
    (haQ : ∀ n : ℕ, HasQuadrantContinuation (fun x ↦ a (x + n)))
    (haQc : ∀ n : ℕ, HasQuadrantContinuation (fun x ↦ conj (a (x + n)))) : PriceJumpFamily radius where
  trace n := (F.trace n).mul (fun x ↦ a (x + n)) (ha.comp (continuous_id.add continuous_const))
    (haQ n) (haQc n)
  jump n x hx := by
    simp only [PriceTracePair.mul, ← mul_sub, F.jump n x hx, Nat.cast_add, Nat.cast_one]
    rw [show x + 1 + (n : ℝ) = x + (n + 1) by ring]
    ring

/-- The derivative jet with its translated polynomial multiplier. -/
noncomputable def jet (F : PriceJumpFamily radius) (j : ℕ) : PriceJumpFamily radius :=
  F.translateMul (fun x ↦ (-(x : ℂ)) ^ j) (by fun_prop)
    (fun n ↦ ⟨fun z ↦ (-(z + n)) ^ j,
      ((analyticOnNhd_id.add analyticOnNhd_const).neg).pow j, (by fun_prop),
      fun _ _ ↦ by push_cast; rfl⟩)
    (fun n ↦ ⟨fun z ↦ (-(z + n)) ^ j,
      ((analyticOnNhd_id.add analyticOnNhd_const).neg).pow j, (by fun_prop),
      fun _ _ ↦ by simp only [Complex.ofReal_add, Complex.ofReal_natCast, map_pow, map_neg,
        map_add, Complex.conj_ofReal, Complex.conj_natCast]⟩)

theorem jet_upper (F : PriceJumpFamily radius) (j n : ℕ) : ((F.jet j).trace n).upper =
    shiftJet j n (F.trace n).upper := by
  ext x
  simp only [jet, translateMul, PriceTracePair.mul, shiftJet, Complex.ofReal_add, Complex.ofReal_natCast]
  ring

private def zeroPair : PriceTracePair radius where
  upper := 0
  lower := 0
  upper_continuous := continuous_const
  lower_continuous := continuous_const
  upper_quad := HasTruncatedQuadrantContinuation.zero (1 + radius)
  lower_quad := by
    simp only [Pi.zero_apply, map_zero]
    exact HasTruncatedQuadrantContinuation.zero (1 + radius)
  upper_zero _ _ := rfl
  lower_zero _ _ := rfl
  agree _ _ := rfl

/-- A single coefficient kernel has no jump and its positive-index family members vanish. -/
noncomputable def coefficient (K : ℝ → ℂ) (hK : Continuous K) (hK₀ : ∀ x ≤ 0, K x = 0)
    (hKq : HasQuadrantContinuation K) (hKqc : HasQuadrantContinuation (fun x ↦ conj (K x))) :
    PriceJumpFamily radius where
  trace n := if n = 0 then
    ⟨K, K, hK, hK, hKq.truncate (1 + radius), hKqc.truncate (1 + radius), hK₀, hK₀, fun _ _ ↦ rfl⟩
  else zeroPair
  jump n x _ := by by_cases hn : n = 0 <;> simp [hn, zeroPair]

noncomputable def monomial (K F : PriceJumpFamily radius) : List ℕ → PriceJumpFamily radius
  | [] => K
  | j :: js => (F.jet j).convolve (monomial K F js)

theorem monomial_upper (K : ℝ → ℂ) (hK : Continuous K) (hK₀ : ∀ x ≤ 0, K x = 0)
    (hKq : HasQuadrantContinuation K) (hKqc : HasQuadrantContinuation (fun x ↦ conj (K x)))
    (F : PriceJumpFamily radius) (js : List ℕ) (n : ℕ) :
    (((coefficient K hK hK₀ hKq hKqc).monomial F js).trace n).upper =
      convolutionMonomialCoeffs K (fun k ↦ (F.trace k).upper) js n := by
  induction js generalizing n with
  | nil =>
    unfold monomial coefficient convolutionMonomialCoeffs
    by_cases hn : n = 0 <;> simp [hn, zeroPair]
  | cons j js ih =>
    ext x
    simp only [monomial, convolve, PriceTracePair.sum, PriceTracePair.convolve, convolutionMonomialCoeffs,
      shiftConvolution, jet_upper, ih]

end PriceJumpFamily

namespace Formal

open PowerSeries
open scoped PowerSeries

/-- A polynomial identity for the initial germ transports to every member of
the normalized iterated price-jump family. -/
theorem rawSectorEquation_of_initial_price_jump {m : ℕ} {r : ℝ} (hr : 0 < r)
    (hradius : 0 < radius)
    (P : MvPolynomial (Fin m) ℂ⟦X⟧) {K : (Fin m →₀ ℕ) → ℝ → ℂ}
    {B : ℕ → ℂ⟦X⟧} (F : PriceJumpFamily radius)
    (hP : ∀ e ∈ P.support, coeff 0 (P.coeff e) = 0)
    (hK : ∀ e ∈ P.support, HasHalfPowerExpansion (K e) (formalBorel (P.coeff e)) r)
    (hKc : ∀ e ∈ P.support, Continuous (K e)) (hK₀ : ∀ e ∈ P.support, ∀ x ≤ 0, K e x = 0)
    (hKq : ∀ e ∈ P.support, HasQuadrantContinuation (K e))
    (hKqc : ∀ e ∈ P.support, HasQuadrantContinuation (fun x ↦ conj (K e x)))
    (hB : ∀ n, HasHalfPowerExpansion (F.trace n).upper (B n) r)
    (hEq : P.eval (fun j ↦ ((rawSectorDeriv 0)^[j.val]) (formalLaplace (B 0))) = 0) :
    P.eval₂ C (rawSectorJets (fun n ↦ formalLaplace (B n))) = 0 := by
  classical
  let A (e : Fin m →₀ ℕ) : PriceJumpFamily radius :=
    if h : e ∈ P.support then
      (PriceJumpFamily.coefficient (radius := radius) (K e) (hKc e h) (hK₀ e h)
        (hKq e h) (hKqc e h)).monomial F (jetList e)
    else PriceJumpFamily.sum (∅ : Finset Unit) (fun _ ↦ F)
  let S := PriceJumpFamily.sum P.support A
  have hS (n : ℕ) (x : ℝ) : (S.trace n).upper x =
      convolutionPolynomialCoeffs P.support K jetList (fun k ↦ (F.trace k).upper) n x := by
    unfold S PriceJumpFamily.sum PriceTracePair.sum convolutionPolynomialCoeffs
    refine sum_congr rfl fun e he ↦ ?_
    dsimp only [A]
    rw [dite_eq_left he, PriceJumpFamily.monomial_upper]
  have hzero (x : ℝ) : (S.trace 0).upper x =
      convolutionPolynomial P.support K jetList (F.trace 0).upper x := by
    unfold S PriceJumpFamily.sum PriceTracePair.sum convolutionPolynomial
    refine sum_congr rfl fun e he ↦ ?_
    dsimp only [A]
    rw [dite_eq_left he, PriceJumpFamily.monomial_upper]
    have hmon (js : List ℕ) : convolutionMonomialCoeffs (K e) (fun n ↦ (F.trace n).upper) js 0 =
        convolutionMonomial (K e) (F.trace 0).upper js := by
      induction js with
      | nil => rfl
      | cons j js ih =>
        ext y
        simp only [convolutionMonomialCoeffs, convolutionMonomial, shiftConvolution,
          Finset.Nat.antidiagonal_zero, sum_singleton]
        have hjet : shiftJet j 0 (F.trace 0).upper = rayJet j (F.trace 0).upper := by
          ext v
          simp [shiftJet, rayJet]
        rw [ih, hjet]
    rw [hmon]
  have hbase := convolutionPolynomial_eq_zero_of_baseEquation P hP hK (hB 0) hEq
  have hz := S.upper_eq_zero hradius hr fun x hx ↦ (hzero x).trans (hbase x ⟨hx.1.le, hx.2⟩)
  have hcap : 0 < 1 + radius := by linarith
  exact rawSectorEquation_of_convolutionCoeffs_eq_zero (lt_min hr hcap) P hP
    (fun e he ↦ (hK e he).mono_radius (min_le_left _ _))
    (fun n ↦ (hB n).mono_radius (min_le_left _ _))
    fun n x hx ↦ (hS n x).symm.trans (hz n x ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩)

end Formal

end AmericanPut
