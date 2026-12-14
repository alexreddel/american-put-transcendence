import AmericanPut.Analysis.ShiftSums

/-!
# Shift expansion of the boundary jumps

The jump identity has an integer delay of at least one in every nonlinear term.
This gives a unique solution on the ray once the unshifted trace is fixed. Expanding
its convolution powers gives the coefficient recursion and the opposite-bank trace.
-/

open Set
open scoped BigOperators

namespace AmericanPut

/-- The sum of the delayed convolution terms in the jump identity. The kernel indexed by `s`
corresponds to the manuscript's `j = s + 1`. It is taken to vanish at `s = 0`. -/
noncomputable def jumpOperator (C : ℕ → ℝ → ℂ) (D : ℝ → ℂ) : ℝ → ℂ :=
  integerShiftSum (fun s y ↦ C s (y + s) * rayConvolutionPower D s y)

/-- The delayed terms have no effect before the first shift. -/
theorem jumpOperator_eq_zero_of_le_one {C : ℕ → ℝ → ℂ} {D : ℝ → ℂ}
    (hC : ∀ x, C 0 x = 0) {x : ℝ} (hx : x ≤ 1) :
    jumpOperator C D x = 0 := by
  unfold jumpOperator
  rw [integerShiftSum_eq_sum (N := 1) (by exact_mod_cast hx)]
  simp [integerShift, hC]

/-- The part of a shifted coefficient coming from the delayed convolution terms. -/
noncomputable def jumpCoefficient (C : ℕ → ℝ → ℂ) (f : ℕ → ℝ → ℂ) (n : ℕ) (y : ℝ) : ℂ :=
  ∑ p ∈ Finset.antidiagonal n, C p.1 (y + n) * shiftConvolutionPower f p.1 p.2 y

/-- The jump operator on a shifted sum expands as the sum of the jump coefficients. -/
theorem jumpOperator_integerShiftSum (C : ℕ → ℝ → ℂ) {f : ℕ → ℝ → ℂ}
    (hf : ∀ n, Continuous (f n)) (h0 : ∀ n, f n 0 = 0) :
    jumpOperator C (integerShiftSum f) = integerShiftSum (jumpCoefficient C f) := by
  have hexpand : (fun s y ↦ C s (y + s) * rayConvolutionPower (integerShiftSum f) s y) =
      (fun s ↦ integerShiftSum (fun n y ↦ C s (y + n + s) * shiftConvolutionPower f s n y)) := by
    ext s y
    rw [rayConvolutionPower_integerShiftSum hf h0]
    exact mul_integerShiftSum (fun v ↦ C s (v + s)) (shiftConvolutionPower f s) y
  rw [jumpOperator, hexpand, integerShiftSum_integerShiftSum]
  ext x
  congr 1
  ext n y
  unfold jumpCoefficient
  apply Finset.sum_congr rfl
  intro p hp
  congr 2
  have hp' := Finset.mem_antidiagonal.mp hp
  rw [← hp', Nat.cast_add]
  ring

/-- Positive delays make each new jump coefficient depend only on smaller indices. -/
theorem jumpCoefficient_congr {C : ℕ → ℝ → ℂ} (hC : ∀ x, C 0 x = 0)
    {f g : ℕ → ℝ → ℂ} {n : ℕ} (hfg : ∀ m < n, f m = g m) :
    jumpCoefficient C f n = jumpCoefficient C g n := by
  ext y
  unfold jumpCoefficient
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hp0 : p.1 = 0
  · simp [hp0, hC]
  · have hp' := Finset.mem_antidiagonal.mp hp
    rw [shiftConvolutionPower_congr (fun m hm ↦ hfg m (by omega))]

private theorem continuous_jumpCoefficient {C f : ℕ → ℝ → ℂ} (hC : ∀ n, Continuous (C n))
    (hf : ∀ n, Continuous (f n)) (n : ℕ) : Continuous (jumpCoefficient C f n) := by
  unfold jumpCoefficient
  exact continuous_finsetSum _ fun p _ ↦
    ((hC p.1).comp (continuous_id.add continuous_const)).mul
      (continuous_shiftConvolutionPower hf p.1 p.2)

private theorem jumpCoefficient_apply_zero {C f : ℕ → ℝ → ℂ} (hC : ∀ x, C 0 x = 0)
    (n : ℕ) : jumpCoefficient C f n 0 = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  cases p.1 with
  | zero => simp [hC]
  | succ k => simp [shiftConvolutionPower_succ_apply_zero]

/-- The unique recursive family of coefficients for the plus-bank jump equation. -/
noncomputable def jumpShiftFamily (C : ℕ → ℝ → ℂ) (Y : ℝ → ℂ) (n : ℕ) : ℝ → ℂ :=
  (if n = 0 then Y else 0) + jumpCoefficient C
    (fun m ↦ if _h : m < n then jumpShiftFamily C Y m else 0) n
termination_by n

/-- The truncated recursive definition can be evaluated using the full coefficient family. -/
theorem jumpShiftFamily_eq {C : ℕ → ℝ → ℂ} (hC : ∀ x, C 0 x = 0) (Y : ℝ → ℂ) (n : ℕ) :
    jumpShiftFamily C Y n = (if n = 0 then Y else 0) + jumpCoefficient C (jumpShiftFamily C Y) n := by
  rw [jumpShiftFamily]
  congr 1
  exact jumpCoefficient_congr hC (fun m hm ↦ dite_eq_left hm)

/-- Continuity of every coefficient in the plus-bank family. -/
theorem continuous_jumpShiftFamily {C : ℕ → ℝ → ℂ} (hC : ∀ n, Continuous (C n))
    {Y : ℝ → ℂ} (hY : Continuous Y) (n : ℕ) : Continuous (jumpShiftFamily C Y n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [jumpShiftFamily]
    apply Continuous.add
    · split
      · exact hY
      · exact continuous_const
    · apply continuous_jumpCoefficient hC
      intro m
      by_cases hm : m < n
      · simpa [dite_eq_left hm] using ih m hm
      · rw [dite_eq_right hm]
        exact continuous_const

/-- The plus-bank coefficients vanish at the origin. -/
theorem jumpShiftFamily_apply_zero {C : ℕ → ℝ → ℂ} (hC : ∀ x, C 0 x = 0)
    {Y : ℝ → ℂ} (hY : Y 0 = 0) (n : ℕ) : jumpShiftFamily C Y n 0 = 0 := by
  rw [jumpShiftFamily_eq hC]
  simp only [Pi.add_apply, jumpCoefficient_apply_zero hC, add_zero]
  split <;> simp [hY]

/-- A jump operator with positive delays at `x` reads only the input through `x - 1`. -/
theorem jumpOperator_congr_at {C : ℕ → ℝ → ℂ} (hC : ∀ x, C 0 x = 0) {D D' : ℝ → ℂ} {x : ℝ}
    (hDD' : EqOn D D' (Iic (x - 1))) : jumpOperator C D x = jumpOperator C D' x := by
  obtain ⟨N, hN⟩ := exists_nat_gt x
  simp only [jumpOperator, integerShiftSum_eq_sum hN.le]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hsx : (s : ℝ) < x
  · simp only [integerShift, ite_eq_left hsx]
    by_cases hs : s = 0
    · simp [hs, hC]
    · have hs' : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hs)
      rw [rayConvolutionPower_congr_at (x := x - s) (f := D) (g := D')
        (fun _ h ↦ hDD' (mem_Iic.mpr ((mem_Iic.mp h).trans (sub_le_sub_left hs' x)))) s]
  · simp [integerShift, hsx]

/-- The delayed jump equation has at most one solution with zero extension to nonpositive
arguments. -/
theorem jumpEquation_unique {C : ℕ → ℝ → ℂ} (hC : ∀ x, C 0 x = 0) {Y D D' : ℝ → ℂ}
    (hD0 : ∀ x ≤ 0, D x = 0) (hD'0 : ∀ x ≤ 0, D' x = 0)
    (hD : ∀ x > 0, D x = Y x + jumpOperator C D x)
    (hD' : ∀ x > 0, D' x = Y x + jumpOperator C D' x) : D = D' := by
  have hle : ∀ n : ℕ, EqOn D D' (Iic (n : ℝ)) := by
    intro n
    induction n with
    | zero => intro x hx; rw [hD0 x (by simpa using hx), hD'0 x (by simpa using hx)]
    | succ n ih =>
      intro x hx
      by_cases hpos : 0 < x
      · have hx' : x - 1 ≤ n := by
          have hle := mem_Iic.mp hx
          rw [Nat.cast_succ] at hle
          linarith
        rw [hD x hpos, hD' x hpos, jumpOperator_congr_at hC
          (fun _ hy ↦ ih (mem_Iic.mpr ((mem_Iic.mp hy).trans hx')))]
      · rw [hD0 x (le_of_not_gt hpos), hD'0 x (le_of_not_gt hpos)]
  ext x
  obtain ⟨N, hN⟩ := exists_nat_gt x
  exact hle N (mem_Iic.mpr hN.le)

/-- Solving the delayed jump equation is equivalent to summing the recursively defined
shift coefficients on the positive ray. -/
theorem eq_integerShiftSum_jumpShiftFamily {C : ℕ → ℝ → ℂ} (hC : ∀ x, C 0 x = 0)
    (hCc : ∀ n, Continuous (C n)) {Y D : ℝ → ℂ} (hYc : Continuous Y) (hY0 : Y 0 = 0)
    (hD0 : ∀ x ≤ 0, D x = 0) (hD : ∀ x > 0, D x = Y x + jumpOperator C D x) :
    D = integerShiftSum (jumpShiftFamily C Y) := by
  apply jumpEquation_unique hC hD0 (fun _ h ↦ integerShiftSum_apply_of_nonpos _ h) hD
  intro x hx
  rw [jumpOperator_integerShiftSum C (continuous_jumpShiftFamily hCc hYc)
    (jumpShiftFamily_apply_zero hC hY0)]
  conv_lhs => enter [1, n]; rw [jumpShiftFamily_eq hC]
  change integerShiftSum (fun n y ↦ (if n = 0 then Y else 0) y +
    jumpCoefficient C (jumpShiftFamily C Y) n y) x = _
  rw [integerShiftSum_add (fun n ↦ if n = 0 then Y else 0)
    (jumpCoefficient C (jumpShiftFamily C Y)) x, integerShiftSum_at_zero_index hx]

/-- The shifted coefficients of the opposite-bank trace. -/
noncomputable def oppositeTraceFamily (Cplus Cminus : ℕ → ℝ → ℂ) (Y : ℝ → ℂ) (n : ℕ) : ℝ → ℂ :=
  (if n = 0 then Y else 0) + jumpCoefficient (fun s v ↦ Cplus s v - Cminus s v)
    (jumpShiftFamily Cplus Y) n

/-- Continuity of the opposite-bank coefficients. -/
theorem continuous_oppositeTraceFamily {Cplus Cminus : ℕ → ℝ → ℂ}
    (hCplus : ∀ n, Continuous (Cplus n)) (hCminus : ∀ n, Continuous (Cminus n))
    {Y : ℝ → ℂ} (hY : Continuous Y) (n : ℕ) : Continuous (oppositeTraceFamily Cplus Cminus Y n) := by
  unfold oppositeTraceFamily
  apply Continuous.add
  · split
    · exact hY
    · exact continuous_const
  · exact continuous_jumpCoefficient (fun s ↦ (hCplus s).sub (hCminus s))
      (continuous_jumpShiftFamily hCplus hY) n

/-- The opposite-bank coefficients vanish at the origin. -/
theorem oppositeTraceFamily_apply_zero {Cplus Cminus : ℕ → ℝ → ℂ}
    (hCplus : ∀ x, Cplus 0 x = 0) (hCminus : ∀ x, Cminus 0 x = 0)
    {Y : ℝ → ℂ} (hY0 : Y 0 = 0) (n : ℕ) : oppositeTraceFamily Cplus Cminus Y n 0 = 0 := by
  unfold oppositeTraceFamily
  have hC0 : ∀ x, (fun s v ↦ Cplus s v - Cminus s v) 0 x = 0 := by
    intro x
    simp only [hCplus x, hCminus x, sub_self]
  simp only [Pi.add_apply, jumpCoefficient_apply_zero (C := fun s v ↦ Cplus s v - Cminus s v) hC0, add_zero]
  split <;> simp [hY0]

private theorem jumpOperator_sub (Cplus Cminus : ℕ → ℝ → ℂ) (D : ℝ → ℂ) (x : ℝ) :
    jumpOperator (fun s v ↦ Cplus s v - Cminus s v) D x =
      jumpOperator Cplus D x - jumpOperator Cminus D x := by
  obtain ⟨N, hN⟩ := exists_nat_gt x
  simp only [jumpOperator, integerShiftSum_eq_sum hN.le, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hx : (s : ℝ) < x <;> simp [integerShift, hx, sub_mul]

/-- The two bank identities imply both exact shifted expansions in manuscript equation (12). -/
theorem shift_expansions_of_jump_equations {Cplus Cminus : ℕ → ℝ → ℂ}
    (hCplus : ∀ x, Cplus 0 x = 0) (hCc : ∀ n, Continuous (Cplus n))
    {Yplus Yminus D : ℝ → ℂ} (hYc : Continuous Yplus) (hY0 : Yplus 0 = 0)
    (hD0 : ∀ x ≤ 0, D x = 0)
    (hplus : ∀ x > 0, D x = Yplus x + jumpOperator Cplus D x)
    (hminus : ∀ x > 0, D x = Yminus x + jumpOperator Cminus D x) :
    D = integerShiftSum (jumpShiftFamily Cplus Yplus) ∧
      ∀ x > 0, Yminus x = integerShiftSum (oppositeTraceFamily Cplus Cminus Yplus) x := by
  have hDeq := eq_integerShiftSum_jumpShiftFamily hCplus hCc hYc hY0 hD0 hplus
  refine ⟨hDeq, fun x hx ↦ ?_⟩
  unfold oppositeTraceFamily
  change Yminus x = integerShiftSum (fun n y ↦ (if n = 0 then Yplus else 0) y +
    jumpCoefficient (fun s v ↦ Cplus s v - Cminus s v) (jumpShiftFamily Cplus Yplus) n y) x
  rw [integerShiftSum_add (fun n ↦ if n = 0 then Yplus else 0)
    (jumpCoefficient (fun s v ↦ Cplus s v - Cminus s v) (jumpShiftFamily Cplus Yplus)) x,
    integerShiftSum_at_zero_index hx,
    ← jumpOperator_integerShiftSum _ (continuous_jumpShiftFamily hCc hYc)
      (jumpShiftFamily_apply_zero hCplus hY0), ← hDeq, jumpOperator_sub]
  have hp := hplus x hx
  have hm := hminus x hx
  linear_combination hp - hm

end AmericanPut
