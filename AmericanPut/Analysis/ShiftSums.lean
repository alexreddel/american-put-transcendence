import AmericanPut.Analysis.SegmentConvolution
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Topology.Piecewise

/-!
# Locally finite shifted convolution sums

The sum over pairs of translates regroups according to the sum of their indices.
The support restriction makes the regrouping finite at every positive real argument.
-/

open Filter MeasureTheory Set
open scoped Topology BigOperators Interval

namespace AmericanPut

/-- Forward convolution of complex-valued functions on the positive ray. -/
noncomputable abbrev rayConvolution (f g : ℝ → ℂ) : ℝ → ℂ :=
  posConvolution f g (ContinuousLinearMap.mul ℝ ℂ) volume

private theorem rayConvolution_apply_of_pos {f g : ℝ → ℂ} {x : ℝ} (hx : 0 < x) :
    rayConvolution f g x = ∫ t in 0..x, f t * g (x - t) := by
  simp [rayConvolution, posConvolution, indicator_of_mem (mem_Ioi.mpr hx)]

@[simp] theorem rayConvolution_apply_of_nonpos (f g : ℝ → ℂ) {x : ℝ} (hx : x ≤ 0) :
    rayConvolution f g x = 0 := indicator_of_notMem (mem_Ioi.not.mpr (not_lt.mpr hx)) _

/-- Forward convolution at `x` depends only on the inputs at arguments at most `x`. -/
theorem rayConvolution_congr_at {f f' g g' : ℝ → ℂ} {x : ℝ}
    (hf : EqOn f f' (Iic x)) (hg : EqOn g g' (Iic x)) :
    rayConvolution f g x = rayConvolution f' g' x := by
  by_cases hx : 0 < x
  · simp only [rayConvolution_apply_of_pos hx]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.le] at ht
    simp only [hf ht.2, hg (sub_le_self _ ht.1)]
  · simp [le_of_not_gt hx]

/-- Forward convolution preserves continuity for continuous inputs. -/
theorem continuous_rayConvolution {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (rayConvolution f g) := by
  have hcont : Continuous (fun x : ℝ ↦ ∫ t : ℝ in 0..1, f (t * x) * g (x - t * x)) :=
    continuousOn_univ.mp (continuousOn_intervalIntegral_closed isClosed_univ (by fun_prop))
  have hpiece : Continuous (fun x : ℝ ↦ if 0 < x then
      x • (∫ t : ℝ in 0..1, f (t * x) * g (x - t * x)) else 0) := by
    apply Continuous.if _ (continuous_id.smul hcont) continuous_const
    intro x hx
    rw [show {u : ℝ | 0 < u} = Ioi 0 from rfl, frontier_Ioi, mem_singleton_iff] at hx
    simp [hx]
  convert hpiece using 1
  ext x
  by_cases hx : 0 < x
  · have hchange := intervalIntegral.integral_comp_mul_right
      (a := (0 : ℝ)) (b := (1 : ℝ)) (fun t ↦ f t * g (x - t)) hx.ne'
    simp only [zero_mul, one_mul] at hchange
    rw [ite_eq_left hx, rayConvolution_apply_of_pos hx, hchange, smul_smul, mul_inv_cancel₀ hx.ne',
      one_smul]
  · simp [hx, le_of_not_gt hx]

/-- A translate of a continuous function that vanishes at the origin is continuous. -/
theorem continuous_integerShift {f : ℝ → ℂ} (hf : Continuous f) (h0 : f 0 = 0) (n : ℕ) :
    Continuous (integerShift n f) := by
  unfold integerShift
  apply Continuous.if _ (hf.comp (continuous_id.sub continuous_const)) continuous_const
  intro x hx
  rw [show {u : ℝ | (n : ℝ) < u} = Ioi (n : ℝ) from rfl, frontier_Ioi, mem_singleton_iff] at hx
  simp [hx, h0]

/-- Pointwise locally finite sum of integer translates. -/
noncomputable def integerShiftSum (f : ℕ → ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' n, integerShift n (f n) x

/-- Only translations with index less than `N` can contribute at an argument at most `N`. -/
theorem integerShiftSum_eq_sum {f : ℕ → ℝ → ℂ} {x : ℝ} {N : ℕ} (hx : x ≤ N) :
    integerShiftSum f x = ∑ n ∈ Finset.range N, integerShift n (f n) x := by
  apply tsum_eq_sum
  intro n hn
  have hNn : N ≤ n := Nat.le_of_not_gt (fun h ↦ hn (Finset.mem_range.mpr h))
  simp [integerShift, not_lt.mpr (hx.trans (Nat.cast_le.mpr hNn))]

@[simp] theorem integerShiftSum_apply_of_nonpos (f : ℕ → ℝ → ℂ) {x : ℝ} (hx : x ≤ 0) :
    integerShiftSum f x = 0 := by
  simpa using integerShiftSum_eq_sum (f := f) (N := 0) (x := x) (by simpa using hx)

/-- A locally finite sum of continuous translates is continuous. -/
theorem continuous_integerShiftSum {f : ℕ → ℝ → ℂ} (hf : ∀ n, Continuous (f n))
    (h0 : ∀ n, f n 0 = 0) : Continuous (integerShiftSum f) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt x
  have hc : Continuous (fun y : ℝ ↦ ∑ n ∈ Finset.range N, integerShift n (f n) y) :=
    continuous_finsetSum _ (fun n _ ↦ continuous_integerShift (hf n) (h0 n) n)
  apply hc.continuousAt.congr
  filter_upwards [isOpen_Iio.eventually_mem hN] with y hy
  exact (integerShiftSum_eq_sum (f := f) (N := N) (mem_Iio.mp hy).le).symm

private theorem rayConvolution_finsetSum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {f : ι → ℝ → ℂ} {g : κ → ℝ → ℂ} (hf : ∀ i ∈ s, Continuous (f i))
    (hg : ∀ j ∈ t, Continuous (g j)) (x : ℝ) :
    rayConvolution (fun u ↦ ∑ i ∈ s, f i u) (fun u ↦ ∑ j ∈ t, g j u) x =
      ∑ i ∈ s, ∑ j ∈ t, rayConvolution (f i) (g j) x := by
  by_cases hx : 0 < x
  · simp only [rayConvolution_apply_of_pos hx, Finset.sum_mul_sum]
    have hi (i : ι) (hi : i ∈ s) (j : κ) (hj : j ∈ t) :
        IntervalIntegrable (fun v ↦ f i v * g j (x - v)) volume 0 x := by
      exact ((hf i hi).mul ((hg j hj).comp (continuous_const.sub continuous_id))).intervalIntegrable
        _ _
    have hsum (i : ι) (hi' : i ∈ s) :
        IntervalIntegrable (fun v ↦ ∑ j ∈ t, f i v * g j (x - v)) volume 0 x := by
      exact (continuous_finsetSum t fun j hj ↦
        (hf i hi').mul ((hg j hj).comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hsum]
    exact Finset.sum_congr rfl (fun i hi' ↦ intervalIntegral.integral_finsetSum (hi i hi'))
  · simp [le_of_not_gt hx]

/-- The coefficient of the convolution of two shifted families. -/
noncomputable def shiftConvolution (f g : ℕ → ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  ∑ p ∈ Finset.antidiagonal n, rayConvolution (f p.1) (g p.2) x

private theorem sum_range_integerShift_add (f : ℕ → ℕ → ℝ → ℂ) {N : ℕ} {x : ℝ} (hx : x ≤ N) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, integerShift (i + j) (f i j) x) =
      ∑ n ∈ Finset.range N, integerShift n (fun y ↦ ∑ p ∈ Finset.antidiagonal n, f p.1 p.2 y) x := by
  let pairs := Finset.range N ×ˢ Finset.range N
  let weight (p : ℕ × ℕ) := integerShift (p.1 + p.2) (f p.1 p.2) x
  have hfilterZero : ∑ p ∈ pairs, weight p =
      ∑ p ∈ pairs.filter (fun p ↦ p.1 + p.2 ∈ Finset.range N), weight p := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hp'
    have hpN : N ≤ p.1 + p.2 := Nat.le_of_not_gt (fun h ↦
      hp' (Finset.mem_filter.mpr ⟨hp, Finset.mem_range.mpr h⟩))
    have hnlt : ¬ (↑(p.1 + p.2) : ℝ) < x := not_lt.mpr (hx.trans (Nat.cast_le.mpr hpN))
    dsimp only [weight, integerShift]
    exact ite_eq_right hnlt
  rw [← Finset.sum_product (Finset.range N) (Finset.range N) weight]
  change ∑ p ∈ pairs, weight p = ∑ n ∈ Finset.range N, integerShift n _ x
  rw [hfilterZero, ← Finset.sum_fiberwise_eq_sum_filter
    pairs (Finset.range N) (fun p : ℕ × ℕ ↦ p.1 + p.2)]
  apply Finset.sum_congr rfl
  intro n hn
  have hfilter : pairs.filter (fun p ↦ p.1 + p.2 = n) = Finset.antidiagonal n := by
    ext p
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_antidiagonal]
    have hn' := Finset.mem_range.mp hn
    omega
  rw [hfilter]
  by_cases hnx : (n : ℝ) < x
  · rw [integerShift, ite_eq_left hnx]
    exact Finset.sum_congr rfl fun p hp ↦ by
      dsimp only [weight]
      rw [Finset.mem_antidiagonal.mp hp, integerShift, ite_eq_left hnx]
  · rw [integerShift, ite_eq_right hnx]
    exact Finset.sum_eq_zero fun p hp ↦ by
      dsimp only [weight]
      rw [Finset.mem_antidiagonal.mp hp, integerShift, ite_eq_right hnx]

/-- Convolution of pointwise locally finite shifted sums is the shifted sum of the coefficient
convolutions on the antidiagonal. -/
theorem rayConvolution_integerShiftSum {f g : ℕ → ℝ → ℂ}
    (hf : ∀ n, Continuous (f n)) (hg : ∀ n, Continuous (g n))
    (hf0 : ∀ n, f n 0 = 0) (hg0 : ∀ n, g n 0 = 0) :
    rayConvolution (integerShiftSum f) (integerShiftSum g) =
      integerShiftSum (shiftConvolution f g) := by
  ext x
  obtain ⟨N, hNx⟩ := exists_nat_gt x
  have eqF : EqOn (integerShiftSum f) (fun y ↦ ∑ i ∈ Finset.range N, integerShift i (f i) y)
      (Iic x) := fun _ hy ↦ integerShiftSum_eq_sum ((mem_Iic.mp hy).trans hNx.le)
  have eqG : EqOn (integerShiftSum g) (fun y ↦ ∑ i ∈ Finset.range N, integerShift i (g i) y)
      (Iic x) := fun _ hy ↦ integerShiftSum_eq_sum ((mem_Iic.mp hy).trans hNx.le)
  rw [rayConvolution_congr_at eqF eqG, rayConvolution_finsetSum _ _
    (fun i _ ↦ continuous_integerShift (hf i) (hf0 i) i)
    (fun j _ ↦ continuous_integerShift (hg j) (hg0 j) j)]
  simp_rw [rayConvolution, posConvolution_integerShift]
  rw [integerShiftSum_eq_sum hNx.le]
  exact sum_range_integerShift_add (fun i j ↦ rayConvolution (f i) (g j)) hNx.le

/-- Nesting two locally finite sums of translates amounts to grouping their coefficients by
sum of the translation indices. -/
theorem integerShiftSum_integerShiftSum (f : ℕ → ℕ → ℝ → ℂ) :
    integerShiftSum (fun i ↦ integerShiftSum (f i)) =
      integerShiftSum (fun n y ↦ ∑ p ∈ Finset.antidiagonal n, f p.1 p.2 y) := by
  ext x
  obtain ⟨N, hNx⟩ := exists_nat_gt x
  rw [integerShiftSum_eq_sum hNx.le, integerShiftSum_eq_sum hNx.le,
    ← sum_range_integerShift_add f hNx.le]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (i : ℝ) < x
  · rw [integerShift, ite_eq_left hi, integerShiftSum_eq_sum
      ((sub_le_self x (Nat.cast_nonneg i)).trans hNx.le)]
    apply Finset.sum_congr rfl
    intro j _
    have hij : (j : ℝ) < x - i ↔ (↑(i + j) : ℝ) < x := by
      push_cast
      constructor <;> intro h <;> linarith
    simp only [integerShift, hij]
    have harg : x - (i : ℝ) - j = x - (↑(i + j) : ℝ) := by push_cast; ring
    rw [harg]
  · rw [integerShift, ite_eq_right hi]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hij : ¬ (↑(i + j) : ℝ) < x := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [integerShift, ite_eq_right hij]

/-- Multiplication by a function of the unshifted argument acts on each coefficient at its
translated argument. -/
theorem mul_integerShiftSum (a : ℝ → ℂ) (f : ℕ → ℝ → ℂ) (x : ℝ) :
    a x * integerShiftSum f x = integerShiftSum (fun n y ↦ a (y + n) * f n y) x := by
  obtain ⟨N, hN⟩ := exists_nat_gt x
  rw [integerShiftSum_eq_sum hN.le, integerShiftSum_eq_sum hN.le, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : (n : ℝ) < x
  · simp only [integerShift, ite_eq_left hn, sub_add_cancel]
  · simp [integerShift, hn]

/-- Left-hand side of a shifted sum distributes over pointwise addition of its coefficients. -/
theorem integerShiftSum_add (f g : ℕ → ℝ → ℂ) (x : ℝ) :
    integerShiftSum (fun n y ↦ f n y + g n y) x = integerShiftSum f x + integerShiftSum g x := by
  obtain ⟨N, hN⟩ := exists_nat_gt x
  rw [integerShiftSum_eq_sum hN.le, integerShiftSum_eq_sum hN.le, integerShiftSum_eq_sum hN.le,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : (n : ℝ) < x <;> simp [integerShift, hn]

/-- A family supported at coefficient zero evaluates to that coefficient on the positive ray. -/
theorem integerShiftSum_at_zero_index {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x) :
    integerShiftSum (fun n ↦ if n = 0 then f else 0) x = f x := by
  rw [integerShiftSum, tsum_eq_sum (s := {0})]
  · simp [integerShift, hx]
  · intro n hn
    simp [integerShift, show n ≠ 0 from by simpa using hn]

/-- Convolution of `k + 1` copies of a function. -/
noncomputable def rayConvolutionPower (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | k + 1 => rayConvolution f (rayConvolutionPower f k)

/-- Convolution of `k + 1` copies of a family of shift coefficients. -/
noncomputable def shiftConvolutionPower (f : ℕ → ℝ → ℂ) : ℕ → ℕ → ℝ → ℂ
  | 0 => f
  | k + 1 => shiftConvolution f (shiftConvolutionPower f k)

/-- Convolution powers preserve continuity. -/
theorem continuous_shiftConvolutionPower {f : ℕ → ℝ → ℂ}
    (hf : ∀ n, Continuous (f n)) (k n : ℕ) : Continuous (shiftConvolutionPower f k n) := by
  induction k generalizing n with
  | zero => exact hf n
  | succ k ih =>
    simp only [shiftConvolutionPower]
    exact continuous_finsetSum _ fun p _ ↦ continuous_rayConvolution (hf p.1) (ih p.2)

/-- Convolving at least twice gives a coefficient that vanishes at zero. -/
theorem shiftConvolutionPower_succ_apply_zero (f : ℕ → ℝ → ℂ) (k n : ℕ) :
    shiftConvolutionPower f (k + 1) n 0 = 0 := by
  simp [shiftConvolutionPower, shiftConvolution]

/-- Convolution powers of evaluated families evaluate the corresponding powers of the
coefficient families. -/
theorem rayConvolutionPower_integerShiftSum {f : ℕ → ℝ → ℂ}
    (hf : ∀ n, Continuous (f n)) (h0 : ∀ n, f n 0 = 0) (k : ℕ) :
    rayConvolutionPower (integerShiftSum f) k = integerShiftSum (shiftConvolutionPower f k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rayConvolutionPower, ih, shiftConvolutionPower,
      rayConvolution_integerShiftSum hf (continuous_shiftConvolutionPower hf k) h0]
    intro n
    cases k with
    | zero => exact h0 n
    | succ k => exact shiftConvolutionPower_succ_apply_zero f k n

/-- A convolution power coefficient through degree `n` depends only on the input coefficients
through degree `n`. -/
theorem shiftConvolutionPower_congr {f g : ℕ → ℝ → ℂ} {n : ℕ}
    (hfg : ∀ m ≤ n, f m = g m) (k : ℕ) :
    shiftConvolutionPower f k n = shiftConvolutionPower g k n := by
  induction k generalizing n with
  | zero => exact hfg n le_rfl
  | succ k ih =>
    ext x
    simp only [shiftConvolutionPower, shiftConvolution]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.mem_antidiagonal.mp hp
    rw [hfg p.1 (by omega), ih (fun m hm ↦ hfg m (by omega))]

/-- At an argument `x`, a convolution power depends only on inputs at arguments up to `x`. -/
theorem rayConvolutionPower_congr_at {f g : ℝ → ℂ} {x : ℝ}
    (hfg : EqOn f g (Iic x)) (k : ℕ) :
    rayConvolutionPower f k x = rayConvolutionPower g k x := by
  induction k generalizing x with
  | zero => exact hfg (mem_Iic.mpr le_rfl)
  | succ k ih =>
    exact rayConvolution_congr_at hfg (fun _ hy ↦ ih (fun _ hz ↦ hfg (mem_Iic.mpr ((mem_Iic.mp hz).trans (mem_Iic.mp hy)))))

end AmericanPut
