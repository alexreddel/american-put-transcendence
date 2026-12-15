import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The perpetual comparison for a stopped payoff family

The argument uses the smooth contact of an exponential tail with the put
payoff and equality of discounted exponential expectations at sampled times.
A sample that stops at the contact level or at maturity gives the lower bound.
-/

namespace AmericanPut.Stochastic

open Filter MeasureTheory Set
open scoped NNReal Topology

/-- The put payoff in unit-strike logarithmic stock coordinates. -/
noncomputable def perpetualPayoff (x : ℝ) : ℝ :=
  max (1 - Real.exp x) 0

/-- The decaying solution obtained from value matching at the perpetual join. -/
noncomputable def perpetualTail (m d x : ℝ) : ℝ :=
  (1 - Real.exp d) * Real.exp (-m * (x - d))

theorem perpetualPayoff_nonneg (x : ℝ) : 0 ≤ perpetualPayoff x :=
  le_max_right _ _

theorem perpetualPayoff_le_one (x : ℝ) : perpetualPayoff x ≤ 1 :=
  max_le (sub_le_self _ (Real.exp_pos _).le) zero_le_one

private theorem perpetual_join_identity {m d : ℝ} (hm : 0 < m)
    (hjoin : Real.exp d = m / (1 + m)) :
    (1 - Real.exp d) * m = Real.exp d := by
  rw [hjoin]
  field_simp [show 1 + m ≠ 0 by positivity]
  ring

theorem perpetualTail_at_join {m d : ℝ} (hd : d ≤ 0) :
    perpetualTail m d d = perpetualPayoff d := by
  have hpayoff : 0 ≤ 1 - Real.exp d :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr hd)
  simp only [perpetualTail, perpetualPayoff, sub_self, mul_zero, Real.exp_zero, mul_one,
    max_eq_left hpayoff]

/-- The exponential continuation formula dominates the payoff strictly away
from the join if its slope and level agree there. -/
theorem perpetualPayoff_lt_tail_off_join {m d x : ℝ} (hm : 0 < m) (hd : d < 0)
    (hjoin : Real.exp d = m / (1 + m)) (hx : x ≠ d) :
    perpetualPayoff x < perpetualTail m d x := by
  have ha : 0 < 1 - Real.exp d := sub_pos.mpr (Real.exp_lt_one_iff.mpr hd)
  have hleft := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-m * (x - d))) ha.le
  have hright := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.mpr hx))
    (Real.exp_pos d)
  have hprod : Real.exp d * Real.exp (x - d) = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hprod] at hright
  apply max_lt
  · unfold perpetualTail
    have he := congrArg (fun v : ℝ => v * (x - d)) (perpetual_join_identity hm hjoin)
    nlinarith only [hleft, hright, he]
  · exact mul_pos ha (Real.exp_pos _)

theorem perpetualPayoff_le_tail {m d : ℝ} (hm : 0 < m) (hd : d < 0)
    (hjoin : Real.exp d = m / (1 + m)) (x : ℝ) :
    perpetualPayoff x ≤ perpetualTail m d x := by
  by_cases hx : x = d
  · subst x
    exact (perpetualTail_at_join (m := m) hd.le).ge
  · exact (perpetualPayoff_lt_tail_off_join hm hd hjoin hx).le

theorem perpetualTail_le_one {m d x : ℝ} (hm : 0 ≤ m) (hd : d ≤ 0) (hx : d ≤ x) :
    perpetualTail m d x ≤ 1 := by
  have ha : 0 ≤ 1 - Real.exp d := sub_nonneg.mpr (Real.exp_le_one_iff.mpr hd)
  have he : Real.exp (-m * (x - d)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) (sub_nonneg.mpr hx))
  calc
    perpetualTail m d x ≤ (1 - Real.exp d) * 1 := mul_le_mul_of_nonneg_left he ha
    _ ≤ 1 := by simp only [mul_one]; exact sub_le_self _ (Real.exp_pos _).le

/-- Discounting the exponential stock tail with the characteristic root
reduces to the Brownian exponential of coefficient −√2 m. -/
theorem discounted_perpetualTail_factor {k h m d x t w : ℝ}
    (hroot : k + (k - h - 1) * m - m ^ 2 = 0) :
    Real.exp (-k * t) * perpetualTail m d (x + (k - h - 1) * t + Real.sqrt 2 * w) =
      perpetualTail m d x *
        Real.exp ((-Real.sqrt 2 * m) * w - (-Real.sqrt 2 * m) ^ 2 * t / 2) := by
  unfold perpetualTail
  have hs : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    _ = (1 - Real.exp d) *
        Real.exp (-k * t + -m * (x + (k - h - 1) * t + Real.sqrt 2 * w - d)) := by
      rw [Real.exp_add]
      ring
    _ = (1 - Real.exp d) *
        Real.exp (-m * (x - d) + ((-Real.sqrt 2 * m) * w - (-Real.sqrt 2 * m) ^ 2 * t / 2)) := by
      congr 2
      rw [mul_pow, neg_sq, hs]
      linear_combination -t * hroot
    _ = _ := by rw [Real.exp_add]; ring

/-- If waiting for sufficiently small positive times cannot improve the
discounted intrinsic payoff, the exercise source is nonnegative. -/
theorem exerciseSource_nonneg_of_small_wait {k h s : ℝ}
    (hwait : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.exp (-k * t) - s * Real.exp (-h * t) ≤ 1 - s) :
    h * s ≤ k := by
  let f := fun t : ℝ => Real.exp (-k * t) - s * Real.exp (-h * t)
  have h₁ := ((hasDerivAt_id (0 : ℝ)).const_mul (-k)).exp
  have h₂ := (((hasDerivAt_id (0 : ℝ)).const_mul (-h)).exp).const_mul s
  have hd : HasDerivAt f (h * s - k) 0 := by
    have hd' : HasDerivAt f (-k - s * (-h)) 0 := by
      simpa only [f, id_eq, mul_zero, Real.exp_zero, mul_one, one_mul] using (h₁.fun_sub h₂)
    rwa [show -k - s * (-h) = h * s - k by ring] at hd'
  have hf₀ : f 0 = 1 - s := by simp [f]
  have hlim := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have hnonpos : ∀ᶠ t : ℝ in 𝓝[>] 0, slope f 0 t ≤ 0 := by
    filter_upwards [hwait, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht ht₀
    rw [slope_def_field, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by rw [hf₀]; exact ht)) ht₀.le
  exact sub_nonpos.mp (le_of_tendsto hlim hnonpos)

/-- A family of measurable stock observations at nonnegative sampled times. -/
structure StoppedPayoffFamily (ι Ω : Type*) [MeasurableSpace Ω] where
  time : ι → Ω → ℝ≥0
  logSpot : ι → Ω → ℝ
  measurable_time : ∀ i, Measurable (time i)
  measurable_logSpot : ∀ i, Measurable (logSpot i)

namespace StoppedPayoffFamily

variable {ι Ω : Type*} [MeasurableSpace Ω] (A : StoppedPayoffFamily ι Ω)

noncomputable def discountedPayoff (k : ℝ) (i : ι) (ω : Ω) : ℝ :=
  Real.exp (-k * (A.time i ω : ℝ)) * perpetualPayoff (A.logSpot i ω)

noncomputable def discountedTail (k m d : ℝ) (i : ι) (ω : Ω) : ℝ :=
  Real.exp (-k * (A.time i ω : ℝ)) * perpetualTail m d (A.logSpot i ω)

noncomputable def expectedPayoff (P : Measure Ω) (k : ℝ) (i : ι) : ℝ :=
  ∫ ω, A.discountedPayoff k i ω ∂P

/-- The option value over the given family of admissible samples. -/
noncomputable def value (P : Measure Ω) (k : ℝ) : ℝ :=
  sSup (Set.range (A.expectedPayoff P k))

/-- The expectation identity required by optional sampling for the discounted
exponential tail. -/
def PreservesTail (P : Measure Ω) (k m d x : ℝ) : Prop :=
  ∀ i, Integrable (A.discountedTail k m d i) P ∧
    (∫ ω, A.discountedTail k m d i ω ∂P) = perpetualTail m d x

private theorem integrable_discountedPayoff (P : Measure Ω) [IsFiniteMeasure P] {k : ℝ}
    (hk : 0 ≤ k) (i : ι) : Integrable (A.discountedPayoff k i) P := by
  have ht : Measurable (fun ω => (A.time i ω : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (A.measurable_time i)
  have hs := A.measurable_logSpot i
  have hm : Measurable (A.discountedPayoff k i) := by
    unfold discountedPayoff perpetualPayoff
    fun_prop
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards with ω
  unfold discountedPayoff
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (perpetualPayoff_nonneg _))]
  have he : Real.exp (-k * (A.time i ω : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (A.time i ω).coe_nonneg)
  exact (mul_le_mul_of_nonneg_left (perpetualPayoff_le_one _) (Real.exp_pos _).le).trans
    (by simpa only [mul_one] using he)

theorem expectedPayoff_le_perpetualTail (P : Measure Ω) [IsFiniteMeasure P] {k m d x : ℝ}
    (hk : 0 ≤ k) (hm : 0 < m) (hd : d < 0) (hjoin : Real.exp d = m / (1 + m))
    (hpreserves : A.PreservesTail P k m d x) (i : ι) :
    A.expectedPayoff P k i ≤ perpetualTail m d x := by
  rw [expectedPayoff, ← (hpreserves i).2]
  apply integral_mono_ae (A.integrable_discountedPayoff P hk i) (hpreserves i).1
  exact Eventually.of_forall fun ω => mul_le_mul_of_nonneg_left
    (perpetualPayoff_le_tail hm hd hjoin _) (Real.exp_pos _).le

private theorem bddAbove_expectedPayoff (P : Measure Ω) [IsFiniteMeasure P] {k m d x : ℝ}
    (hk : 0 ≤ k) (hm : 0 < m) (hd : d < 0) (hjoin : Real.exp d = m / (1 + m))
    (hpreserves : A.PreservesTail P k m d x) :
    BddAbove (Set.range (A.expectedPayoff P k)) := by
  refine ⟨perpetualTail m d x, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact A.expectedPayoff_le_perpetualTail P hk hm hd hjoin hpreserves i

theorem value_le_perpetualTail [Nonempty ι] (P : Measure Ω) [IsFiniteMeasure P] {k m d x : ℝ}
    (hk : 0 ≤ k) (hm : 0 < m) (hd : d < 0) (hjoin : Real.exp d = m / (1 + m))
    (hpreserves : A.PreservesTail P k m d x) :
    A.value P k ≤ perpetualTail m d x := by
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨i, rfl⟩
  exact A.expectedPayoff_le_perpetualTail P hk hm hd hjoin hpreserves i

/-- If immediate exercise is available at the perpetual join, it attains
the value over the admissible family. -/
theorem value_at_join [Nonempty ι] (P : Measure Ω) [IsProbabilityMeasure P] {k m d : ℝ}
    (hk : 0 ≤ k) (hm : 0 < m) (hd : d < 0) (hjoin : Real.exp d = m / (1 + m))
    (hpreserves : A.PreservesTail P k m d d) (i : ι)
    (himmediate : ∀ᵐ ω ∂P, A.time i ω = 0 ∧ A.logSpot i ω = d) :
    A.value P k = perpetualPayoff d := by
  apply le_antisymm
  · rw [← perpetualTail_at_join (m := m) hd.le]
    exact A.value_le_perpetualTail P hk hm hd hjoin hpreserves
  · have he : A.expectedPayoff P k i = perpetualPayoff d := by
      rw [expectedPayoff]
      calc
        _ = ∫ _ : Ω, perpetualPayoff d ∂P := by
          apply integral_congr_ae
          filter_upwards [himmediate] with ω ⟨ht, hs⟩
          simp [discountedPayoff, ht, hs]
        _ = _ := by simp
    rw [← he]
    exact le_csSup (A.bddAbove_expectedPayoff P hk hm hd hjoin hpreserves) (mem_range_self i)

/-- If a sample hits the join exactly or expires above the join, the
discounted tail differs from the optimal sampled payoff value by at most the
discounted unit-strike payoff bound. -/
theorem perpetualGap_bounds [Nonempty ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {k m d x : ℝ} {T : ℝ≥0}
    (hk : 0 ≤ k) (hm : 0 < m) (hd : d < 0) (hjoin : Real.exp d = m / (1 + m))
    (hpreserves : A.PreservesTail P k m d x) (i : ι)
    (hexit : ∀ᵐ ω ∂P, A.logSpot i ω = d ∨ (A.time i ω = T ∧ d ≤ A.logSpot i ω)) :
    0 ≤ perpetualTail m d x - A.value P k ∧
      perpetualTail m d x - A.value P k ≤ Real.exp (-k * (T : ℝ)) := by
  refine ⟨sub_nonneg.mpr (A.value_le_perpetualTail P hk hm hd hjoin hpreserves), ?_⟩
  have hle : A.expectedPayoff P k i ≤ A.value P k :=
    le_csSup (A.bddAbove_expectedPayoff P hk hm hd hjoin hpreserves) (mem_range_self i)
  have hgap :
      perpetualTail m d x - A.expectedPayoff P k i ≤ Real.exp (-k * (T : ℝ)) := by
    rw [← (hpreserves i).2, expectedPayoff,
      ← integral_sub (hpreserves i).1 (A.integrable_discountedPayoff P hk i)]
    have hb : ∀ᵐ ω ∂P, A.discountedTail k m d i ω - A.discountedPayoff k i ω ≤
        Real.exp (-k * (T : ℝ)) := by
      filter_upwards [hexit] with ω hω
      unfold discountedTail discountedPayoff
      rcases hω with hω | ⟨ht, hx⟩
      · rw [hω, perpetualTail_at_join (m := m) hd.le, sub_self]
        exact (Real.exp_pos _).le
      · rw [ht, ← mul_sub]
        have hv := (sub_le_self (perpetualTail m d (A.logSpot i ω))
          (perpetualPayoff_nonneg (A.logSpot i ω))).trans (perpetualTail_le_one hm.le hd.le hx)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
    have h := integral_mono_ae ((hpreserves i).1.sub (A.integrable_discountedPayoff P hk i))
      (integrable_const (Real.exp (-k * (T : ℝ)))) hb
    simpa only [Pi.sub_apply, integral_const, probReal_univ, one_smul] using h
  exact (sub_le_sub_left hle _).trans hgap

end StoppedPayoffFamily

end AmericanPut.Stochastic
