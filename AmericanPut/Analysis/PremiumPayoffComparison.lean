import AmericanPut.Analysis.LeftMovingHeatBoundary
import AmericanPut.Analysis.PremiumSmoothFit

/-!
# The exercise-premium price dominates the payoff

Compare spatial difference quotients in the continuation region. Smooth
fit and the short-time slope estimate control their values at the moving
boundary. The heat maximum principle then yields the payoff inequality.
-/

namespace AmericanPut

open Analysis Filter MeasureTheory Set
open scoped Topology

private theorem logBoundary_at_zero {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : logBoundary p b 0 = 0 := by
  simp [logBoundary, hb.expiry, p.strike_pos.ne']

private theorem continuousOn_heatPremiumExcess {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) :
    ContinuousOn (fun z : ℝ × ℝ ↦ normalizedPremiumExcess p b z.1 z.2)
      (Ici 0 ×ˢ (univ : Set ℝ)) := by
  have h₁ : Continuous (fun z : ℝ × ℝ ↦ Real.exp (-z.1 - rho p * z.2)) := by fun_prop
  have h₂ : Continuous (fun z : ℝ × ℝ ↦ 1 - Real.exp (-(1 + rho p) * z.2)) := by fun_prop
  exact (h₁.continuousOn.mul (continuousOn_heatPremiumPutWithExpiry hb)).sub h₂.continuousOn

private theorem normalizedPremiumExcess_eq_zero_of_logBoundary_le {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (ht : 0 ≤ t) (hx : logBoundary p b t ≤ x) :
    normalizedPremiumExcess p b t x = 0 := by
  rw [normalizedPremiumExcess, heatPremiumPutWithExpiry_eq_payoff_of_logBoundary_le hb ht hx]
  unfold heatPayoff
  have hc := (logBoundary_mem_Icc hb ht).1.trans hx
  rw [max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (one_add_rho_pos p).le) hc))),
    ← mul_assoc, ← Real.exp_add, show -t - rho p * x + (t + rho p * x) = 0 by ring]
  simp

private theorem deriv_normalizedPremiumExcess_at_boundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) :
    deriv (normalizedPremiumExcess p b t) (logBoundary p b t) = 0 := by
  let a := logBoundary p b t
  have h := (hasDerivAt_const a (0 : ℝ)).hasDerivWithinAt (s := Ici a)
  have h' := h.congr_of_mem (fun x hx ↦
    normalizedPremiumExcess_eq_zero_of_logBoundary_le hb ht.le (show a ≤ x from hx)) self_mem_Ici
  have hunique := uniqueDiffWithinAt_Ici a
  exact (((differentiableAt_normalizedPremiumExcess hb ht a).hasDerivAt.hasDerivWithinAt
    (s := Ici a)).derivWithin hunique).symm.trans (h'.derivWithin hunique)

set_option maxHeartbeats 700000 in
private theorem uniform_upper_excess_slope_at_boundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) T, ∀ h ∈ Icc (0 : ℝ) η,
      deriv (normalizedPremiumExcess p b t) (logBoundary p b t - h) ≤ ε := by
  obtain ⟨C, hC, hCsqrt⟩ := deriv_normalizedPremiumExcess_le_sqrt hb
  let τ := min 1 ((ε / (C + 1)) ^ 2)
  have hτ : 0 < τ := lt_min zero_lt_one (by positivity)
  have hsmall {t : ℝ} (ht : 0 < t) (htt : t ≤ τ) : C * Real.sqrt t ≤ ε := by
    have hp : 0 ≤ ε / (C + 1) := by positivity
    have ht' := Real.sqrt_le_sqrt (htt.trans (min_le_right 1 ((ε / (C + 1)) ^ 2)))
    rw [Real.sqrt_sq hp] at ht'
    have hC1 : 0 < C + 1 := by linarith
    refine (mul_le_mul_of_nonneg_left ht' hC).trans ?_
    calc
      _ ≤ (C + 1) * (ε / (C + 1)) := mul_le_mul_of_nonneg_right (by linarith) hp
      _ = ε := by field_simp
  let K := Icc τ T ×ˢ Icc (0 : ℝ) 1
  let D := fun z : ℝ × ℝ ↦ deriv (normalizedPremiumExcess p b z.1) (extendedLogBoundary p b z.1 - z.2)
  have hD : ContinuousOn D K := by
    intro z hz
    have hpos : 0 < z.1 := hτ.trans_le hz.1.1
    have hmap : Continuous (fun q : ℝ × ℝ ↦ (q.1, extendedLogBoundary p b q.1 - q.2)) :=
      continuous_fst.prodMk (((continuous_extendedLogBoundary hb).comp continuous_fst).sub continuous_snd)
    exact ((continuousAt_deriv_normalizedPremiumExcess hb hpos
      (extendedLogBoundary p b z.1 - z.2)).comp (x := z) hmap.continuousAt).continuousWithinAt
  obtain ⟨η₀, hη₀, hη⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hD) ε hε
  let η := min 1 (η₀ / 2)
  have hηpos : 0 < η := lt_min zero_lt_one (half_pos hη₀)
  refine ⟨η, ⟨hηpos, min_le_left _ _⟩, fun t ht h hh ↦ ?_⟩
  have hh₁ : h ≤ 1 := hh.2.trans (min_le_left _ _)
  by_cases htτ : t ≤ τ
  · have hx := logBoundary_mem_Icc hb ht.1.le
    exact (hCsqrt t ⟨ht.1, htτ.trans (min_le_left _ _)⟩ _
      ⟨by linarith [hx.1], by linarith [hx.2, hh.1]⟩).trans (hsmall ht.1 htτ)
  · have hy : (t, h) ∈ K := ⟨⟨(lt_of_not_ge htτ).le, ht.2⟩, ⟨hh.1, hh₁⟩⟩
    have hy₀ : (t, (0 : ℝ)) ∈ K := ⟨hy.1, ⟨le_rfl, zero_le_one⟩⟩
    have hdist : dist ((t, h) : ℝ × ℝ) (t, 0) < η₀ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero, abs_of_nonneg hh.1]
      exact (hh.2.trans (min_le_right _ _)).trans_lt (by linarith)
    have hchange := hη _ hy _ hy₀ hdist
    have hzero : D (t, 0) = 0 := by
      simpa [D, extendedLogBoundary_eq p b ht.1.le] using deriv_normalizedPremiumExcess_at_boundary hb ht.1
    rw [Real.dist_eq, hzero, sub_zero] at hchange
    exact (le_abs_self _).trans (by simpa [D, extendedLogBoundary_eq p b ht.1.le] using hchange.le)

private theorem heat_exp_time_sub_space (t x : ℝ) :
    LocalHeatEquation (fun s y ↦ Real.exp (s - y)) t x := by
  have hspace y : HasDerivAt (fun y : ℝ ↦ Real.exp (t - y)) (-Real.exp (t - y)) y := by
    simpa only [id_eq, mul_neg, mul_one] using (((hasDerivAt_id y).const_sub t).exp)
  refine ⟨Eventually.of_forall fun y ↦ (hspace y).differentiableAt,
    -Real.exp (t - x), Real.exp (t - x), ?_, hspace x, ?_⟩
  · simpa only [id_eq, mul_one] using (((hasDerivAt_id t).sub_const x).exp)
  · rw [show deriv (fun y : ℝ ↦ Real.exp (t - y)) = fun y ↦ -Real.exp (t - y) from
      funext fun y ↦ (hspace y).deriv]
    simpa only [neg_neg, Pi.neg_def] using (hspace x).neg

private theorem normalizedPremiumExcess_at_expiry_of_nonpos (p : Parameters) (b : ℝ → ℝ)
    {x : ℝ} (hx : x ≤ 0) :
    normalizedPremiumExcess p b 0 x = Real.exp (-(1 + rho p) * x) - 1 := by
  rw [normalizedPremiumExcess, heatPremiumPutWithExpiry_zero, heatPayoff_zero_of_nonpos hx]
  ring

private theorem excess_exp_difference {p : Parameters} {b : ℝ → ℝ} (t x h : ℝ) :
    Real.exp (t + rho p * (x - h)) *
        (normalizedPremiumExcess p b t x - normalizedPremiumExcess p b t (x - h)) =
      Real.exp (-rho p * h) * heatPremiumPutWithExpiry p b t x -
        heatPremiumPutWithExpiry p b t (x - h) +
        (Real.exp (-rho p * h) - Real.exp h) * Real.exp (t - x) := by
  unfold normalizedPremiumExcess
  ring_nf
  simp only [← Real.exp_add]
  ring_nf
  simp only [Real.exp_zero, one_mul]

private theorem boundary_excess_difference_le {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {T ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Ioc (0 : ℝ) 1, ∀ h ∈ Ioc (0 : ℝ) η, ∀ t ∈ Icc (0 : ℝ) T,
      normalizedPremiumExcess p b t (logBoundary p b t) -
      normalizedPremiumExcess p b t (logBoundary p b t - h) ≤ ε * h := by
  obtain ⟨η, hη, hSlope⟩ := uniform_upper_excess_slope_at_boundary hb T hε
  refine ⟨η, hη, fun h hh t ht ↦ ?_⟩
  let a := logBoundary p b t
  rcases ht.1.eq_or_lt with hr | hr
  · subst t
    have ha : a = 0 := logBoundary_at_zero hb
    rw [show logBoundary p b 0 = 0 from ha,
      normalizedPremiumExcess_at_expiry_of_nonpos p b le_rfl,
      normalizedPremiumExcess_at_expiry_of_nonpos p b (sub_nonpos.mpr hh.1.le)]
    have he : 0 ≤ -(1 + rho p) * ((0 : ℝ) - h) := by
      rw [zero_sub, neg_mul_neg]
      exact mul_nonneg (one_add_rho_pos p).le hh.1.le
    have h₁ := Real.one_le_exp_iff.mpr he
    simp only [mul_zero, Real.exp_zero]
    linarith only [h₁, mul_pos hε hh.1]
  have hx x : DifferentiableAt ℝ (normalizedPremiumExcess p b t) x :=
    differentiableAt_normalizedPremiumExcess hb hr _
  obtain ⟨y, hy, hsec⟩ := exists_deriv_eq_slope (normalizedPremiumExcess p b t)
    (show a - h < a by linarith [hh.1])
    (fun x _ ↦ (hx x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hx x).differentiableWithinAt)
  have hy' : a - y ∈ Icc (0 : ℝ) η := ⟨by linarith [hy.2], by linarith [hy.1, hh.2]⟩
  have hs := hSlope t ⟨hr, ht.2⟩ _ hy'
  rw [show logBoundary p b t - (a - y) = y by dsimp [a]; ring, hsec,
    show a - (a - h) = h by ring] at hs
  exact (div_le_iff₀ hh.1).mp hs

private theorem heatPremiumPutWithExpiry_nonneg {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (t x : ℝ) : 0 ≤ heatPremiumPutWithExpiry p b t x := by
  by_cases ht : 0 < t
  · simpa [heatPremiumPutWithExpiry, ht] using heatPremiumPut_nonneg hb ht x
  · simpa [heatPremiumPutWithExpiry, ht] using heatPayoff_nonneg p 0 x

private theorem heatPremiumPutWithExpiry_le_exp {p : Parameters} {b : ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    heatPremiumPutWithExpiry p b t x ≤ Real.exp (t + rho p * x) := by
  rcases ht.eq_or_lt with h | h
  · simpa [← h] using heatPayoff_le_exp p 0 x
  · simpa [heatPremiumPutWithExpiry, h] using heatPremiumPut_le_exp b ht x

set_option maxHeartbeats 900000 in
private theorem upper_excess_difference_quotient {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ h ∈ Ioc (0 : ℝ) η, ∀ t ∈ Icc (0 : ℝ) T, ∀ x ≤ logBoundary p b t,
      normalizedPremiumExcess p b t x - normalizedPremiumExcess p b t (x - h) ≤
        ε * h * Real.exp ((1 + rho p) * (mu p - x) + 2 * |rho p|) := by
  obtain ⟨η, hη, hSlope⟩ := boundary_excess_difference_le hb (T := T) hε
  refine ⟨η, hη.1, fun h hh ↦ ?_⟩
  let a := logBoundary p b
  let U := heatPremiumPutWithExpiry p b
  let q := normalizedPremiumExcess p b
  let A := Real.exp (-rho p * h)
  let C := Real.exp ((1 + rho p) * mu p + |rho p|)
  let V := fun z : ℝ × ℝ ↦
    A * U z.1 z.2 - U z.1 (z.2 - h) + (A - Real.exp h - ε * h * C) * Real.exp (z.1 - z.2)
  have hα := one_add_rho_pos p
  have hεh : 0 ≤ ε * h := (mul_pos hε hh.1).le
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hρ : |rho p * h| ≤ |rho p| := by
    rw [abs_mul, abs_of_nonneg hh.1.le]
    exact mul_le_of_le_one_right (abs_nonneg _) (hh.2.trans hη.2)
  have hV (t x : ℝ) : V (t, x) =
      Real.exp (t + rho p * (x - h)) * (q t x - q t (x - h)) -
        ε * h * C * Real.exp (t - x) := by
    dsimp only [q]
    rw [excess_exp_difference]
    unfold V A U
    ring
  have ha : ContinuousOn a (Ici (0 : ℝ)) :=
    (continuous_extendedLogBoundary hb).continuousOn.congr (fun _ ht ↦ (extendedLogBoundary_eq p b ht).symm)
  have haM t (ht : 0 ≤ t) : a t ≤ mu p := (logBoundary_mem_Icc hb ht).2
  have hUc := continuousOn_heatPremiumPutWithExpiry hb
  have hVs : ContinuousOn V (Ici 0 ×ˢ (univ : Set ℝ)) := by
    have hmap : Continuous (fun z : ℝ × ℝ ↦ (z.1, z.2 - h)) := by fun_prop
    have hshift := hUc.comp hmap.continuousOn
      (show MapsTo _ (Ici 0 ×ˢ (univ : Set ℝ)) (Ici 0 ×ˢ (univ : Set ℝ)) from
        fun z hz ↦ ⟨hz.1, mem_univ _⟩)
    have hE : Continuous (fun z : ℝ × ℝ ↦ Real.exp (z.1 - z.2)) := by fun_prop
    exact ((hUc.const_mul A).sub hshift).add (hE.continuousOn.const_mul _)
  have hV₀ x (hx : x ≤ a 0) : V (0, x) ≤ 0 := by
    have hx₀ : x ≤ 0 := (show a 0 = 0 from logBoundary_at_zero hb) ▸ hx
    have hx₁ : x - h ≤ 0 := (sub_le_self _ hh.1.le).trans hx₀
    have hdiff : q 0 x - q 0 (x - h) ≤ 0 := by
      dsimp [q]
      rw [normalizedPremiumExcess_at_expiry_of_nonpos p b hx₀, normalizedPremiumExcess_at_expiry_of_nonpos p b hx₁]
      exact sub_nonpos.mpr (sub_le_sub_right
        (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hα.le hh.1.le])) _)
    rw [hV]
    exact sub_nonpos_of_le ((mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hdiff).trans
      (mul_nonneg (mul_nonneg hεh hC) (Real.exp_pos _).le))
  have hVedge t (ht : t ∈ Icc (0 : ℝ) T) : V (t, a t) ≤ 0 := by
    have hweight : Real.exp (t + rho p * (a t - h)) ≤ C * Real.exp (t - a t) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left (haM t ht.1) hα.le, (neg_le_abs _).trans hρ]
    rw [hV]
    apply sub_nonpos.mpr
    refine (mul_le_mul_of_nonneg_left (hSlope h hh t ht) (Real.exp_pos _).le).trans ?_
    rw [show ε * h * C * Real.exp (t - a t) = (C * Real.exp (t - a t)) * (ε * h) by ring]
    exact mul_le_mul_of_nonneg_right hweight hεh
  have hcoef : A - Real.exp h - ε * h * C ≤ 0 := by
    have hA : A ≤ Real.exp h := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hα.le hh.1.le])
    exact sub_nonpos_of_le ((sub_nonpos.mpr hA).trans (mul_nonneg hεh hC))
  have hVgrowth S (_ : 0 ≤ S) :
      ∃ C' : ℝ, ∀ t ∈ Icc (0 : ℝ) S, ∀ x ≤ a t, V (t, x) ≤ C' * Real.exp (-x) := by
    refine ⟨A * Real.exp (S + (1 + rho p) * mu p), fun t ht x hx ↦ ?_⟩
    have hE : Real.exp (t + rho p * x) ≤ Real.exp (S + (1 + rho p) * mu p) * Real.exp (-x) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith only [ht.2, mul_le_mul_of_nonneg_left (hx.trans (haM t ht.1)) hα.le]
    have hv : V (t, x) ≤ A * U t x := by
      unfold V
      linarith only [heatPremiumPutWithExpiry_nonneg hb t (x - h),
        mul_nonpos_of_nonpos_of_nonneg hcoef (Real.exp_pos (t - x)).le]
    refine hv.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((heatPremiumPutWithExpiry_le_exp ht.1 x).trans hE) (Real.exp_pos _).le
  have hVheat t (ht : 0 < t) x (hx : x < a t) :
      LocalHeatEquation (fun s y ↦ V (s, y)) t x := by
    have h₁ := localHeatEquation_heatPremiumPutWithExpiry_of_lt_logBoundary hb ht hx
    have h₂ := localHeatEquation_heatPremiumPutWithExpiry_of_lt_logBoundary hb ht
      (show x + -h < a t by linarith [hh.1])
    simpa only [V, U, sub_eq_add_neg] using
      (((h₁.const_mul A).sub (h₂.shift_space (-h))).add
        ((heat_exp_time_sub_space t x).const_mul (A - Real.exp h - ε * h * C)))
  intro t ht x hx
  have hnonpos := heat_nonpos_of_moving_left_boundary ha haM
    (hVs.mono fun _ hz ↦ ⟨hz.1, mem_univ _⟩)
    hV₀ hVedge hVgrowth (fun s hs y hy ↦ (hVheat s hs y hy).2) ht.1 ht.2 hx
  rw [hV, sub_nonpos] at hnonpos
  have hpost : q t x - q t (x - h) ≤ ε * h * C * Real.exp (t - x) / Real.exp (t + rho p * (x - h)) :=
    (le_div_iff₀ (Real.exp_pos (t + rho p * (x - h)))).mpr (by rw [mul_comm]; exact hnonpos)
  calc
    q t x - q t (x - h) ≤ ε * h * C * Real.exp (t - x) / Real.exp (t + rho p * (x - h)) := hpost
    _ = ε * h * Real.exp ((1 + rho p) * (mu p - x) + |rho p| + rho p * h) := by
      dsimp only [C]
      rw [mul_div_assoc, ← Real.exp_sub, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [(le_abs_self _).trans hρ])) hεh

private theorem deriv_normalizedPremiumExcess_nonpos {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (ht : 0 < t) (hx : x ≤ logBoundary p b t) :
    deriv (normalizedPremiumExcess p b t) x ≤ 0 := by
  let D := Real.exp ((1 + rho p) * (mu p - x) + 2 * |rho p|)
  have hD : 0 < D := Real.exp_pos _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨η, hη, hdiff⟩ := upper_excess_difference_quotient hb t (div_pos hε hD)
  have htend := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (differentiableAt_normalizedPremiumExcess hb ht x).hasDerivAt).1
  apply le_of_tendsto htend
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (sub_lt_self x hη)),
    self_mem_nhdsWithin (s := Iio x)] with y hy₁ hy₂
  have hpos : 0 < x - y := sub_pos.mpr hy₂
  have hle : x - y ≤ η := by linarith [show x - η < y from hy₁]
  have hs := hdiff (x - y) ⟨hpos, hle⟩ t ⟨ht.le, le_rfl⟩ x hx
  change normalizedPremiumExcess p b t x - normalizedPremiumExcess p b t (x - (x - y)) ≤
    (ε / D) * (x - y) * D at hs
  rw [sub_sub_cancel, show ε / D * (x - y) * D = ε * (x - y) by field_simp] at hs
  rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hy₂)]
  linarith only [hs]

private theorem normalizedPremiumExcess_nonneg {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 ≤ normalizedPremiumExcess p b t x := by
  let a := logBoundary p b t
  by_cases hx : a ≤ x
  · rw [normalizedPremiumExcess_eq_zero_of_logBoundary_le hb ht.le hx]
  · have hd y : DifferentiableAt ℝ (normalizedPremiumExcess p b t) y :=
      differentiableAt_normalizedPremiumExcess hb ht y
    have ha : x < a := lt_of_not_ge hx
    obtain ⟨y, hy, hsec⟩ := exists_deriv_eq_slope (normalizedPremiumExcess p b t) ha
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd y).differentiableWithinAt)
    have hD := deriv_normalizedPremiumExcess_nonpos hb ht hy.2.le
    rw [hsec, show normalizedPremiumExcess p b t a = 0 from
      normalizedPremiumExcess_eq_zero_of_logBoundary_le hb ht.le le_rfl] at hD
    linarith only [(div_le_iff₀ (sub_pos.mpr ha)).mp hD]

/-- The exact exercise premium with continuity and monotonicity of the
boundary already forces the associated price to dominate the payoff. -/
theorem heatPayoff_le_heatPremiumPutWithExpiry {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    heatPayoff p t x ≤ heatPremiumPutWithExpiry p b t x := by
  rcases ht.eq_or_lt with ht₀ | ht'
  · simp [← ht₀]
  have hq := normalizedPremiumExcess_nonneg hb ht' x
  rw [normalizedPremiumExcess, sub_nonneg] at hq
  have hq' := mul_le_mul_of_nonneg_left hq (Real.exp_pos (t + rho p * x)).le
  rw [← mul_assoc, ← Real.exp_add,
    show t + rho p * x + (-t - rho p * x) = 0 by ring, Real.exp_zero, one_mul] at hq'
  unfold heatPayoff
  rcases le_total 0 (1 - Real.exp (-(1 + rho p) * x)) with hx | hx
  · simpa only [max_eq_left hx] using hq'
  · simpa only [max_eq_right hx, mul_zero] using heatPremiumPutWithExpiry_nonneg hb t x

end AmericanPut
