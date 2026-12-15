import AmericanPut.Boundary

/-! # Black–Scholes parameters and exercise-boundary conditions with dividends -/

namespace AmericanPut.Dividends

open Filter Set
open scoped Topology

/-- Black–Scholes parameters with a constant nonnegative continuous dividend yield. -/
structure Parameters extends AmericanPut.Parameters where
  dividend : ℝ
  dividend_nonneg : 0 ≤ dividend

/-- The diffusion coefficient in log-stock coordinates. -/
noncomputable def diffusionTimeScale (p : Parameters) : ℝ := p.volatility ^ 2 / 2

theorem diffusionTimeScale_pos (p : Parameters) : 0 < diffusionTimeScale p :=
  div_pos (sq_pos_of_pos p.volatility_pos) (by norm_num)

/-- The drift in log-stock coordinates. -/
noncomputable def drift (p : Parameters) : ℝ := p.rate - p.dividend - diffusionTimeScale p

/-- The positive root of the characteristic equation for a decaying perpetual price. -/
noncomputable def perpetualExponent (p : Parameters) : ℝ :=
  (drift p + Real.sqrt (drift p ^ 2 + 4 * diffusionTimeScale p * p.rate)) /
    (2 * diffusionTimeScale p)

theorem perpetualExponent_pos (p : Parameters) : 0 < perpetualExponent p := by
  have hdisc : drift p ^ 2 < drift p ^ 2 + 4 * diffusionTimeScale p * p.rate :=
    lt_add_of_pos_right _ (by positivity [diffusionTimeScale_pos p, p.rate_pos])
  have hs := Real.sqrt_lt_sqrt (sq_nonneg (drift p)) hdisc
  rw [Real.sqrt_sq_eq_abs] at hs
  unfold perpetualExponent
  exact div_pos (by linarith [neg_abs_le (drift p)]) (by positivity [diffusionTimeScale_pos p])

theorem perpetualExponent_equation (p : Parameters) :
    diffusionTimeScale p * perpetualExponent p ^ 2 -
      drift p * perpetualExponent p - p.rate = 0 := by
  have ha := diffusionTimeScale_pos p
  have hd : 0 ≤ drift p ^ 2 + 4 * diffusionTimeScale p * p.rate := by
    positivity [p.rate_pos]
  let s := Real.sqrt (drift p ^ 2 + 4 * diffusionTimeScale p * p.rate)
  have hs : s ^ 2 = drift p ^ 2 + 4 * diffusionTimeScale p * p.rate := Real.sq_sqrt hd
  change diffusionTimeScale p * ((drift p + s) / (2 * diffusionTimeScale p)) ^ 2 -
    drift p * ((drift p + s) / (2 * diffusionTimeScale p)) - p.rate = 0
  field_simp [ha.ne']
  linear_combination hs

/-- The exercise level for a perpetual put. -/
noncomputable def perpetualBoundary (p : Parameters) : ℝ :=
  p.strike * (perpetualExponent p / (1 + perpetualExponent p))

theorem perpetualBoundary_pos (p : Parameters) : 0 < perpetualBoundary p :=
  mul_pos p.strike_pos
    (div_pos (perpetualExponent_pos p) (by positivity [perpetualExponent_pos p]))

theorem perpetualBoundary_lt_strike (p : Parameters) : perpetualBoundary p < p.strike := by
  unfold perpetualBoundary
  have hratio :
      perpetualExponent p / (1 + perpetualExponent p) < 1 := by
    apply (div_lt_iff₀ (by positivity [perpetualExponent_pos p])).2
    linarith
  simpa only [mul_one] using mul_lt_mul_of_pos_left hratio p.strike_pos

theorem perpetualBoundary_discountedExerciseRate (p : Parameters) :
    p.rate * p.strike - p.dividend * perpetualBoundary p =
      diffusionTimeScale p * perpetualExponent p * p.strike := by
  have hden : 0 < 1 + perpetualExponent p := by positivity [perpetualExponent_pos p]
  have hroot := perpetualExponent_equation p
  unfold drift at hroot
  unfold perpetualBoundary
  field_simp [hden.ne']
  linear_combination -p.strike * hroot

/-- The limiting exercise level as the remaining time decreases to zero. -/
noncomputable def expiryBoundaryLimit (p : Parameters) : ℝ :=
  if p.dividend ≤ p.rate then p.strike else p.rate * p.strike / p.dividend

theorem expiryBoundaryLimit_pos (p : Parameters) : 0 < expiryBoundaryLimit p := by
  unfold expiryBoundaryLimit
  split
  · exact p.strike_pos
  · rename_i h
    exact div_pos (mul_pos p.rate_pos p.strike_pos) (p.rate_pos.trans (lt_of_not_ge h))

/-- The boundary conditions used in the dividend heat-coordinate reduction.
At expiry the contact threshold and the right limit can differ. -/
structure IsExerciseBoundary (p : Parameters) (b : ℝ → ℝ) : Prop where
  antitone : AntitoneOn b (Ici 0)
  continuous : ∀ t > 0, ContinuousAt b t
  atExpiry : b 0 = p.strike
  expiryLimit : Tendsto b (𝓝[>] 0) (𝓝 (expiryBoundaryLimit p))
  interior : ∀ t > 0, b t ∈ Ioo 0 p.strike
  perpetual : Tendsto b atTop (𝓝 (perpetualBoundary p))

theorem IsExerciseBoundary.lower {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 ≤ t) : perpetualBoundary p ≤ b t := by
  apply le_of_tendsto hb.perpetual
  filter_upwards [eventually_ge_atTop t] with u hu
  exact hb.antitone ht (ht.trans hu) hu

theorem IsExerciseBoundary.upper {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) : b t ≤ expiryBoundaryLimit p := by
  apply ge_of_tendsto hb.expiryLimit
  filter_upwards [Ioo_mem_nhdsGT ht] with u hu
  exact hb.antitone hu.1.le ht.le hu.2.le

theorem IsExerciseBoundary.perpetual_le_expiry {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : perpetualBoundary p ≤ expiryBoundaryLimit p :=
  (hb.lower zero_le_one).trans (hb.upper one_pos)

/-- Positive maturities at which the chosen spot is in continuation. -/
def continuationMaturities (b : ℝ → ℝ) (stock : ℝ) : Set ℝ :=
  {t | 0 < t ∧ b t < stock}

theorem isOpen_continuationMaturities {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (stock : ℝ) : IsOpen (continuationMaturities b stock) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  exact inter_mem (Ioi_mem_nhds ht.1) ((hb.continuous _ ht.1).preimage_mem_nhds (Iio_mem_nhds ht.2))

theorem convex_continuationMaturities {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (stock : ℝ) : Convex ℝ (continuationMaturities b stock) := by
  apply (show IsUpperSet (continuationMaturities b stock) from ?_).ordConnected.convex
  intro s t hst hs
  exact ⟨hs.1.trans_le hst, (hb.antitone hs.1.le (hs.1.le.trans hst) hst).trans_lt hs.2⟩

theorem eventually_mem_continuationMaturities {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {stock : ℝ} (hs : perpetualBoundary p < stock) :
    ∀ᶠ t in atTop, t ∈ continuationMaturities b stock := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hb.perpetual.eventually (Iio_mem_nhds hs)] with t ht hstock
  exact ⟨ht, hstock⟩

theorem continuationMaturities_nonempty_iff {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {stock : ℝ} :
    (continuationMaturities b stock).Nonempty ↔ perpetualBoundary p < stock := by
  constructor
  · rintro ⟨t, ht⟩
    exact (hb.lower ht.1.le).trans_lt ht.2
  · exact fun hs ↦ (eventually_mem_continuationMaturities hb hs).exists

end AmericanPut.Dividends
