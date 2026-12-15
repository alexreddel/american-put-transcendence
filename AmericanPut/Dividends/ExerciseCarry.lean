import AmericanPut.Analysis.HeatGaussianTail
import AmericanPut.Dividends.BoundaryCoordinates
import AmericanPut.Dividends.Premium

/-! # Strict carry at the exercise boundary -/

namespace AmericanPut.Dividends

open MeasureTheory ProbabilityTheory Set

private theorem discountedLinear_le_europeanPut (p : Parameters) {stock time : ℝ}
    (hstock : 0 < stock) (htime : 0 < time) :
    p.strike * Real.exp (-p.rate * time) - stock * Real.exp (-p.dividend * time) ≤
      europeanPut p stock time := by
  let t := diffusionTimeScale p * time
  let m := logStockMean p stock time
  have ht : 0 < t := mul_pos (diffusionTimeScale_pos p) htime
  have hG : Integrable (fun y ↦ heatGaussian t (y - m)) := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using integrable_exp_mul_heatGaussian ht 0 m
  have hE : Integrable (fun y ↦ Real.exp y * heatGaussian t (y - m)) := by
    simpa only [one_mul] using integrable_exp_mul_heatGaussian ht 1 m
  have hLow : Integrable (fun y ↦ (p.strike - p.strike * Real.exp y) * heatGaussian t (y - m)) := by
    simp_rw [sub_mul, mul_assoc]
    exact (hG.const_mul _).sub (hE.const_mul _)
  have hUp : Integrable (fun y ↦ max (p.strike - p.strike * Real.exp y) 0 * heatGaussian t (y - m)) := by
    refine ((hG.const_mul p.strike).mono' (by unfold heatGaussian; fun_prop) ?_)
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (heatGaussian_nonneg _ _))]
    exact mul_le_mul_of_nonneg_right
      (max_le (sub_le_self _ (mul_nonneg p.strike_pos.le (Real.exp_pos _).le)) p.strike_pos.le)
      (heatGaussian_nonneg _ _)
  have hInt : (∫ y, (p.strike - p.strike * Real.exp y) * heatGaussian t (y - m)) =
      p.strike - p.strike * Real.exp (m + t) := by
    simp_rw [sub_mul, mul_assoc]
    rw [integral_sub (hG.const_mul _) (hE.const_mul _), integral_const_mul, integral_const_mul,
      integral_heatGaussian ht]
    simpa only [one_mul, one_pow, mul_one] using
      congrArg (fun x ↦ p.strike * 1 - p.strike * x) (integral_exp_mul_heatGaussian ht 1 m)
  rw [europeanPut_eq_heatIntegral p hstock htime]
  change _ ≤ Real.exp (-p.rate * time) *
    (∫ y : ℝ, max (p.strike - p.strike * Real.exp y) 0 * heatGaussian t (y - m))
  have hcast : p.strike * Real.exp (-p.rate * time) - stock * Real.exp (-p.dividend * time) =
      Real.exp (-p.rate * time) * (p.strike - p.strike * Real.exp (m + t)) := by
    rw [mul_sub, mul_comm (Real.exp (-p.rate * time)) p.strike, mul_left_comm, ← Real.exp_add]
    have harg : -p.rate * time + (m + t) = Real.log (stock / p.strike) + -p.dividend * time := by
      unfold m t logStockMean drift
      ring
    rw [harg, Real.exp_add, Real.exp_log (div_pos hstock p.strike_pos), ← mul_assoc,
      mul_div_cancel₀ _ p.strike_pos.ne']
  rw [hcast, ← hInt]
  exact mul_le_mul_of_nonneg_left (integral_mono hLow hUp (fun y ↦
    mul_le_mul_of_nonneg_right (le_max_left _ _) (heatGaussian_nonneg _ _))) (Real.exp_pos _).le

private theorem exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 := by
  rw [Real.exp_neg]
  calc
    _ ≤ (1 + x)⁻¹ := (inv_le_inv₀ (Real.exp_pos x) (by linarith : 0 < 1 + x)).2
      (by linarith [Real.add_one_le_exp x])
    _ ≤ _ := by
      rw [← one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 1 + x)]
      nlinarith [mul_nonneg hx (sq_nonneg x)]

private theorem d₂_same_stock (p : Parameters) {stock s : ℝ} (hstock : 0 < stock) (hs : 0 ≤ s) :
    d₂ p stock stock s = drift p / p.volatility * Real.sqrt s := by
  rcases hs.eq_or_lt with he | hs
  · subst s
    simp [d₂]
  · rw [d₂, div_self hstock.ne', Real.log_one, zero_add,
      show drift p * s = drift p * (Real.sqrt s) ^ 2 by rw [Real.sq_sqrt hs.le]]
    field_simp [p.volatility_pos.ne', (Real.sqrt_pos.2 hs).ne']

private theorem cdf_difference_lower_bound {a b M k : ℝ}
    (hab : a ≤ b) (ha : -M ≤ a) (hb : b ≤ M)
    (hk : ∀ y ∈ Icc (-M) M, k ≤ gaussianPDFReal 0 1 y) :
    k * (b - a) ≤ normalCDF b - normalCDF a := by
  have hG : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_normalCDF x)
    (hG.intervalIntegrable a b), mul_comm k, ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono_on hab intervalIntegrable_const (hG.intervalIntegrable a b)
    (fun y hy ↦ hk y ⟨ha.trans hy.1, hy.2.trans hb⟩)

private theorem constant_cap_premium_lower (p : Parameters) {stock : ℝ}
    (hstock : 0 < stock) (hq : p.rate < p.dividend)
    (hcap : p.dividend * stock = p.rate * p.strike) :
    ∃ A > 0, ∀ s ∈ Icc (0 : ℝ) 1, A * Real.sqrt s ≤ exercisePremiumDensity p stock stock s := by
  let M := |drift p / p.volatility| + p.volatility
  have hM : 0 < M := add_pos_of_nonneg_of_pos (abs_nonneg _) p.volatility_pos
  have hG : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  obtain ⟨x, hx, hmin⟩ := (isCompact_Icc : IsCompact (Icc (-M) M)).exists_isMinOn
    ⟨0, by constructor <;> linarith⟩ hG.continuousOn
  let k := gaussianPDFReal 0 1 x
  have hk : 0 < k := gaussianPDFReal_pos _ _ _ one_ne_zero
  let A := p.rate * p.strike * Real.exp (-p.rate) * k * p.volatility
  refine ⟨A, by dsimp [A]; positivity [p.rate_pos, p.strike_pos, p.volatility_pos], ?_⟩
  intro s hs
  have hroot : Real.sqrt s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs.2
  have h₂ : ‖d₂ p stock stock s‖ ≤ |drift p / p.volatility| := by
    rw [d₂_same_stock p hstock hs.1, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) hroot
  have h₁ : d₁ p stock stock s ≤ M := by
    unfold d₁ M
    exact add_le_add ((by simpa only [Real.norm_eq_abs] using h₂ : |d₂ p stock stock s| ≤ _).trans'
      (le_abs_self _)) (mul_le_of_le_one_right p.volatility_pos.le hroot)
  have h₂' : -d₂ p stock stock s ≤ M := by
    have h := (neg_le_abs (d₂ p stock stock s)).trans (by simpa only [Real.norm_eq_abs] using h₂)
    exact h.trans (le_add_of_nonneg_right p.volatility_pos.le)
  have hdiff := cdf_difference_lower_bound
    (a := -d₁ p stock stock s) (b := -d₂ p stock stock s) (M := M) (k := k)
    (neg_le_neg (le_add_of_nonneg_right (mul_nonneg p.volatility_pos.le (Real.sqrt_nonneg _))))
    (neg_le_neg h₁) h₂' hmin
  rw [show -d₂ p stock stock s - -d₁ p stock stock s = p.volatility * Real.sqrt s by unfold d₁; ring] at hdiff
  have hDisc : Real.exp (-p.dividend * s) ≤ Real.exp (-p.rate * s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hq.le) hs.1)
  have hΦ : 0 ≤ normalCDF (-d₁ p stock stock s) := by
    rw [normalCDF_eq_integral]
    exact integral_nonneg (gaussianPDFReal_nonneg _ _)
  have hExp : Real.exp (-p.rate) ≤ Real.exp (-p.rate * s) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hs.2 p.rate_pos.le])
  have hp : 0 ≤ p.rate * p.strike := (mul_pos p.rate_pos p.strike_pos).le
  unfold exercisePremiumDensity
  rw [hcap, ← mul_sub]
  calc
    A * Real.sqrt s = (p.rate * p.strike) * (Real.exp (-p.rate) * (k * (p.volatility * Real.sqrt s))) := by
      unfold A
      ring
    _ ≤ (p.rate * p.strike) * (Real.exp (-p.rate * s) *
        (normalCDF (-d₂ p stock stock s) - normalCDF (-d₁ p stock stock s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hExp hdiff
        (mul_nonneg hk.le (mul_nonneg p.volatility_pos.le (Real.sqrt_nonneg _))) (Real.exp_nonneg _)) hp
    _ ≤ _ := by
      rw [mul_sub]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_right hDisc hΦ) _) hp

private theorem continuousOn_constant_boundary_density (p : Parameters) {stock : ℝ} (hstock : 0 < stock) :
    ContinuousOn (fun s ↦ exercisePremiumDensity p stock stock s) (Ici 0) := by
  have hΦ : Continuous normalCDF := continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_normalCDF x).continuousAt
  apply ContinuousOn.congr (f := fun s ↦
    p.rate * p.strike * (Real.exp (-p.rate * s) * normalCDF (-(drift p / p.volatility * Real.sqrt s))) -
      p.dividend * stock * (Real.exp (-p.dividend * s) *
        normalCDF (-(drift p / p.volatility * Real.sqrt s + p.volatility * Real.sqrt s))))
  · apply Continuous.continuousOn
    fun_prop
  · intro s hs
    simp [exercisePremiumDensity, d₁, d₂_same_stock p hstock hs]

private theorem constant_cap_european_lower (p : Parameters) {stock t : ℝ}
    (hstock : 0 < stock) (ht : 0 < t) (hcap : p.dividend * stock = p.rate * p.strike) :
    p.strike - stock - stock * (p.dividend * t) ^ 2 ≤ europeanPut p stock t := by
  have hK : 1 + -p.rate * t ≤ Real.exp (-p.rate * t) := by
    simpa only [add_comm] using Real.add_one_le_exp (-p.rate * t)
  have hS : Real.exp (-p.dividend * t) ≤ 1 - p.dividend * t + (p.dividend * t) ^ 2 := by
    simpa only [neg_mul] using (exp_neg_le_quadratic (mul_nonneg p.dividend_nonneg ht.le))
  calc
    _ = p.strike * (1 + -p.rate * t) -
        stock * (1 - p.dividend * t + (p.dividend * t) ^ 2) := by
      linear_combination -(t : ℝ) * hcap
    _ ≤ p.strike * Real.exp (-p.rate * t) - stock * Real.exp (-p.dividend * t) :=
      sub_le_sub (mul_le_mul_of_nonneg_left hK p.strike_pos.le)
        (mul_le_mul_of_nonneg_left hS hstock.le)
    _ ≤ _ := discountedLinear_le_europeanPut p hstock ht

private theorem constant_cap_premium_integral_lower (p : Parameters) {stock T A : ℝ}
    (hstock : 0 < stock) (hT : 0 < T) (hT1 : T ≤ 1) (hA : 0 < A)
    (hden : ∀ s ∈ Icc (0 : ℝ) 1, A * Real.sqrt s ≤ exercisePremiumDensity p stock stock s) :
    A * T * Real.sqrt T / 4 ≤ ∫ s in (0 : ℝ)..T, exercisePremiumDensity p stock stock s := by
  let g (s : ℝ) := exercisePremiumDensity p stock stock s
  have hg0 (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ g s :=
    (mul_nonneg hA.le (Real.sqrt_nonneg _)).trans (hden s ⟨hs.1, hs.2.trans hT1⟩)
  have hgi (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable g volume a b :=
    ((continuousOn_constant_boundary_density p hstock).mono
      (show uIcc a b ⊆ Ici 0 from fun _ hx ↦ (le_min ha hb).trans hx.1)).intervalIntegrable
  have hroot (s : ℝ) (hs : s ∈ Icc (T / 2) T) : Real.sqrt T / 2 ≤ Real.sqrt s := by
    have hs₀ : 0 ≤ s := (half_pos hT).le.trans hs.1
    apply (Real.le_sqrt (by positivity) hs₀).2
    rw [div_pow, Real.sq_sqrt hT.le]
    nlinarith [hs.1, hT.le]
  have hlower (s : ℝ) (hs : s ∈ Icc (T / 2) T) : (A * Real.sqrt T / 2) ≤ g s := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (hroot s hs) hA.le).trans
      (hden s ⟨(half_pos hT).le.trans hs.1, hs.2.trans hT1⟩)
  have hI := intervalIntegral.integral_mono_on (half_le_self hT.le)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ A * Real.sqrt T / 2) volume (T / 2) T)
    (hgi (T / 2) T (half_pos hT).le hT.le) hlower
  rw [intervalIntegral.integral_const, smul_eq_mul] at hI
  have htw : (∫ s in T / 2..T, g s) ≤ ∫ s in (0 : ℝ)..T, g s := by
    apply intervalIntegral.integral_mono_interval (half_pos hT).le (half_le_self hT.le) le_rfl
      _ (hgi 0 T le_rfl hT.le)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    exact hg0 s (Ioc_subset_Icc_self hs)
  calc
    _ = (T - T / 2) * (A * Real.sqrt T / 2) := by ring
    _ ≤ _ := hI.trans htw

/-- Premium contact forces strictly positive carry at every positive maturity,
including when the dividend yield exceeds the interest rate. -/
theorem exerciseCarry_pos_of_premium_contact (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hcontact : ∀ t > 0, premiumPut p b (b t) t = p.strike - b t)
    {t₀ : ℝ} (ht₀ : 0 < t₀) : 0 < p.rate * p.strike - p.dividend * b t₀ := by
  apply sub_pos.mpr
  rcases le_or_gt p.dividend p.rate with hq | hq
  · rcases p.dividend_nonneg.eq_or_lt with he | hq₀
    · rw [← he, zero_mul]
      exact mul_pos p.rate_pos p.strike_pos
    · exact (mul_lt_mul_of_pos_left (hb.interior t₀ ht₀).2 hq₀).trans_le
        (mul_le_mul_of_nonneg_right hq p.strike_pos.le)
  · have hq₀ := p.rate_pos.trans hq
    have he : expiryBoundaryLimit p = p.rate * p.strike / p.dividend := by
      simp [expiryBoundaryLimit, not_le_of_gt hq]
    let B := b t₀
    have hB : 0 < B := (hb.interior t₀ ht₀).1
    have hupper : B ≤ p.rate * p.strike / p.dividend := (hb.upper ht₀).trans_eq he
    have hcap_le : p.dividend * B ≤ p.rate * p.strike := by
      rw [mul_comm (p.dividend), ← le_div_iff₀ hq₀]
      exact hupper
    by_contra hn
    have hcap : p.dividend * B = p.rate * p.strike := le_antisymm hcap_le (le_of_not_gt hn)
    have hexp : expiryBoundaryLimit p = B := by
      rw [he, ← hcap, mul_comm p.dividend, mul_div_cancel_right₀ _ hq₀.ne']
    have hplateau (s : ℝ) (hs : 0 < s) (hst : s ≤ t₀) : b s = B :=
      le_antisymm ((hb.upper hs).trans_eq hexp) (hb.antitone hs.le ht₀.le hst)
    obtain ⟨A, hA, hden⟩ := constant_cap_premium_lower p hB hq hcap
    let D := B * p.dividend ^ 2
    have hD : 0 < D := mul_pos hB (sq_pos_of_pos hq₀)
    let d := A / (8 * D)
    have hd : 0 < d := div_pos hA (by positivity)
    let T := min t₀ (min 1 (d ^ 2))
    have hT : 0 < T := lt_min ht₀ (lt_min zero_lt_one (sq_pos_of_pos hd))
    have hT0 : T ≤ t₀ := min_le_left _ _
    have hT1 : T ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hTd : T ≤ d ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hsqrt : Real.sqrt T ≤ d := (Real.sqrt_le_sqrt hTd).trans_eq (Real.sqrt_sq hd.le)
    have hloss : D * T * T ≤ A * T * Real.sqrt T / 8 := by
      have hs : D * Real.sqrt T ≤ A / 8 := by
        refine (mul_le_mul_of_nonneg_left hsqrt hD.le).trans_eq ?_
        unfold d
        field_simp [hD.ne']
      have h := mul_le_mul_of_nonneg_right hs (show 0 ≤ T * Real.sqrt T by positivity)
      calc
        _ = D * T * (Real.sqrt T) ^ 2 := by rw [Real.sq_sqrt hT.le]
        _ = D * Real.sqrt T * (T * Real.sqrt T) := by ring
        _ ≤ _ := h.trans_eq (by ring)
    have hEuro := constant_cap_european_lower p hB hT hcap
    have hprem := constant_cap_premium_integral_lower p hB hT hT1 hA hden
    have heval : premiumPut p b B T = europeanPut p B T +
        ∫ s in (0 : ℝ)..T, exercisePremiumDensity p B B s := by
      rw [premiumPut, ite_eq_left hT]
      congr 1
      apply intervalIntegral.integral_congr_Ioo_of_le hT.le
      intro s hs
      change exercisePremiumDensity p B (b (T - s)) s = exercisePremiumDensity p B B s
      rw [hplateau (T - s) (sub_pos.mpr hs.2) ((sub_le_self _ hs.1.le).trans hT0)]
    have hvalue := hcontact T hT
    rw [hplateau T hT hT0, heval] at hvalue
    have hloss' : B * (p.dividend * T) ^ 2 ≤ A * T * Real.sqrt T / 8 := by
      convert hloss using 1
      unfold D
      ring
    have hstrict : 0 < A * T * Real.sqrt T := mul_pos (mul_pos hA hT) (Real.sqrt_pos.mpr hT)
    linarith

/-- Positive carry gives a strictly positive normalized source throughout the
strip between the perpetual and finite-maturity boundaries. -/
theorem heatSourceWeight_pos_below_boundary_of_premium_contact (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hcontact : ∀ t > 0, premiumPut p b (b t) t = p.strike - b t)
    {t y : ℝ} (ht : 0 < t) (hy : y ≤ normalizedBoundaryGap p b t) :
    0 < heatSourceWeight p y := by
  let s := (heatTimeScale p)⁻¹ * t
  have hs : 0 < s := mul_pos (inv_pos.mpr (heatTimeScale_pos p)) ht
  have hlog : heatLengthScale p * y ≤ Real.log (b s / perpetualBoundary p) := by
    have h := (le_div_iff₀ (heatLengthScale_pos p)).mp
      (show y ≤ Real.log (b s / perpetualBoundary p) / heatLengthScale p by
        simpa only [normalizedBoundaryGap, ht, ite_true, heatSpot, s] using hy)
    simpa [mul_comm y] using h
  have hstock : perpetualBoundary p * Real.exp (heatLengthScale p * y) ≤ b s := by
    have he := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (div_pos (hb.interior s hs).1 (perpetualBoundary_pos p))] at he
    exact (le_div_iff₀' (perpetualBoundary_pos p)).mp he
  have hcarry := exerciseCarry_pos_of_premium_contact p hb hcontact hs
  unfold heatSourceWeight
  apply div_pos (mul_pos (Real.exp_pos _)
    (sub_pos.mpr ((mul_le_mul_of_nonneg_left hstock p.dividend_nonneg).trans_lt (sub_pos.mp hcarry))))
    (perpetualExerciseSource_pos p)

end AmericanPut.Dividends
