import AmericanPut.Dividends.PremiumHeatComparison
import Mathlib.Analysis.Convex.Deriv

/-! # Half-Hölder continuity from the dividend premium -/

namespace AmericanPut.Dividends

open Analysis Filter MeasureTheory Set
open scoped Topology

private theorem quadratic_growth_of_curvature {W : ℝ → ℝ} {a b K : ℝ}
    (hab : a < b) (hW : ContinuousOn W (Icc a b)) (hWa : W a = 0)
    (hW₀ : ∀ x ∈ Icc a b, 0 ≤ W x)
    (hWxx : ∀ x ∈ Ioo a b, DifferentiableAt ℝ W x ∧
      DifferentiableAt ℝ (deriv W) x ∧ K ≤ deriv (deriv W) x) :
    K / 2 * (b - a) ^ 2 ≤ W b := by
  let P (x : ℝ) := K / 2 * (x - a) ^ 2
  let Q (x : ℝ) := W x - P x
  have hP (x : ℝ) : HasDerivAt P (K * (x - a)) x := by
    refine ((((hasDerivAt_id x).sub_const a).pow 2).const_mul (K / 2)).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  have hP' (x : ℝ) : HasDerivAt (fun y ↦ K * (y - a)) K x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).sub_const a).const_mul K
  have hQ' (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt Q (deriv W x - K * (x - a)) x :=
    (hWxx x hx).1.hasDerivAt.sub (hP x)
  have hQxx (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (deriv Q) (deriv (deriv W) x - K) x := by
    apply ((hWxx x hx).2.1.hasDerivAt.sub (hP' x)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hQ' y hy).deriv
  have hQ : ConvexOn ℝ (Icc a b) Q := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    · exact hW.sub (by unfold P; fun_prop)
    · rw [interior_Icc]
      exact fun x hx ↦ (hQ' x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx ↦ (hQxx x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_one, (hQxx x hx).deriv]
      exact sub_nonneg.mpr (hWxx x hx).2.2
  have hQa : Q a = 0 := by simp [Q, P, hWa]
  have hQb : 0 ≤ Q b := by
    have hLimit : Tendsto (fun r : ℝ ↦ -(K / 2 * (b - a) ^ 2) * r) (𝓝[>] 0) (𝓝 0) := by
      have hr : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [mul_zero] using (tendsto_const_nhds (x := -(K / 2 * (b - a) ^ 2))).mul hr
    apply le_of_tendsto hLimit
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
    have hx : (1 - r) * a + r * b ∈ Icc a b := ⟨by nlinarith [hr.1, hab], by nlinarith [hr.2, hab]⟩
    have hh := hQ.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
      (sub_nonneg.mpr hr.2.le) hr.1.le (sub_add_cancel 1 r)
    simp only [smul_eq_mul, hQa, mul_zero, zero_add] at hh
    have hlo : -(K / 2 * (b - a) ^ 2) * r ^ 2 ≤ Q ((1 - r) * a + r * b) := by
      dsimp only [Q, P]
      rw [show (1 - r) * a + r * b - a = r * (b - a) by ring]
      linarith only [hW₀ _ hx, show K / 2 * (r * (b - a)) ^ 2 =
        K / 2 * (b - a) ^ 2 * r ^ 2 by ring]
    apply (mul_le_mul_iff_left₀ hr.1).mp
    nlinarith only [hlo.trans hh]
  exact sub_nonneg.mp hQb

/-- The time-discounted difference of the normalized price and intrinsic value. -/
noncomputable def discountedHeatExcess (p : Parameters) (b : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (-t) * (normalizedPremiumPrice p b t x - heatIntrinsic p t x)

private theorem heatIntrinsic_time (p : Parameters) (t x : ℝ) :
    HasDerivAt (fun s ↦ heatIntrinsic p s x) (heatIntrinsic p t x) t := by
  unfold heatIntrinsic
  exact (Real.hasDerivAt_exp t).mul_const _

private theorem heatIntrinsic_curvature (p : Parameters) (t x : ℝ) :
    HasDerivAt (deriv (heatIntrinsic p t))
      (heatIntrinsic p t x - Real.exp t * heatSourceWeight p x) x := by
  let A := p.strike / initialHeatScale p
  let D := perpetualBoundary p / initialHeatScale p
  let z := -heatDrift p
  let k := heatLengthScale p - heatDrift p
  have ha : A * (1 - z ^ 2) = cashSourceAmplitude p := by
    dsimp only [A, z]
    rw [neg_sq]
    exact cashCoeff_mul p
  have hd : D * (1 - k ^ 2) = stockSourceAmplitude p := by
    dsimp only [D, k]
    rw [show (heatLengthScale p - heatDrift p) ^ 2 =
      (heatDrift p - heatLengthScale p) ^ 2 by ring]
    exact stockCoeff_mul p
  have he (q y : ℝ) : HasDerivAt (fun x ↦ Real.exp (t + q * x))
      (q * Real.exp (t + q * y)) y := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp _) q] using
      (((hasDerivAt_id y).const_mul q).const_add t).exp
  have h₁ : deriv (heatIntrinsic p t) = fun y ↦ A * (z * Real.exp (t + z * y)) -
      D * (k * Real.exp (t + k * y)) := by
    funext y
    have h := (((he z y).const_mul A).sub ((he k y).const_mul D))
    have hfun : heatIntrinsic p t = (fun y ↦ A * Real.exp (t + z * y) - D * Real.exp (t + k * y)) :=
      funext (heatIntrinsic_eq_modes p t)
    rw [hfun]
    exact h.deriv
  rw [h₁]
  refine (((he z x).const_mul z |>.const_mul A).sub
    ((he k x).const_mul k |>.const_mul D)).congr_deriv ?_
  rw [heatIntrinsic_eq_modes, heatSourceWeight_eq_exponentials, ← ha, ← hd,
    show -(heatDrift p - heatLengthScale p) = k by dsimp [k]; ring]
  change A * (z * (z * Real.exp (t + z * x))) - D * (k * (k * Real.exp (t + k * x))) =
    A * Real.exp (t + z * x) - D * Real.exp (t + k * x) -
      Real.exp t * (A * (1 - z ^ 2) * Real.exp (z * x) - D * (1 - k ^ 2) * Real.exp (k * x))
  rw [Real.exp_add t (z * x), Real.exp_add t (k * x)]
  ring

set_option maxHeartbeats 800000 in
private theorem discountedHeatExcess_time_le (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hcontact : ∀ t > 0, premiumPut p b (b t) t = p.strike - b t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M ≥ (0 : ℝ), ∀ t ≥ ε, ∀ x > normalizedBoundaryGap p b t,
      DifferentiableAt ℝ (fun s ↦ discountedHeatExcess p b s x) t ∧
      deriv (fun s ↦ discountedHeatExcess p b s x) t ≤ M := by
  let a := normalizedBoundaryGap p b 0
  let c := heatSpot p p.strike
  let J := |expiryPayoffJump p|
  let K := (Real.sqrt (4 * Real.pi * ε))⁻¹
  have hK : 0 ≤ K := by positivity
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((heatSourceWeight_continuous p).continuousOn (s := Icc a c))
  let C₀ := max 0 C
  let M := J * K + volume.real (Ioc a c) * (C₀ * K)
  have hM : 0 ≤ M := by unfold M J C₀; positivity
  refine ⟨M, hM, fun t ht x hx ↦ ?_⟩
  have ht₀ := hε.trans_le ht
  have hP := hasDerivAt_normalizedPremiumPrice p hb ht₀ hx.ne'
  let R := expiryPayoffJump p * heatGaussian t (x - c) -
    ∫ y in Ioc a c, heatSourceWeight p y * heatGaussian t (x - y)
  have hStrip := expirySourceEvolution_sub_eq_integral p ht₀
    (normalizedBoundaryGap_zero_le_heatSpot_strike p b) x
  have hD : HasDerivAt (fun s ↦ discountedHeatExcess p b s x)
      (Real.exp (-t) * (R - premiumStieltjesVelocity p hb t x)) t := by
    have he := ((hasDerivAt_id t).neg.exp).mul (hP.sub (heatIntrinsic_time p t x))
    unfold discountedHeatExcess
    refine he.congr_deriv ?_
    simp only [id_eq, Pi.neg_apply, Pi.sub_apply]
    unfold R a c
    linear_combination -(Real.exp (-t)) * hStrip
  refine ⟨hD.differentiableAt, ?_⟩
  rw [hD.deriv]
  have hGaussian (z : ℝ) : heatGaussian t z ≤ K := by
    unfold heatGaussian K
    exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z)) (by positivity)))).trans
        (inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by gcongr)))
  have hvel : 0 ≤ premiumStieltjesVelocity p hb t x := by
    unfold premiumStieltjesVelocity
    apply setIntegral_nonneg measurableSet_Ioc
    intro s hs
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (heatSourceWeight_pos_below_boundary_of_premium_contact
      p hb hcontact hs.1 le_rfl).le) (heatGaussian_nonneg _ _)
  have hStripBound :
      ‖∫ y in Ioc a c, heatSourceWeight p y * heatGaussian t (x - y)‖ ≤
        volume.real (Ioc a c) * (C₀ * K) := by
    have hInt : IntegrableOn (fun _ : ℝ ↦ C₀ * K) (Ioc a c) :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine (norm_integral_le_of_norm_le hInt ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
      rw [norm_mul, Real.norm_of_nonneg (heatGaussian_nonneg _ _)]
      exact mul_le_mul ((hC y (Ioc_subset_Icc_self hy)).trans (le_max_right _ _))
        (hGaussian _) (heatGaussian_nonneg _ _) (le_max_left _ _)
    · rw [setIntegral_const, smul_eq_mul]
  have hR : R ≤ M := by
    have hJ : expiryPayoffJump p * heatGaussian t (x - c) ≤ J * K :=
      mul_le_mul (le_abs_self _) (hGaussian _) (heatGaussian_nonneg _ _) (abs_nonneg _)
    have hS := (neg_le_abs (∫ y in Ioc a c, heatSourceWeight p y * heatGaussian t (x - y))).trans
      hStripBound
    simpa only [R, M, sub_eq_add_neg] using add_le_add hJ hS
  exact (mul_le_mul_of_nonneg_left ((sub_le_self _ hvel).trans hR) (Real.exp_nonneg _)).trans
    (mul_le_of_le_one_left hM (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht₀.le)))

set_option maxHeartbeats 800000 in
private theorem continuousOn_discountedHeatExcess_time (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (x : ℝ) :
    ContinuousOn (fun t ↦ discountedHeatExcess p b t x) (Ici 0) := by
  have hmap : Continuous (fun t : ℝ ↦ (t, x)) := continuous_id.prodMk continuous_const
  have hmaps : MapsTo (fun t : ℝ ↦ (t, x)) (Ici 0) (Ici 0 ×ˢ univ) :=
    fun _ hs ↦ ⟨hs, mem_univ _⟩
  have hc := (continuousOn_normalizedPremiumPrice p hb).comp hmap.continuousOn hmaps
  have hF : Continuous (fun t ↦ heatIntrinsic p t x) :=
    continuous_iff_continuousAt.mpr (fun t ↦ (heatIntrinsic_time p t x).continuousAt)
  exact (by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (-t))).continuousOn.mul
    (hc.sub hF.continuousOn)

theorem discountedHeatExcess_eq_financial (p : Parameters) (b : ℝ → ℝ) (t x : ℝ) :
    discountedHeatExcess p b t x =
      heatPriceFactor p (stockAtHeatCoordinate p x) *
        (premiumPut p b (stockAtHeatCoordinate p x) ((heatTimeScale p)⁻¹ * t) -
          (p.strike - stockAtHeatCoordinate p x)) := by
  unfold discountedHeatExcess normalizedPremiumPrice heatIntrinsic
  rw [← mul_sub, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← mul_sub]

private theorem discountedHeatExcess_eq_zero (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hcontact : ∀ t > 0, premiumPut p b (b t) t = p.strike - b t)
    {t x : ℝ} (ht : 0 ≤ t) (hx : x ≤ normalizedBoundaryGap p b t) :
    discountedHeatExcess p b t x = 0 := by
  rw [discountedHeatExcess, normalizedPremiumPrice_eq_intrinsic p hb hcontact ht hx, sub_self, mul_zero]

private theorem discountedHeatExcess_monotone (p : Parameters) {b : ℝ → ℝ}
    (hmono : ∀ stock > 0, MonotoneOn (premiumPut p b stock) (Ici 0)) (x : ℝ) :
    MonotoneOn (fun t ↦ discountedHeatExcess p b t x) (Ici 0) := by
  intro s hs t ht hst
  change discountedHeatExcess p b s x ≤ discountedHeatExcess p b t x
  rw [discountedHeatExcess_eq_financial, discountedHeatExcess_eq_financial]
  have ha := inv_pos.mpr (heatTimeScale_pos p)
  have hp := hmono _ (stockAtHeatCoordinate_pos p x) (mul_nonneg ha.le hs)
    (mul_nonneg ha.le ht) (mul_le_mul_of_nonneg_left hst ha.le)
  have hf := div_pos (Real.exp_pos (-heatDrift p * heatSpot p (stockAtHeatCoordinate p x)))
    (div_pos (perpetualExerciseSource_pos p) (heatTimeScale_pos p))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hp _) hf.le

private theorem discountedHeatExcess_nonneg (p : Parameters) {b : ℝ → ℝ}
    (hmono : ∀ stock > 0, MonotoneOn (premiumPut p b stock) (Ici 0))
    {t x : ℝ} (ht : 0 ≤ t) : 0 ≤ discountedHeatExcess p b t x := by
  refine le_trans ?_ (discountedHeatExcess_monotone p hmono x (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)
  change 0 ≤ discountedHeatExcess p b 0 x
  rw [discountedHeatExcess_eq_financial, mul_zero, premiumPut_at_expiry]
  exact mul_nonneg (div_nonneg (Real.exp_nonneg _)
    (div_nonneg (perpetualExerciseSource_pos p).le (heatTimeScale_pos p).le))
    (sub_nonneg.mpr (le_max_left _ _))

theorem discountedHeatExcess_curvature_ge_of_localHeat (p : Parameters) {b : ℝ → ℝ}
    (hmono : ∀ stock > 0, MonotoneOn (premiumPut p b stock) (Ici 0))
    {t x : ℝ} (ht : 0 < t) (hHeat : LocalHeatEquation (normalizedPremiumPrice p b) t x) :
    DifferentiableAt ℝ (discountedHeatExcess p b t) x ∧
      DifferentiableAt ℝ (deriv (discountedHeatExcess p b t)) x ∧
        heatSourceWeight p x ≤ deriv (deriv (discountedHeatExcess p b t)) x := by
  let V := normalizedPremiumPrice p b
  let F := heatIntrinsic p
  let W := discountedHeatExcess p b
  obtain ⟨hN, A, B, hT, hX, hXX⟩ := hHeat
  have hF (y : ℝ) : DifferentiableAt ℝ (F t) y := by
    have hfun : F t = (fun x ↦
        (p.strike / initialHeatScale p) * Real.exp (t + (-heatDrift p) * x) -
          (perpetualBoundary p / initialHeatScale p) *
            Real.exp (t + (heatLengthScale p - heatDrift p) * x)) := funext (heatIntrinsic_eq_modes p t)
    rw [hfun]
    fun_prop
  have hW₁ : DifferentiableAt ℝ (W t) x :=
    (hX.differentiableAt.sub (hF x)).const_mul _
  have he : deriv (W t) =ᶠ[𝓝 x] fun y ↦ Real.exp (-t) * (deriv (V t) y - deriv (F t) y) := by
    filter_upwards [hN] with y hy
    exact ((hy.hasDerivAt.sub (hF y).hasDerivAt).const_mul (Real.exp (-t))).deriv
  have hWW := he.hasDerivAt_iff.mpr
    ((hXX.sub (heatIntrinsic_curvature p t x)).const_mul (Real.exp (-t)))
  refine ⟨hW₁, hWW.differentiableAt, ?_⟩
  have hWT : HasDerivAt (fun s ↦ W s x) (Real.exp (-t) * (B - V t x)) t := by
    have h := ((hasDerivAt_id t).neg.exp).mul (hT.sub (heatIntrinsic_time p t x))
    unfold W discountedHeatExcess
    refine h.congr_deriv ?_
    simp only [id_eq, Pi.neg_apply, Pi.sub_apply]
    ring
  have ht₀ : 0 ≤ Real.exp (-t) * (B - V t x) := by
    rw [← hWT.deriv, ← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
    exact (discountedHeatExcess_monotone p hmono x).derivWithin_nonneg
  have hw₀ := discountedHeatExcess_nonneg p hmono ht.le (x := x)
  have hexp : Real.exp (-t) * Real.exp t = 1 := by simp [← Real.exp_add]
  change heatSourceWeight p x ≤ deriv (deriv (W t)) x
  rw [hWW.deriv]
  change _ ≤ Real.exp (-t) * (B - (F t x - Real.exp t * heatSourceWeight p x))
  change 0 ≤ Real.exp (-t) * (V t x - F t x) at hw₀
  rw [mul_sub, mul_sub, ← mul_assoc, hexp, one_mul]
  linarith only [ht₀, hw₀, mul_sub (Real.exp (-t)) B (V t x),
    mul_sub (Real.exp (-t)) (V t x) (F t x)]

private theorem discountedHeatExcess_at_older_boundary_le (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hcontact : ∀ t > 0, premiumPut p b (b t) t = p.strike - b t)
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hder : ∀ t ≥ ε, ∀ x > normalizedBoundaryGap p b t,
      DifferentiableAt ℝ (fun s ↦ discountedHeatExcess p b s x) t ∧
        deriv (fun s ↦ discountedHeatExcess p b s x) t ≤ M)
    {s t : ℝ} (hs : ε ≤ s) (hst : s ≤ t) :
    discountedHeatExcess p b t (normalizedBoundaryGap p b s) ≤ M * (t - s) := by
  let a := normalizedBoundaryGap p b
  let W := fun r ↦ discountedHeatExcess p b r (a s)
  have ha := continuous_normalizedGap p hb
  have hmono := normalizedBoundaryGap_antitone p hb
  have ht := hε.trans_le (hs.trans hst)
  by_cases he : a s ≤ a t
  · change W t ≤ _
    rw [show W t = 0 from discountedHeatExcess_eq_zero p hb hcontact ht.le he]
    exact mul_nonneg hM (sub_nonneg.mpr hst)
  let E := Icc s t ∩ {r | a r = a s}
  have hE : IsCompact E := isCompact_Icc.inter_right (isClosed_eq ha continuous_const)
  have hne : E.Nonempty := ⟨s, ⟨le_rfl, hst⟩, rfl⟩
  let r := sSup E
  have hr := hE.sSup_mem hne
  have hsr : s ≤ r := hr.1.1
  have hrEq : a r = a s := hr.2
  have hrt : r < t := lt_of_le_of_ne hr.1.2 (fun h ↦ he (by rw [← h, hrEq]))
  have hside (q : ℝ) (hq : q ∈ Ioo r t) : a q < a s := by
    apply lt_of_le_of_ne (hmono (hsr.trans hq.1.le))
    intro h
    have hqE : q ∈ E := ⟨⟨hsr.trans hq.1.le, hq.2.le⟩, h⟩
    exact (not_le_of_gt hq.1) (le_csSup hE.bddAbove hqE)
  have hc : ContinuousOn W (Icc r t) :=
    (continuousOn_discountedHeatExcess_time p hb _).mono
      (fun _ hq ↦ hε.le.trans (hs.trans (hsr.trans hq.1)))
  have hd (q : ℝ) (hq : q ∈ Ioo r t) : DifferentiableWithinAt ℝ W (Ioo r t) q :=
    (hder q (hs.trans (hsr.trans hq.1.le)) _ (hside q hq)).1.differentiableWithinAt
  obtain ⟨q, hq, hD⟩ := exists_deriv_eq_slope W hrt hc hd
  have hup : deriv W q ≤ M := (hder q (hs.trans (hsr.trans hq.1.le)) _ (hside q hq)).2
  have hzero : W r = 0 := discountedHeatExcess_eq_zero p hb hcontact
    (hε.le.trans (hs.trans hsr)) hr.2.ge
  rw [hD, hzero, sub_zero, div_le_iff₀ (sub_pos.mpr hrt)] at hup
  exact hup.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hsr t) hM)

/-- A time-monotone dividend premium that matches intrinsic value has a
half-Hölder exercise boundary on every positive maturity tail. -/
theorem normalizedBoundaryGap_halfHolder_of_monotone_premium
    (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hcontact : ∀ t > 0, premiumPut p b (b t) t = p.strike - b t)
    (hmono : ∀ stock > 0, MonotoneOn (premiumPut p b stock) (Ici 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H ≥ (0 : ℝ), ∀ s ≥ ε, ∀ t ≥ s,
      normalizedBoundaryGap p b s - normalizedBoundaryGap p b t ≤ H * Real.sqrt (t - s) := by
  let a := normalizedBoundaryGap p b
  obtain ⟨y, hy, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := a ε)).exists_isMinOn
    ⟨0, le_rfl, normalizedBoundaryGap_nonneg p hb ε⟩ (heatSourceWeight_continuous p).continuousOn
  let K := heatSourceWeight p y
  have hK : 0 < K := heatSourceWeight_pos_below_boundary_of_premium_contact p hb hcontact hε hy.2
  obtain ⟨M, hM, hder⟩ := discountedHeatExcess_time_le p hb hcontact hε
  let H := Real.sqrt (2 * M / K)
  refine ⟨H, Real.sqrt_nonneg _, fun s hs t hst ↦ ?_⟩
  have hst₀ := normalizedBoundaryGap_antitone p hb hst
  rcases hst₀.eq_or_lt with he | hstrict
  · change a s - a t ≤ _
    have he' : a t = a s := he
    rw [he', sub_self]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ht := hε.trans_le (hs.trans hst)
  let W := discountedHeatExcess p b t
  have hW : ContinuousOn W (Icc (a t) (a s)) := by
    have hc := (continuousOn_normalizedPremiumPrice p hb).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun y : ℝ ↦ (t, y)) univ (Ici 0 ×ˢ univ) from
        fun y _ ↦ ⟨ht.le, mem_univ y⟩)
    have hi := (continuous_heatIntrinsic p).comp
      (continuous_const.prodMk continuous_id : Continuous (fun y : ℝ ↦ (t,y)))
    exact ((hc.sub hi.continuousOn).const_mul _).mono (subset_univ _)
  have hlow : K / 2 * (a s - a t) ^ 2 ≤ W (a s) := by
    refine quadratic_growth_of_curvature hstrict hW
      (discountedHeatExcess_eq_zero p hb hcontact ht.le le_rfl)
      (fun _ _ ↦ discountedHeatExcess_nonneg p hmono ht.le) ?_
    intro x hx
    obtain ⟨hx₁, hx₂, hx₃⟩ := discountedHeatExcess_curvature_ge_of_localHeat p hmono ht
      (normalizedPremiumPrice_localHeat p hb ht hx.1)
    refine ⟨hx₁, hx₂, (hmin ⟨(normalizedBoundaryGap_nonneg p hb t).trans hx.1.le, ?_⟩).trans hx₃⟩
    exact hx.2.le.trans (normalizedBoundaryGap_antitone p hb hs)
  have hup := discountedHeatExcess_at_older_boundary_le p hb hcontact hε hM hder hs hst
  have hsq : (a s - a t) ^ 2 ≤ (2 * M / K) * (t - s) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hK]
    nlinarith only [hlow.trans hup]
  change a s - a t ≤ H * Real.sqrt (t - s)
  unfold H
  rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (by norm_num) hM) hK.le)]
  exact Real.le_sqrt_of_sq_le hsq

end AmericanPut.Dividends
