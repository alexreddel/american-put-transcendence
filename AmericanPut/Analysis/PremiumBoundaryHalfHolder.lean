import AmericanPut.Analysis.PremiumStieltjesVelocity
import AmericanPut.Analysis.PremiumTimeMonotonicity
import Mathlib.Analysis.Convex.Deriv

/-!
# Half-Hölder bound from the premium price and its time monotonicity

The normalized price gap grows quadratically into continuation. Its
one-sided time derivative bound then controls each displacement of the cutoff.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Topology

private theorem quadratic_left_bound_of_deriv2_ge {W : ℝ → ℝ} {a b K : ℝ}
    (hab : a < b) (hW : Differentiable ℝ W)
    (hWb : W b = 0) (hWxb : deriv W b = 0)
    (hWxx : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv W) x ∧ K ≤ deriv (deriv W) x) :
    K / 2 * (b - a) ^ 2 ≤ W a := by
  let P := fun x : ℝ ↦ K / 2 * (x - b) ^ 2
  let Q := fun x ↦ W x - P x
  have hP (x : ℝ) : HasDerivAt P (K * (x - b)) x := by
    refine ((((hasDerivAt_id x).sub_const b).pow 2).const_mul (K / 2)).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  have hPd : deriv P = fun x ↦ K * (x - b) := funext fun x ↦ (hP x).deriv
  have hP' (x : ℝ) : HasDerivAt (deriv P) K x := by
    rw [hPd]
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).sub_const b).const_mul K
  have hQ (x : ℝ) := (hW x).hasDerivAt.fun_sub (hP x)
  have hQd : deriv Q = fun x ↦ deriv W x - K * (x - b) := funext fun x ↦ (hQ x).deriv
  have hQxx (x : ℝ) (hx : x ∈ interior (Icc a b)) :
      HasDerivAt (deriv Q) (deriv (deriv W) x - K) x := by
    rw [interior_Icc] at hx
    have h := (hWxx x hx).1.hasDerivAt.fun_sub (hP' x)
    simpa only [hQd, hPd] using h
  have hcv : ConvexOn ℝ (Icc a b) Q := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    · exact fun x _ ↦ (hQ x).continuousAt.continuousWithinAt
    · exact fun x _ ↦ (hQ x).differentiableAt.differentiableWithinAt
    · exact fun x hx ↦ (hQxx x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_one, (hQxx x hx).deriv]
      rw [interior_Icc] at hx
      exact sub_nonneg.mpr (hWxx x hx).2
  have hQb : HasDerivAt Q 0 b := by
    simpa only [hWxb, sub_self, mul_zero, sub_zero] using hQ b
  have hSlope := hcv.slope_le_of_hasDerivAt (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab hQb
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hab), zero_mul, sub_nonpos] at hSlope
  have hQa : Q a = W a - K / 2 * (b - a) ^ 2 := by dsimp [Q, P]; ring
  have hQb₀ : Q b = 0 := by simp [Q, P, hWb]
  linarith

/-- The price gap in normalized coordinates after removing the time factor.
The expression for the payoff applies on the nonnegative spatial half-line. -/
noncomputable def discountedPremiumGap (p : Parameters) (b : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (-t) * heatPremiumPut p b t x - (Real.exp (rho p * x) - Real.exp (-x))

private theorem discountedPremiumGap_eq_zero_of_stopping {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (ht : 0 < t) (hx : extendedLogBoundary p b t ≤ x) :
    discountedPremiumGap p b t x = 0 := by
  have hx₀ : 0 ≤ x := (sub_nonneg.mpr (extendedBoundaryGap_mem_Icc hb t).2).trans hx
  rw [extendedLogBoundary_eq p b ht.le] at hx
  rw [discountedPremiumGap, heatPremiumPut_eq_payoff_of_logBoundary_le hb ht hx,
    heatPayoff_eq_of_nonneg hx₀, mul_sub, ← Real.exp_add, ← Real.exp_add]
  ring

private theorem hasDerivAt_discountedPremiumGap_space {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (discountedPremiumGap p b t)
      (Real.exp (-t) * deriv (heatPremiumPut p b t) x -
        (rho p * Real.exp (rho p * x) + Real.exp (-x))) x := by
  have hNeg : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-(Real.exp (-x))) x := by
    simpa only [id_eq, Pi.neg_apply, mul_neg_one] using ((hasDerivAt_id x).neg).exp
  have hE : HasDerivAt (fun x : ℝ ↦ Real.exp (rho p * x)) (rho p * Real.exp (rho p * x)) x := by
    simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id x).const_mul (rho p)).exp
  have h := ((differentiableAt_heatPremiumPut_space hb ht x).hasDerivAt.const_mul (Real.exp (-t))).fun_sub
    (hE.fun_sub hNeg)
  unfold discountedPremiumGap
  simpa only [sub_neg_eq_add] using h

private theorem discountedPremiumGap_space_deriv_eq_zero_at_boundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) :
    deriv (discountedPremiumGap p b t) (extendedLogBoundary p b t) = 0 := by
  rw [extendedLogBoundary_eq p b ht.le]
  rw [(hasDerivAt_discountedPremiumGap_space hb ht _).deriv,
    (hasDerivAt_heatPremiumPut_smoothFit hb ht (fun _ hx ↦ heatPremiumPut_eq_payoff_of_logBoundary_le hb ht hx)).deriv,
    mul_add, mul_left_comm (Real.exp (-t)), ← Real.exp_add, ← Real.exp_add]
  ring_nf

private theorem hasDerivAt_discountedPremiumGap_time {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (ht : 0 < t) (hx : x < extendedLogBoundary p b t) :
    HasDerivAt (fun s ↦ discountedPremiumGap p b s x)
      (Real.exp (-t) * ((1 + rho p) * heatGaussian t x -
        (1 - rho p ^ 2) * premiumBoundaryStieltjesVelocity hb t x)) t := by
  rw [extendedLogBoundary_eq p b ht.le] at hx
  have hE : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-(Real.exp (-t))) t := by
    simpa only [id_eq, Pi.neg_apply, mul_neg_one] using ((hasDerivAt_id t).neg).exp
  have h := ((hE.mul (hasDerivAt_heatPremiumPut_time_eq_stieltjesVelocity_of_lt_logBoundary hb ht hx)).sub_const
    (Real.exp (rho p * x) - Real.exp (-x)))
  exact h.congr_deriv (by ring)

private theorem discountedPremiumGap_time_deriv_le {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {ε t x : ℝ} (hε : 0 < ε) (ht : ε ≤ t)
    (hx : x < extendedLogBoundary p b t) :
    deriv (fun s ↦ discountedPremiumGap p b s x) t ≤
      (1 + rho p) * (Real.sqrt (4 * Real.pi * ε))⁻¹ := by
  have ht₀ := hε.trans_le ht
  rw [(hasDerivAt_discountedPremiumGap_time hb ht₀ hx).deriv]
  have hV : 0 ≤ premiumBoundaryStieltjesVelocity hb t x := by
    exact integral_nonneg fun r ↦ mul_nonneg (Real.exp_nonneg _) (heatGaussian_nonneg _ _)
  have hρ : 0 ≤ 1 - rho p ^ 2 := by
    nlinarith [mul_nonneg (one_add_rho_pos p).le (one_sub_rho_pos p).le]
  have hG : heatGaussian t x ≤ (Real.sqrt (4 * Real.pi * ε))⁻¹ := by
    have hE : Real.exp (-(x ^ 2) / (4 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity))
    unfold heatGaussian
    calc
      _ ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ := mul_le_of_le_one_right (by positivity) hE
      _ ≤ _ := inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by gcongr))
  calc
    _ ≤ Real.exp (-t) * ((1 + rho p) * heatGaussian t x) := by
      gcongr
      exact sub_le_self _ (mul_nonneg hρ hV)
    _ ≤ (1 + rho p) * heatGaussian t x := mul_le_of_le_one_left
      (mul_nonneg (one_add_rho_pos p).le (heatGaussian_nonneg _ _)) (Real.exp_le_one_iff.mpr (by linarith))
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (one_add_rho_pos p).le

private theorem continuousOn_discountedPremiumGap_time {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (x : ℝ) : ContinuousOn (discountedPremiumGap p b · x) (Ioi 0) := by
  intro s hs
  have hc := (continuousAt_heatPremiumPut hb hs x).comp_of_eq
    (f := fun r : ℝ ↦ (r, x)) (by fun_prop) rfl
  have hE : ContinuousAt (fun s : ℝ ↦ Real.exp (-s)) s := by fun_prop
  exact ((hE.mul hc).sub continuousAt_const).continuousWithinAt

private theorem discountedPremiumGap_at_old_boundary_le {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {ε s t : ℝ} (hε : 0 < ε) (hs : ε ≤ s) (hst : s ≤ t) :
    discountedPremiumGap p b t (extendedLogBoundary p b s) ≤
      ((1 + rho p) * (Real.sqrt (4 * Real.pi * ε))⁻¹) * (t - s) := by
  let c := extendedLogBoundary p b
  let M := (1 + rho p) * (Real.sqrt (4 * Real.pi * ε))⁻¹
  have hM : 0 ≤ M := mul_nonneg (one_add_rho_pos p).le (by positivity)
  have ht := hε.trans_le (hs.trans hst)
  by_cases h : c t ≤ c s
  · rw [discountedPremiumGap_eq_zero_of_stopping hb ht h]
    exact mul_nonneg hM (sub_nonneg.mpr hst)
  let S : Set ℝ := Icc s t ∩ {r | c r = c s}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_eq (continuous_extendedLogBoundary hb) continuous_const)
  have hne : S.Nonempty := ⟨s, ⟨le_rfl, hst⟩, rfl⟩
  let a := sSup S
  have ha : a ∈ S := hS.sSup_mem hne
  have ha' : a ∈ Icc s t := ha.1
  have hact : c a = c s := ha.2
  have hat : a < t := lt_of_le_of_ne ha'.2 (by intro he; exact h (he ▸ hact).le)
  have hside (r : ℝ) (hr : r ∈ Ioo a t) : c s < c r := by
    have hm := monotone_extendedLogBoundary hb (ha'.1.trans hr.1.le)
    apply lt_of_le_of_ne hm
    intro he
    have hrS : r ∈ S := ⟨⟨ha'.1.trans hr.1.le, hr.2.le⟩, he.symm⟩
    exact (not_le_of_gt hr.1) (le_csSup hS.bddAbove hrS)
  have hc := (continuousOn_discountedPremiumGap_time hb (c s)).mono
    (show Icc a t ⊆ Ioi (0 : ℝ) from fun _ hr ↦ hε.trans_le (hs.trans (ha'.1.trans hr.1)))
  have hd (r : ℝ) (hr : r ∈ Ioo a t) : DifferentiableWithinAt ℝ
      (fun u ↦ discountedPremiumGap p b u (c s)) (Ioo a t) r :=
    (hasDerivAt_discountedPremiumGap_time hb (hε.trans_le (hs.trans (ha'.1.trans hr.1.le)))
      (hside r hr)).differentiableAt.differentiableWithinAt
  obtain ⟨r, hr, hder⟩ := exists_deriv_eq_slope (fun u ↦ discountedPremiumGap p b u (c s)) hat hc hd
  have hu := discountedPremiumGap_time_deriv_le hb hε (hs.trans (ha'.1.trans hr.1.le)) (hside r hr)
  have hWa : discountedPremiumGap p b a (c s) = 0 :=
    discountedPremiumGap_eq_zero_of_stopping hb (hε.trans_le (hs.trans ha'.1)) hact.le
  rw [hder, hWa, sub_zero, div_le_iff₀ (sub_pos.mpr hat)] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ha'.1 t) hM)

private theorem hasDerivAt_deriv_discountedPremiumGap_space {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (ht : 0 < t) (hx : x < extendedLogBoundary p b t) :
    ∃ B, HasDerivAt (fun s ↦ heatPremiumPut p b s x) B t ∧
      HasDerivAt (deriv (discountedPremiumGap p b t))
        (Real.exp (-t) * B - (rho p ^ 2 * Real.exp (rho p * x) - Real.exp (-x))) x := by
  rw [extendedLogBoundary_eq p b ht.le] at hx
  obtain ⟨_, B, hTime, _, hXX⟩ := heatPremiumPutWithExpiry_heat_of_lt_logBoundary hb ht hx
  have hEq : (fun s ↦ heatPremiumPut p b s x) =ᶠ[𝓝 t] fun s ↦ heatPremiumPutWithExpiry p b s x := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (heatPremiumPutWithExpiry_of_pos p b hs x).symm
  refine ⟨B, hTime.congr_of_eventuallyEq hEq, ?_⟩
  rw [funext fun y ↦ heatPremiumPutWithExpiry_of_pos p b ht y] at hXX
  have hW : deriv (discountedPremiumGap p b t) = fun y ↦
      Real.exp (-t) * deriv (heatPremiumPut p b t) y -
        (rho p * Real.exp (rho p * y) + Real.exp (-y)) :=
    funext fun y ↦ (hasDerivAt_discountedPremiumGap_space hb ht y).deriv
  have hPos : HasDerivAt (fun y : ℝ ↦ rho p * Real.exp (rho p * y))
      (rho p ^ 2 * Real.exp (rho p * x)) x := by
    refine ((((hasDerivAt_id x).const_mul (rho p)).exp).const_mul (rho p)).congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  have hNeg : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-(Real.exp (-x))) x := by
    simpa only [id_eq, Pi.neg_apply, mul_neg_one] using ((hasDerivAt_id x).neg).exp
  rw [hW, sub_eq_add_neg]
  exact (hXX.const_mul (Real.exp (-t))).fun_sub (hPos.fun_add hNeg)

private theorem discountedPremiumGap_space_secondDeriv_ge {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t x : ℝ} (ht : 0 < t) (hx₀ : 0 ≤ x)
    (hx : x < extendedLogBoundary p b t)
    (hW : 0 ≤ discountedPremiumGap p b t x)
    (hTime : heatPremiumPut p b t x ≤ deriv (fun s ↦ heatPremiumPut p b s x) t) :
    DifferentiableAt ℝ (deriv (discountedPremiumGap p b t)) x ∧
      (1 - rho p ^ 2) * Real.exp (-|rho p| * mu p) ≤
        deriv (deriv (discountedPremiumGap p b t)) x := by
  obtain ⟨B, hT, hX⟩ := hasDerivAt_deriv_discountedPremiumGap_space hb ht hx
  refine ⟨hX.differentiableAt, ?_⟩
  rw [hT.deriv] at hTime
  have hTimed := mul_le_mul_of_nonneg_left hTime (Real.exp_nonneg (-t))
  have hxμ : x ≤ mu p := hx.le.trans (sub_le_self _ (extendedBoundaryGap_mem_Icc hb t).1)
  have hρx : -|rho p| * mu p ≤ rho p * x := by
    calc
      _ ≤ -|rho p| * x := mul_le_mul_of_nonpos_left hxμ (neg_nonpos.mpr (abs_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right (neg_abs_le _) hx₀
  have hρ : 0 ≤ 1 - rho p ^ 2 := by
    nlinarith [mul_nonneg (one_add_rho_pos p).le (one_sub_rho_pos p).le]
  have hκ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hρx) hρ
  rw [hX.deriv]
  dsimp [discountedPremiumGap] at hW
  linarith only [hW, hTimed, hκ]

/-- Positivity of the gap and monotonicity of the discounted price in
continuation give a half-Hölder bound on each positive time tail. -/
theorem extendedLogBoundary_sub_le_sqrt_of_monotone_price {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hW : ∀ t > 0, ∀ x ∈ Icc 0 (extendedLogBoundary p b t), 0 ≤ discountedPremiumGap p b t x)
    (hTime : ∀ t > 0, ∀ x < extendedLogBoundary p b t,
      heatPremiumPut p b t x ≤ deriv (fun s ↦ heatPremiumPut p b s x) t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H ≥ (0 : ℝ), ∀ s ≥ ε, ∀ t ≥ s,
      extendedLogBoundary p b t - extendedLogBoundary p b s ≤ H * Real.sqrt (t - s) := by
  let c := extendedLogBoundary p b
  let K := (1 - rho p ^ 2) * Real.exp (-|rho p| * mu p)
  let M := (1 + rho p) * (Real.sqrt (4 * Real.pi * ε))⁻¹
  let H := Real.sqrt (2 * M / K)
  have hK : 0 < K := by
    dsimp [K]
    have h := mul_pos (one_add_rho_pos p) (one_sub_rho_pos p)
    exact mul_pos (by nlinarith only [h]) (Real.exp_pos _)
  have hM : 0 ≤ M := mul_nonneg (one_add_rho_pos p).le (by positivity)
  refine ⟨H, Real.sqrt_nonneg _, fun s hs t hst ↦ ?_⟩
  have hct := monotone_extendedLogBoundary hb hst
  rcases hct.eq_or_lt with hct | hct
  · change c t - c s ≤ H * Real.sqrt (t - s)
    rw [show c s = c t from hct, sub_self]
    positivity
  have ht := hε.trans_le (hs.trans hst)
  have hcs : 0 ≤ c s := sub_nonneg.mpr (extendedBoundaryGap_mem_Icc hb s).2
  have hLow : K / 2 * (c t - c s) ^ 2 ≤ discountedPremiumGap p b t (c s) :=
    quadratic_left_bound_of_deriv2_ge hct
      (fun x ↦ (hasDerivAt_discountedPremiumGap_space hb ht x).differentiableAt)
      (discountedPremiumGap_eq_zero_of_stopping hb ht le_rfl)
      (discountedPremiumGap_space_deriv_eq_zero_at_boundary hb ht)
      (fun x hx ↦ discountedPremiumGap_space_secondDeriv_ge hb ht (hcs.trans hx.1.le) hx.2
        (hW t ht x ⟨hcs.trans hx.1.le, hx.2.le⟩) (hTime t ht x hx.2))
  have hUp := hLow.trans (discountedPremiumGap_at_old_boundary_le hb hε hs hst)
  have hsq : (c t - c s) ^ 2 ≤ (2 * M / K) * (t - s) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hK]
    dsimp only [M]
    linarith only [hUp]
  change c t - c s ≤ H * Real.sqrt (t - s)
  dsimp only [H]
  rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (by norm_num) hM) hK.le)]
  exact Real.le_sqrt_of_sq_le hsq

/-- A dominating premium price gives a half-Hölder exercise boundary through
time comparison and quadratic growth of the price gap. -/
theorem extendedLogBoundary_sub_le_sqrt_of_payoff_domination {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hPay : ∀ t ≥ 0, ∀ x, heatPayoff p t x ≤ heatPremiumPutWithExpiry p b t x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H ≥ (0 : ℝ), ∀ s ≥ ε, ∀ t ≥ s,
      extendedLogBoundary p b t - extendedLogBoundary p b s ≤ H * Real.sqrt (t - s) := by
  apply extendedLogBoundary_sub_le_sqrt_of_monotone_price hb _
    (fun _ ht _ hx ↦ heatPremiumPut_le_time_deriv_of_payoff_domination hb hPay ht hx) hε
  intro t ht x hx
  have h := hPay t ht.le x
  rw [heatPremiumPutWithExpiry_of_pos p b ht x, heatPayoff_eq_of_nonneg hx.1] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-t))
  rw [mul_sub, ← Real.exp_add, ← Real.exp_add, show -t + (t + rho p * x) = rho p * x by ring,
    show -t + (t - x) = -x by ring] at h'
  exact sub_nonneg.mpr h'

end AmericanPut
