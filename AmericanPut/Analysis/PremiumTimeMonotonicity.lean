import AmericanPut.Analysis.PremiumStopping
import AmericanPut.Analysis.LeftMovingHeatBoundary
import Mathlib.Analysis.Calculus.Monotone

/-!
# Monotonicity in maturity from payoff domination

The heat equation compares the price at two maturities on the earlier
continuation region. Its moving edge is covered by payoff domination at the
later maturity.
-/

namespace AmericanPut

open Analysis Filter Set
open scoped Topology

private theorem heatPayoff_add_time (p : Parameters) (t h x : ℝ) :
    heatPayoff p (t + h) x = Real.exp h * heatPayoff p t x := by
  unfold heatPayoff
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

set_option maxHeartbeats 700000 in
/-- A nonnegative increase in maturity raises the normalized premium price
after removing the factor coming from the time conjugation. -/
theorem exp_mul_heatPremiumPutWithExpiry_le_of_payoff_domination {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hPay : ∀ t ≥ 0, ∀ x, heatPayoff p t x ≤ heatPremiumPutWithExpiry p b t x)
    {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) (x : ℝ) :
    Real.exp h * heatPremiumPutWithExpiry p b t x ≤ heatPremiumPutWithExpiry p b (t + h) x := by
  let c := extendedLogBoundary p b
  let U := heatPremiumPutWithExpiry p b
  let u := fun z : ℝ × ℝ ↦ Real.exp h * U z.1 z.2 - U (z.1 + h) z.2
  have hc : Continuous c := continuous_extendedLogBoundary hb
  have hcμ (r : ℝ) (_ : 0 ≤ r) : c r ≤ mu p :=
    sub_le_self _ (extendedBoundaryGap_mem_Icc hb r).1
  have hmono : MonotoneOn c (Ici 0) := by
    intro r hr s hs hrs
    rw [show c r = logBoundary p b r from extendedLogBoundary_eq p b hr,
      show c s = logBoundary p b s from extendedLogBoundary_eq p b hs]
    have h := antitoneOn_boundaryGap hb hr hs hrs
    unfold boundaryGap at h
    linarith
  have hstop {r y : ℝ} (hr : 0 ≤ r) (hy : c r ≤ y) : u (r, y) ≤ 0 := by
    apply sub_nonpos.mpr
    change Real.exp h * U r y ≤ U (r + h) y
    have hmatch := heatPremiumPutWithExpiry_eq_payoff_of_logBoundary_le hb hr
      (by simpa only [c, extendedLogBoundary_eq p b hr] using hy)
    rw [show U r y = heatPayoff p r y from hmatch, ← heatPayoff_add_time]
    exact hPay (r + h) (add_nonneg hr hh) y
  have hu : ContinuousOn u {z | 0 ≤ z.1 ∧ z.2 ≤ c z.1} := by
    have hbase := continuousOn_heatPremiumPutWithExpiry hb
    have hnow : ContinuousOn (fun z : ℝ × ℝ ↦ U z.1 z.2) {z | 0 ≤ z.1 ∧ z.2 ≤ c z.1} :=
      hbase.mono (fun z hz ↦ ⟨hz.1, mem_univ z.2⟩)
    have hshift : Continuous (fun z : ℝ × ℝ ↦ (z.1 + h, z.2)) := by fun_prop
    have hlater : ContinuousOn (fun z : ℝ × ℝ ↦ U (z.1 + h) z.2) {z | 0 ≤ z.1 ∧ z.2 ≤ c z.1} :=
      hbase.comp hshift.continuousOn (fun z hz ↦ ⟨add_nonneg hz.1 hh, mem_univ z.2⟩)
    exact (hnow.const_mul (Real.exp h)).sub hlater
  have hinit (y : ℝ) (_ : y ≤ c 0) : u (0, y) ≤ 0 := by
    apply sub_nonpos.mpr
    change Real.exp h * U 0 y ≤ U (0 + h) y
    rw [show U 0 y = heatPayoff p 0 y from heatPremiumPutWithExpiry_zero p b y, ← heatPayoff_add_time]
    exact hPay (0 + h) (add_nonneg le_rfl hh) y
  have hgrowth (T : ℝ) (_ : 0 ≤ T) : ∃ C : ℝ, ∀ r ∈ Icc 0 T, ∀ y ≤ c r,
      u (r, y) ≤ C * Real.exp (-y) := by
    refine ⟨Real.exp (h + T + (1 + rho p) * mu p), fun r hr y hy ↦ ?_⟩
    have hU : U r y ≤ Real.exp (r + rho p * y) := by
      rcases hr.1.eq_or_lt with he | hpos
      · subst r
        rw [show U 0 y = heatPayoff p 0 y from heatPremiumPutWithExpiry_zero p b y]
        exact heatPayoff_le_exp p 0 y
      · rw [show U r y = heatPremiumPut p b r y from heatPremiumPutWithExpiry_of_pos p b hpos y]
        exact heatPremiumPut_le_exp b hpos.le y
    have hLater : 0 ≤ U (r + h) y := (heatPayoff_nonneg p (r + h) y).trans (hPay _ (add_nonneg hr.1 hh) _)
    calc
      u (r, y) ≤ Real.exp h * U r y := sub_le_self _ hLater
      _ ≤ Real.exp h * Real.exp (r + rho p * y) := mul_le_mul_of_nonneg_left hU (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_left (hy.trans (hcμ r hr.1)) (one_add_rho_pos p).le, hr.2]
  have hheat (r : ℝ) (hr : 0 < r) (y : ℝ) (hy : y < c r) :
      ∃ A B : ℝ, HasDerivAt (fun s ↦ u (s, y)) B r ∧ HasDerivAt (fun z ↦ u (r, z)) A y ∧
        HasDerivAt (deriv (fun z ↦ u (r, z))) B y := by
    have hrh := add_pos_of_pos_of_nonneg hr hh
    have hy' : y < c (r + h) := hy.trans_le (hmono hr.le hrh.le (le_add_of_nonneg_right hh))
    simp only [c, extendedLogBoundary_eq p b hr.le] at hy
    simp only [c, extendedLogBoundary_eq p b hrh.le] at hy'
    exact ((localHeatEquation_heatPremiumPutWithExpiry_of_lt_logBoundary hb hr hy).const_mul (Real.exp h)).sub
      (LocalHeatEquation.shift_time h (localHeatEquation_heatPremiumPutWithExpiry_of_lt_logBoundary hb hrh hy')) |>.2
  by_cases hx : c t ≤ x
  · exact sub_nonpos.mp (hstop ht hx)
  · exact sub_nonpos.mp (heat_nonpos_of_moving_left_boundary (T := t) hc.continuousOn hcμ hu hinit
      (fun r hr ↦ hstop hr.1 le_rfl) hgrowth hheat ht le_rfl (le_of_not_ge hx))

theorem monotoneOn_discountedHeatPremiumPutWithExpiry_of_payoff_domination {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hPay : ∀ t ≥ 0, ∀ x, heatPayoff p t x ≤ heatPremiumPutWithExpiry p b t x) (x : ℝ) :
    MonotoneOn (fun t ↦ Real.exp (-t) * heatPremiumPutWithExpiry p b t x) (Ici 0) := by
  intro s hs t _ hst
  have h := exp_mul_heatPremiumPutWithExpiry_le_of_payoff_domination hb hPay (sub_nonneg.mpr hst) hs x
  rw [show s + (t - s) = t by ring] at h
  calc
    _ = Real.exp (-t) * (Real.exp (t - s) * heatPremiumPutWithExpiry p b s x) := by
      rw [← mul_assoc, ← Real.exp_add, show -t + (t - s) = -s by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)

theorem heatPremiumPut_le_time_deriv_of_payoff_domination {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hPay : ∀ t ≥ 0, ∀ x, heatPayoff p t x ≤ heatPremiumPutWithExpiry p b t x)
    {t x : ℝ} (ht : 0 < t) (hx : x < extendedLogBoundary p b t) :
    heatPremiumPut p b t x ≤ deriv (fun s ↦ heatPremiumPut p b s x) t := by
  have hm := monotoneOn_discountedHeatPremiumPutWithExpiry_of_payoff_domination hb hPay x
  have hNonneg : 0 ≤ deriv (fun s ↦ Real.exp (-s) * heatPremiumPutWithExpiry p b s x) t := by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
    exact hm.derivWithin_nonneg
  rw [extendedLogBoundary_eq p b ht.le] at hx
  obtain ⟨_, B, hU, _, _⟩ := heatPremiumPutWithExpiry_heat_of_lt_logBoundary hb ht hx
  have hU' : HasDerivAt (fun s ↦ heatPremiumPut p b s x) B t := by
    refine hU.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (heatPremiumPutWithExpiry_of_pos p b hs x).symm
  have hE : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-(Real.exp (-t))) t := by
    simpa only [Pi.neg_apply, id_eq, mul_neg_one] using ((hasDerivAt_id t).neg).exp
  have hProd : HasDerivAt (fun s ↦ Real.exp (-s) * heatPremiumPutWithExpiry p b s x)
    (-(Real.exp (-t)) * heatPremiumPutWithExpiry p b t x + Real.exp (-t) * B) t := hE.mul hU
  rw [hProd.deriv, heatPremiumPutWithExpiry_of_pos p b ht x,
    show -(Real.exp (-t)) * heatPremiumPut p b t x + Real.exp (-t) * B =
      Real.exp (-t) * (B - heatPremiumPut p b t x) by ring] at hNonneg
  rw [hU'.deriv]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hNonneg (Real.exp_pos _))

end AmericanPut
