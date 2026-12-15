import AmericanPut.Analysis.ComplexNormalCDF
import AmericanPut.Analysis.InitialContinuation
import AmericanPut.Analysis.LogStockPremium
import AmericanPut.Analysis.NormalizationTransfer
import AmericanPut.Analysis.NormalPremiumAnalyticity
import AmericanPut.Analysis.SectorIntegral

/-!
# Analyticity of the fixed-stock price

The exercise-premium price equals the payoff on the exercise side. On the
continuation side local complex Gaussian integral estimates prove that the price
is analytic. An analytic differential equation therefore propagates to late times.
-/

namespace AmericanPut

open Filter Set
open scoped Topology

/-- The positive maturities for which a fixed stock price lies in continuation. -/
def continuationMaturities (b : ℝ → ℝ) (stock : ℝ) : Set ℝ :=
  {t | 0 < t ∧ b t < stock}

theorem isOpen_continuationMaturities {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (stock : ℝ) : IsOpen (continuationMaturities b stock) := by
  refine isOpen_iff_mem_nhds.mpr fun t ht ↦ ?_
  have ht' : 0 < t := ht.1
  have hc : ContinuousAt b t := (hb.continuous t ht'.le).continuousAt (Ici_mem_nhds ht')
  exact (show ∀ᶠ u in 𝓝 t, 0 < u from Ioi_mem_nhds ht').and
    (hc.eventually_lt continuousAt_const ht.2)

theorem convex_continuationMaturities {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (stock : ℝ) : Convex ℝ (continuationMaturities b stock) := by
  apply convex_iff_ordConnected.mpr
  refine ⟨fun a ha c _ t ht ↦ ?_⟩
  have ht' : 0 < t := ha.1.trans_le ht.1
  exact ⟨ht', (hb.antitone ha.1.le ht'.le ht.1).trans_lt ha.2⟩

theorem eventually_mem_continuationMaturities {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {stock : ℝ} (hstock : perpetualBoundary p < stock) :
    ∀ᶠ t in atTop, t ∈ continuationMaturities b stock :=
  (eventually_gt_atTop 0).and (hb.perpetual.eventually_lt tendsto_const_nhds hstock)

/-- The exact premium representation gives the intrinsic payoff at positive exercise maturities. -/
theorem premiumPut_eq_sub_of_le_exerciseBoundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {stock t : ℝ} (hstock : 0 < stock) (ht : 0 < t)
    (hstop : stock ≤ b t) : premiumPut p b stock t = p.strike - stock := by
  let s := diffusionTimeScale p * t
  let x := Real.log (stock / p.strike)
  have hs : 0 < s := mul_pos (diffusionTimeScale_pos p) ht
  have htime : s / diffusionTimeScale p = t := by
    dsimp [s]
    field_simp [(diffusionTimeScale_pos p).ne']
  have hlog : x ≤ logStockBoundary p b s := by
    rw [logStockBoundary, htime]
    exact Real.log_le_log (div_pos hstock p.strike_pos)
      (div_le_div_of_nonneg_right hstop p.strike_pos.le)
  have h := logStockPremium_eq_payoff_of_le_logStockBoundary hb hs hlog
  rw [logStockPremium_eq, htime] at h
  have hexp : Real.exp x = stock / p.strike := Real.exp_log (div_pos hstock p.strike_pos)
  have hS : p.strike * (stock / p.strike) = stock := by field_simp [p.strike_pos.ne']
  rw [hexp, hS, max_eq_left] at h
  · have h' : premiumPut p b stock t / p.strike = (p.strike - stock) / p.strike := by
      simpa only [sub_div, div_self p.strike_pos.ne'] using h
    exact (div_left_inj₀ p.strike_pos.ne').mp h'
  · exact sub_nonneg.mpr ((div_le_one p.strike_pos).mpr (hstop.trans (hb.interior _ ht).2.le))

/-- An analytic differential relation on an open subset of the continuation
interval holds eventually if the stock price exceeds the perpetual threshold. -/
theorem premiumPut_relation_eventually_atTop {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {stock : ℝ} (hstock : perpetualBoundary p < stock)
    (hA : AnalyticOnNhd ℝ (premiumPut p b stock) (continuationMaturities b stock))
    {I : Set ℝ} (hI : IsOpen I) (hInonempty : I.Nonempty) (hsub : I ⊆ continuationMaturities b stock)
    {n : ℕ} (P : MvPolynomial (Fin (n + 2)) ℂ)
    (hEq : EqOn (evalDifferentialPolynomial P (premiumPut p b stock)) 0 I) :
    ∀ᶠ t in atTop, evalDifferentialPolynomial P (premiumPut p b stock) t = 0 := by
  obtain ⟨t, ht⟩ := hInonempty
  have hP : AnalyticOnNhd ℝ (evalDifferentialPolynomial P (premiumPut p b stock))
      (continuationMaturities b stock) := fun s hs ↦ analyticAt_evalDifferentialPolynomial (hA s hs) P
  have hall := hP.eqOn_of_preconnected_of_eventuallyEq (fun _ _ ↦ analyticAt_const)
    (convex_continuationMaturities hb stock).isPreconnected (hsub ht)
    (Filter.mem_of_superset (hI.mem_nhds ht) hEq)
  exact (eventually_mem_continuationMaturities hb hstock).mono (fun _ hs ↦ hall hs)

end AmericanPut

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ComplexOrder Interval Topology

set_option maxHeartbeats 1000000

private noncomputable def pricingNormalParameters (p : Parameters) (drift rate : ℝ)
    (hRate : 0 ≤ rate) : NormalPremiumParameters :=
  ⟨p.volatility, p.volatility_pos, drift, rate, hRate⟩

private noncomputable def cashTailParameters (p : Parameters) : NormalPremiumParameters :=
  pricingNormalParameters p (p.rate - p.volatility ^ 2 / 2) p.rate p.rate_pos.le

private noncomputable def stockTailParameters (p : Parameters) : NormalPremiumParameters :=
  pricingNormalParameters p (p.rate - p.volatility ^ 2 / 2 + p.volatility ^ 2) 0 le_rfl

private theorem discountedNormalTail_cash (p : Parameters) {stock level t : ℝ}
    (hstock : 0 < stock) (hlevel : 0 < level) :
    discountedNormalTail (cashTailParameters p) stock (Real.log level) t =
      Real.exp (-p.rate * t) * normalCDF (-d₂ p stock level t) := by
  unfold discountedNormalTail normalPremiumArgument d₂
  rw [Real.log_div hstock.ne' hlevel.ne', ← neg_div]
  dsimp only [cashTailParameters, pricingNormalParameters]
  congr 2
  ring

private theorem discountedNormalTail_stock (p : Parameters) {stock level t : ℝ}
    (hstock : 0 < stock) (hlevel : 0 < level) (ht : 0 < t) :
    discountedNormalTail (stockTailParameters p) stock (Real.log level) t =
      normalCDF (-d₁ p stock level t) := by
  unfold discountedNormalTail normalPremiumArgument d₁ d₂
  rw [Real.log_div hstock.ne' hlevel.ne']
  simp only [stockTailParameters, pricingNormalParameters, neg_zero, zero_mul, Real.exp_zero, one_mul]
  congr 1
  field_simp [p.volatility_pos.ne', (Real.sqrt_pos.mpr ht).ne']
  rw [Real.sq_sqrt ht.le]
  ring

private theorem analyticAt_europeanPut {p : Parameters} {stock t : ℝ}
    (hstock : 0 < stock) (ht : 0 < t) : AnalyticAt ℝ (europeanPut p stock) t := by
  have hCash := analyticAt_discountedNormalTail (cashTailParameters p) stock (Real.log p.strike) ht
  have hStock := analyticAt_discountedNormalTail (stockTailParameters p) stock (Real.log p.strike) ht
  refine ((analyticAt_const (v := p.strike) |>.fun_mul hCash).fun_sub
    (analyticAt_const (v := stock) |>.fun_mul hStock)).congr ?_
  filter_upwards [Ioi_mem_nhds ht] with t ht'
  simp only [europeanPut, discountedNormalTail_cash p hstock p.strike_pos,
    discountedNormalTail_stock p hstock p.strike_pos ht', mul_assoc]

/-- At a fixed stock price, the early-exercise premium is analytic in time
at every continuation point where the exercise boundary is analytic. -/
theorem analyticAt_premiumPut_of_boundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {stock t : ℝ} (ht : t ∈ continuationMaturities b stock)
    (hbA : AnalyticAt ℝ b t) : AnalyticAt ℝ (premiumPut p b stock) t := by
  have hstock : 0 < stock := (boundary_pos_of_nonneg hb ht.1.le).trans ht.2
  let ℓ (t : ℝ) := Real.log (b (max 0 t))
  have hℓ : Continuous ℓ :=
    ((hb.continuous).log fun s hs ↦ (boundary_pos_of_nonneg hb hs).ne').comp_continuous
      (continuous_const.max continuous_id) (fun s ↦ le_max_left 0 s)
  have hlt : ℓ t < Real.log stock := by
    dsimp only [ℓ]
    rw [max_eq_right ht.1.le]
    exact Real.log_lt_log (boundary_pos_of_nonneg hb ht.1.le) ht.2
  have hℓA : AnalyticAt ℝ ℓ t := by
    apply (hbA.log (boundary_pos_of_nonneg hb ht.1.le)).congr
    filter_upwards [Ioi_mem_nhds ht.1] with s hs
    simp only [ℓ, max_eq_right (show 0 < s from hs).le]
  have hI := analyticAt_discountedNormalPremium (cashTailParameters p) hℓ ht.1 hlt hℓA
  refine ((analyticAt_europeanPut (p := p) hstock ht.1).fun_add
    ((analyticAt_const (v := p.rate * p.strike)).fun_mul hI)).congr ?_
  filter_upwards [Ioi_mem_nhds ht.1] with s hs
  symm
  unfold premiumPut
  congr 2
  apply intervalIntegral.integral_congr_Ioo_of_le hs.le
  intro v hv
  have hrem := sub_pos.mpr hv.2
  simp only [ℓ, max_eq_right hrem.le, discountedNormalTail_cash p hstock
    (boundary_pos_of_nonneg hb hrem.le)]

/-- The exact fixed-stock premium price is analytic throughout continuation
when the exercise boundary is analytic at positive maturities. -/
theorem analyticOnNhd_premiumPut_continuation {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hbA : AnalyticOnNhd ℝ b (Ioi 0)) (stock : ℝ) :
    AnalyticOnNhd ℝ (premiumPut p b stock) (continuationMaturities b stock) :=
  fun t ht ↦ analyticAt_premiumPut_of_boundary hb ht (hbA t ht.1)

end AmericanPut.Analysis
