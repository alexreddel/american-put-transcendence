import AmericanPut.MainTheorem
import AmericanPut.Stochastic.GaussianPricing
import AmericanPut.Stochastic.Perpetual
import MathFin.Models.BlackScholes.American.Stopping.Regularity.BoundaryContinuity
import MathFin.Models.BlackScholes.American.Stopping.Regularity.BoundaryPhysicalUnits

/-! # Optimal stopping and the exercise-premium representation

MathFin defines the American put by optimal stopping in the usual Brownian
filtration. Its exercise threshold is the supremum of the in-the-money spots
where its stopping value equals the immediate payoff. This module transfers
the results for the premium representation to that stopping value.
-/

namespace AmericanPut.Stochastic

open Analysis Filter MeasureTheory ProbabilityTheory Set
open MathFin.BlackScholes.AmericanPut.Boundary
open MathFin.BlackScholes.AmericanPut.Stopping
open scoped NNReal Topology

/-- The zero-dividend optimal stopping put under the usual Brownian filtration.
The maturity is clipped to zero for negative real arguments. -/
noncomputable def optimalStoppingPut (p : Parameters) (stock time : ℝ) : ℝ :=
  brownianUsualAmericanPut p.strike p.rate 0 p.volatility stock time.toNNReal

/-- The contact-set threshold of the optimal stopping put in stock units. -/
noncomputable def optimalStoppingBoundary (p : Parameters) (time : ℝ) : ℝ :=
  brownianUsualExerciseBoundary p.strike p.rate 0 p.volatility time.toNNReal

/-- The stopping value is the supremum of the expected discounted intrinsic payoff
over the stopping rules bounded by maturity. -/
theorem optimalStoppingPut_eq_sSup (p : Parameters) (stock time : ℝ) :
    let μ := completedMeasure gaussianLimit
    let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
    optimalStoppingPut p stock time = sSup (range
      (fun rule : MathFin.StoppingRule brownianUsualFiltration time.toNNReal ↦
        ∫ ω, Real.exp (-p.rate * (rule.time ω : ℝ)) *
          max (p.strike - stock * Real.exp
            ((p.rate - p.volatility ^ 2 / 2) * (rule.time ω : ℝ) +
              p.volatility * brownian (rule.time ω) ω)) 0 ∂μ)) := by
  simp only [optimalStoppingPut, brownianUsualAmericanPut, americanPutValue, MathFin.stoppingValue,
    putRewardAt, putReward, MathFin.gbmValue, sub_zero, image_univ]

/-- The threshold is the supremum of the contact set restricted to stock prices
between zero and the strike. -/
theorem optimalStoppingBoundary_eq_sSup (p : Parameters) (time : ℝ) :
    optimalStoppingBoundary p time = sSup {stock : ℝ | 0 ≤ stock ∧ stock ≤ p.strike ∧
      optimalStoppingPut p stock time = p.strike - stock} := rfl

theorem optimalStoppingBoundary_at_expiry (p : Parameters) :
    optimalStoppingBoundary p 0 = p.strike := by
  unfold optimalStoppingBoundary brownianUsualExerciseBoundary
  rw [Real.toNNReal_zero]
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact threshold_at_expiry brownian_completed_measurable
    brownian_isPreBrownianReal_completed.eval_zero_ae_eq_zero p.strike_pos.le p.rate_pos.le

theorem optimalStoppingBoundary_eq_scaled_canonical (p : Parameters) {time : ℝ}
    (htime : 0 ≤ time) :
    optimalStoppingBoundary p time =
      p.strike * canonicalStockBoundary (normalizedRate p.rate p.volatility) 0
        (p.volatility ^ 2 / 2 * time) := by
  rcases htime.eq_or_lt with hzero | hpos
  · subst time
    rw [optimalStoppingBoundary_at_expiry, mul_zero,
      canonicalStockBoundary_initial (normalizedRate_pos p.rate_pos p.volatility_pos).le, mul_one]
  · simpa only [optimalStoppingBoundary, normalizedRate, mul_zero, zero_div] using
      brownianUsualExerciseBoundary_eq_scaled_canonical p.strike_pos p.rate_pos
        (le_refl (0 : ℝ)) p.rate_pos.le p.volatility_pos hpos

theorem optimalStoppingBoundary_continuousOn (p : Parameters) :
    ContinuousOn (optimalStoppingBoundary p) (Ici 0) := by
  have hk := normalizedRate_pos p.rate_pos p.volatility_pos
  have hscale : Continuous (fun time : ℝ ↦ p.volatility ^ 2 / 2 * time) :=
    continuous_const.mul continuous_id
  have hmap : MapsTo (fun time : ℝ ↦ p.volatility ^ 2 / 2 * time) (Ici 0) (Ici 0) := by
    intro time htime
    change 0 ≤ p.volatility ^ 2 / 2 * time
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) htime
  exact (continuousOn_const.mul
    ((canonicalStockBoundary_continuousOn hk le_rfl hk.le).comp hscale.continuousOn hmap)).congr
      (fun _ htime ↦ optimalStoppingBoundary_eq_scaled_canonical p htime)

theorem optimalStoppingBoundary_antitone (p : Parameters) :
    Antitone (optimalStoppingBoundary p) := by
  intro start finish htime
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact threshold_antitone_horizon (𝓕 := brownianUsualFiltration) (q := 0)
    (σ := p.volatility) brownian_completed_measurable
    brownian_isPreBrownianReal_completed.eval_zero_ae_eq_zero p.strike_pos.le p.rate_pos.le
    (Real.toNNReal_mono htime)

theorem optimalStoppingBoundary_interior (p : Parameters) {time : ℝ} (htime : 0 < time) :
    optimalStoppingBoundary p time ∈ Ioo 0 p.strike := by
  have hk := normalizedRate_pos p.rate_pos p.volatility_pos
  have hscale : 0 < p.volatility ^ 2 / 2 * time :=
    mul_pos (div_pos (sq_pos_of_pos p.volatility_pos) (by norm_num)) htime
  rw [optimalStoppingBoundary_eq_scaled_canonical p htime.le]
  refine ⟨mul_pos p.strike_pos (canonicalStockBoundary_pos hk le_rfl hk.le hscale.le), ?_⟩
  simpa only [mul_one] using
    mul_lt_mul_of_pos_left (canonicalStockBoundary_lt_one (h := 0) hk.le hscale) p.strike_pos

theorem optimalStoppingBoundary_tendsto (p : Parameters) :
    Tendsto (optimalStoppingBoundary p) atTop (𝓝 (perpetualBoundary p)) := by
  let k := normalizedRate p.rate p.volatility
  have hk : 0 < k := normalizedRate_pos p.rate_pos p.volatility_pos
  have hscale : 0 < p.volatility ^ 2 / 2 :=
    div_pos (sq_pos_of_pos p.volatility_pos) (by norm_num)
  have htime : Tendsto (fun time : ℝ ↦ p.volatility ^ 2 / 2 * time) atTop atTop :=
    tendsto_id.const_mul_atTop hscale
  have hlimit := ((canonicalStockBoundary_tendsto hk).comp htime).const_mul p.strike
  have hperpetual : p.strike * (k / (1 + k)) = perpetualBoundary p := by
    have hvol : p.volatility ^ 2 ≠ 0 := pow_ne_zero _ p.volatility_pos.ne'
    dsimp only [k, normalizedRate, perpetualBoundary]
    rw [show 1 + 2 * p.rate / p.volatility ^ 2 =
        (p.volatility ^ 2 + 2 * p.rate) / p.volatility ^ 2 by rw [add_div, div_self hvol],
      div_div_div_cancel_right₀ hvol, ← mul_div_assoc]
  rw [hperpetual] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with time htime
  exact (optimalStoppingBoundary_eq_scaled_canonical p htime).symm

theorem perpetualBoundary_le_optimalStoppingBoundary (p : Parameters) (time : ℝ) :
    perpetualBoundary p ≤ optimalStoppingBoundary p time := by
  apply le_of_tendsto (optimalStoppingBoundary_tendsto p)
  filter_upwards [eventually_ge_atTop time] with future hfuture
  exact optimalStoppingBoundary_antitone p hfuture

/-- The contact-set supremum is attained. -/
theorem optimalStoppingPut_at_boundary (p : Parameters) (time : ℝ) :
    optimalStoppingPut p (optimalStoppingBoundary p time) time =
      p.strike - optimalStoppingBoundary p time := by
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  have hcontact := threshold_mem_exerciseSet (𝓕 := brownianUsualFiltration) (q := 0)
    (σ := p.volatility) (T := time.toNNReal) brownian_completed_measurable
    brownian_isPreBrownianReal_completed.eval_zero_ae_eq_zero p.strike_pos.le p.rate_pos.le
  exact hcontact.2.2

/-- The early-exercise premium identity in physical units for the stopping value. -/
def HasEarlyExercisePremium (p : Parameters) : Prop :=
  ∀ stock > 0, ∀ time > 0,
    optimalStoppingPut p stock time = premiumPut p (optimalStoppingBoundary p) stock time

/-- The normalized stopping-value representation implies the physical premium identity. -/
theorem hasEarlyExercisePremium_of_gaussianPremium (p : Parameters)
    (hgaussian : ∀ x t, 0 < t →
      canonicalPrice (normalizedRate p.rate p.volatility) 0 x t =
        gaussianPremiumPut (normalizedRate p.rate p.volatility)
          (canonicalLogBoundary (normalizedRate p.rate p.volatility) 0) x t) :
    HasEarlyExercisePremium p := by
  intro stock hstock time htime
  have hk : diffusionDiscountRate p = normalizedRate p.rate p.volatility := by
    unfold diffusionDiscountRate diffusionTimeScale normalizedRate
    rw [div_div_eq_mul_div, mul_comm p.rate]
  have hz : normalizedRate 0 p.volatility = 0 := by simp [normalizedRate]
  have hboundary (t : ℝ) (ht : 0 < t) :
      optimalStoppingBoundary p t = p.strike * Real.exp
        (canonicalLogBoundary (normalizedRate p.rate p.volatility) 0 (diffusionTimeScale p * t)) := by
    simpa only [optimalStoppingBoundary, diffusionTimeScale, hz] using
      brownianUsualExerciseBoundary_normalization p.strike_pos p.rate_pos le_rfl p.rate_pos.le
        p.volatility_pos ht
  calc
    optimalStoppingPut p stock time = p.strike *
        canonicalPrice (normalizedRate p.rate p.volatility) 0 (Real.log (stock / p.strike))
          (diffusionTimeScale p * time) := by
      simpa only [optimalStoppingPut, diffusionTimeScale, hz, Real.coe_toNNReal _ htime.le] using
        brownianUsualAmericanPut_normalization (q := 0) p.strike_pos p.rate_pos.le
          p.volatility_pos hstock time.toNNReal
    _ = premiumPut p (optimalStoppingBoundary p) stock time := by
      rw [hgaussian _ _ (mul_pos (diffusionTimeScale_pos p) htime),
        premiumPut_eq_gaussianPremiumPut hboundary hstock htime, hk]

/-- The premium identity implies the premium-equation specification at the stopping boundary. -/
theorem optimalStoppingBoundary_isExerciseBoundary_of_premium (p : Parameters)
    (hpremium : HasEarlyExercisePremium p) : IsExerciseBoundary p (optimalStoppingBoundary p) :=
  { continuous := optimalStoppingBoundary_continuousOn p
    antitone := (optimalStoppingBoundary_antitone p).antitoneOn (Ici 0)
    expiry := optimalStoppingBoundary_at_expiry p
    interior := fun _ htime ↦ optimalStoppingBoundary_interior p htime
    perpetual := optimalStoppingBoundary_tendsto p
    premium := fun time htime ↦
      (optimalStoppingPut_at_boundary p time).symm.trans
        (hpremium _ (optimalStoppingBoundary_interior p htime).1 time htime) }

private theorem differentiallyTranscendentalOn_of_eqOn {f g : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hfg : EqOn f g I) (hg : DifferentiallyTranscendentalOn g I) :
    DifferentiallyTranscendentalOn f I := by
  intro n Q hQ hzero
  apply hg n Q hQ
  intro t ht
  have heval : evalDifferentialPolynomial Q g t = evalDifferentialPolynomial Q f t := by
    unfold evalDifferentialPolynomial
    apply congrArg (fun values : Fin (n + 2) → ℂ ↦ Q.eval values)
    funext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    simpa only [Fin.cases_succ] using congrArg Complex.ofReal
      (hfg.iteratedDeriv_of_isOpen hI (j : ℕ) ht).symm
  exact heval.trans (hzero ht)

/-- The fixed-spot optimal stopping price is differentially transcendental on an open
set of continuation maturities under the premium identity. -/
theorem optimalStoppingPut_differentiallyTranscendental_of_premium (p : Parameters)
    (hpremium : HasEarlyExercisePremium p)
    (stock : ℝ) (hstock : perpetualBoundary p < stock) (I : Set ℝ)
    (hI : IsOpen I) (hInonempty : I.Nonempty)
    (hIcont : I ⊆ continuationMaturities (optimalStoppingBoundary p) stock) :
    DifferentiallyTranscendentalOn (optimalStoppingPut p stock) I := by
  have hb := optimalStoppingBoundary_isExerciseBoundary_of_premium p hpremium
  exact differentiallyTranscendentalOn_of_eqOn hI
    (fun time htime ↦ hpremium stock ((perpetualBoundary_pos p).trans hstock) time (hIcont htime).1)
    (putPrice_differentiallyTranscendental p (optimalStoppingBoundary p) hb stock hstock I hI
      hInonempty hIcont)

/-- The optimal stopping boundary is differentially transcendental on an open set
of positive maturities under the premium identity. -/
theorem optimalStoppingBoundary_differentiallyTranscendental_of_premium (p : Parameters)
    (hpremium : HasEarlyExercisePremium p) (I : Set ℝ) (hI : IsOpen I)
    (hInonempty : I.Nonempty) (hIpos : I ⊆ Ioi 0) :
    DifferentiallyTranscendentalOn (optimalStoppingBoundary p) I :=
  theoremA p _ (optimalStoppingBoundary_isExerciseBoundary_of_premium p hpremium) I hI hInonempty
    hIpos

end AmericanPut.Stochastic
