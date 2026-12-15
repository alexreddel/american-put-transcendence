import AmericanPut.Stochastic.BrownianExponential
import AmericanPut.Stochastic.MaturityContinuity
import AmericanPut.Stochastic.StoppingSampling

/-! # Uniform continuity in the initial stock price -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]
  (p : Dividends.Parameters) (μ : Measure Ω) [IsProbabilityMeasure μ]
  (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ)

private theorem stoppedStockIntegral_le_one
    (hW : IsBrownianReal W μ)
    (hM : Martingale (brownianExponential W p.volatility) F μ)
    {T : ℝ≥0} (i : BoundedStoppingRule F T) :
    Integrable (fun ω ↦ Real.exp (-p.rate * (i.time ω : ℝ)) *
      stockProcess p W 1 (i.time ω) ω) μ ∧
    (∫ ω, Real.exp (-p.rate * (i.time ω : ℝ)) * stockProcess p W 1 (i.time ω) ω ∂μ) ≤ 1 := by
  let M := brownianExponential W p.volatility
  let D (ω : Ω) := Real.exp (-p.dividend * (i.time ω : ℝ))
  have hcont : ∀ᵐ ω ∂μ, Continuous (M · ω) := by
    filter_upwards [hW.cont] with ω hω
    unfold M brownianExponential
    fun_prop
  obtain ⟨hMi, hmean⟩ := integral_martingale_at_rule hM hcont i
  have hzero : ∫ ω, M 0 ω ∂μ = 1 := by
    calc
      _ = ∫ _ : Ω, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
        simp [M, brownianExponential, hω]
      _ = 1 := by simp
  have hfactor (ω : Ω) :
      Real.exp (-p.rate * (i.time ω : ℝ)) * stockProcess p W 1 (i.time ω) ω =
        D ω * M (i.time ω) ω := by
    rw [stockProcess, one_mul]
    unfold D M brownianExponential Dividends.drift Dividends.diffusionTimeScale
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hid : Measurable i.time := by
    simpa only [WithTop.untopD_coe] using i.isStoppingTime.measurable'.untopD (0 : ℝ≥0)
  have hD : Measurable D := Real.measurable_exp.comp
    (measurable_const.mul (NNReal.continuous_coe.measurable.comp hid))
  have hDle (ω : Ω) : D ω ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.dividend_nonneg) (i.time ω).2)
  have hle (ω : Ω) : D ω * M (i.time ω) ω ≤ M (i.time ω) ω :=
    mul_le_of_le_one_left (Real.exp_nonneg _) (hDle ω)
  have hI : Integrable (fun ω ↦ D ω * M (i.time ω) ω) μ := by
    apply hMi.mono' (hD.aestronglyMeasurable.mul hMi.aestronglyMeasurable)
    exact Eventually.of_forall fun ω ↦
      (Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).trans_le (hle ω)
  simp_rw [hfactor]
  exact ⟨hI, (integral_mono hI hMi hle).trans_eq (hmean.trans hzero)⟩

/-- Under the discounted-stock martingale, the put value is 1-Lipschitz in spot.
The bound is uniform in maturity. -/
theorem lipschitzOnWith_optimalStoppingPut (hWm : Measurable W.uncurry)
    (hW : IsBrownianReal W μ) (hM : Martingale (brownianExponential W p.volatility) F μ)
    (T : ℝ≥0) :
    LipschitzOnWith 1 (fun stock ↦ optimalStoppingPut p μ F W stock T) (Ici 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  let V (s : ℝ) := optimalStoppingPut p μ F W s T
  have h (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : V s ≤ V t + |s - t| := by
    apply csSup_le (stoppingValues_nonempty p μ F W s T)
    rintro _ ⟨τ, hτ, hτT, rfl⟩
    let i : BoundedStoppingRule F T := ⟨τ, hτ, hτT⟩
    let Q (ω : Ω) := Real.exp (-p.rate * (τ ω : ℝ)) * stockProcess p W 1 (τ ω) ω
    obtain ⟨hQi, hQ⟩ := stoppedStockIntegral_le_one p μ F W hW hM i
    have hτm : Measurable τ := by
      simpa only [WithTop.untopD_coe] using hτ.measurable'.untopD (0 : ℝ≥0)
    let f (s : ℝ) := discountedPutPayoff p W s τ
    have hf (s : ℝ) (hs : 0 ≤ s) : Integrable (f s) μ :=
      integrable_discountedPutPayoff_of_measurable_time p μ W hWm hs hτm
    have hpoint (ω : Ω) : f s ω ≤ f t ω + |s - t| * Q ω := by
      let a := Real.exp (Dividends.drift p * (τ ω : ℝ) + p.volatility * W (τ ω) ω)
      let d := Real.exp (-p.rate * (τ ω : ℝ))
      have he : (p.strike - s * a) - (p.strike - t * a) = -(s - t) * a := by ring
      have ha := abs_max_sub_max_le_abs (p.strike - s * a) (p.strike - t * a) 0
      rw [he, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ a from Real.exp_nonneg _)] at ha
      have hmax := (le_abs_self _).trans ha
      have hd := mul_le_mul_of_nonneg_left hmax (show 0 ≤ d from Real.exp_nonneg _)
      change d * max (p.strike - s * a) 0 ≤ d * max (p.strike - t * a) 0 + |s - t| * (d * (1 * a))
      rw [one_mul]
      rw [mul_sub, mul_left_comm d] at hd
      linarith only [hd]
    calc
      _ ≤ ∫ ω, f t ω + |s - t| * Q ω ∂μ :=
        integral_mono (hf s hs) ((hf t ht).add (hQi.const_mul _)) hpoint
      _ = (∫ ω, f t ω ∂μ) + |s - t| * ∫ ω, Q ω ∂μ := by
        rw [integral_add (hf t ht) (hQi.const_mul _), integral_const_mul]
      _ ≤ V t + |s - t| := add_le_add
        (le_csSup (stoppingValues_bddAbove p μ F W ht T) ⟨τ, hτ, hτT, rfl⟩)
        (mul_le_of_le_one_right (abs_nonneg _) hQ)
  change |V x - V y| ≤ |x - y|
  have hyx := h y x hy hx
  rw [abs_sub_comm y x] at hyx
  exact abs_le.mpr ⟨by linarith, by linarith [h x y hx hy]⟩

/-- Joint continuity of the Brownian stopping value in nonnegative spot and maturity. -/
theorem continuousOn_optimalStoppingPut_spot_maturity (hWm : Measurable W.uncurry)
    (hW : IsBrownianReal W μ) (hM : Martingale (brownianExponential W p.volatility) F μ) :
    ContinuousOn (fun z : ℝ × ℝ≥0 ↦ optimalStoppingPut p μ F W z.1 z.2)
      (Ici 0 ×ˢ (univ : Set ℝ≥0)) := by
  intro z hz
  let V := optimalStoppingPut p μ F W
  let s : Set (ℝ × ℝ≥0) := Ici 0 ×ˢ (univ : Set ℝ≥0)
  have hfst : Tendsto Prod.fst (𝓝[s] z) (𝓝 z.1) := continuous_fst.continuousWithinAt
  have hsnd : Tendsto Prod.snd (𝓝[s] z) (𝓝 z.2) := continuous_snd.continuousWithinAt
  have hv : Tendsto (fun y : ℝ × ℝ≥0 ↦ V z.1 y.2) (𝓝[s] z) (𝓝 (V z.1 z.2)) :=
    (continuous_optimalStoppingPut p μ F W hWm hW hz.1).continuousAt.tendsto.comp hsnd
  have hsums := Tendsto.add (tendsto_iff_dist_tendsto_zero.mp hfst)
    (tendsto_iff_dist_tendsto_zero.mp hv)
  rw [add_zero] at hsums
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsums
  · exact Eventually.of_forall fun _ ↦ dist_nonneg
  · filter_upwards [self_mem_nhdsWithin (s := s) (a := z)] with y hy
    have hl : dist (V y.1 y.2) (V z.1 y.2) ≤ dist y.1 z.1 := by
      simpa only [NNReal.coe_one, one_mul] using
        (lipschitzOnWith_optimalStoppingPut p μ F W hWm hW hM y.2).dist_le_mul y.1 hy.1 z.1 hz.1
    change dist (V y.1 y.2) (V z.1 z.2) ≤ dist y.1 z.1 + dist (V z.1 y.2) (V z.1 z.2)
    calc
      dist (V y.1 y.2) (V z.1 z.2) ≤ dist (V y.1 y.2) (V z.1 y.2) + dist (V z.1 y.2) (V z.1 z.2) :=
        dist_triangle _ _ _
      _ ≤ dist y.1 z.1 + dist (V z.1 y.2) (V z.1 z.2) :=
        add_le_add hl (le_refl (dist (V z.1 y.2) (V z.1 z.2)))

end AmericanPut.Stochastic
