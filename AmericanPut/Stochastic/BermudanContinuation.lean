import AmericanPut.Stochastic.BermudanConvergence
import AmericanPut.Stochastic.BermudanPremium
import AmericanPut.Stochastic.GaussianEscape

/-! # Vanishing of the one-step source in the continuation region -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

private theorem integrable_bermudan_step (p : Dividends.Parameters) (δ : ℝ≥0) (N : ℕ) (x : ℝ) :
    Integrable (fun z ↦ bermudanPrice p δ N (stockTransition p δ x z)) (gaussianReal 0 δ) := by
  have hM : Measurable (stockTransition p δ x) := by unfold stockTransition; fun_prop
  refine (integrable_const p.strike).mono'
    ((measurable_bermudanPrice p δ N).comp hM).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  obtain ⟨h₀, h₁⟩ := bermudanPrice_bounds p δ N (stockTransition p δ x z)
  rwa [Real.norm_of_nonneg h₀]

theorem antitone_bermudanPrice (p : Dividends.Parameters) (δ : ℝ≥0) (N : ℕ) :
    Antitone (bermudanPrice p δ N) := by
  have hP : Antitone (bermudanPayoff p) := fun x y hxy ↦
    max_le_max (sub_le_sub_left (max_le_max hxy le_rfl) _) le_rfl
  induction N with
  | zero => exact hP
  | succ N hN =>
    intro x y hxy
    simp only [bermudanPrice]
    refine max_le_max (hP hxy) (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
    exact integral_mono (integrable_bermudan_step p δ N y) (integrable_bermudan_step p δ N x)
      (fun z ↦ hN (mul_le_mul_of_nonneg_right hxy (Real.exp_nonneg _)))

private theorem tendsto_gaussianReal_measure_Iic_one {a : ℝ} (ha : 0 < a)
    {δ : ℕ → ℝ≥0} (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ (gaussianReal 0 (δ n)).real (Iic a)) atTop (𝓝 1) := by
  have hlim' : Tendsto (fun n ↦ (δ n : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.mpr hlim
  have hE : Tendsto (fun n ↦ gaussianEscape 0 a (δ n)) atTop (𝓝 0) := by
    have h := (tendsto_gaussianEscape_div 0 ha hδ hlim).mul hlim'
    rw [zero_mul] at h
    exact h.congr fun n ↦ div_mul_cancel₀ _ (show (0 : ℝ) < δ n from hδ n).ne'
  have hE' : Tendsto (fun n ↦ 1 - gaussianEscape 0 a (δ n)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hE
  apply hE'.congr
  intro n
  simp only [gaussianEscape, zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one]
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]

private theorem eventually_bermudan_step_lower (p : Dividends.Parameters)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) {δ : ℕ → ℝ≥0} {N : ℕ → ℕ}
    (hlim : Tendsto δ atTop (𝓝 0)) :
    ∃ a > 0, ∀ᶠ n in atTop,
      bermudanPrice p (δ n) (N n) y * (gaussianReal 0 (δ n)).real (Iic a) ≤
        gaussianStockStep p (δ n) (bermudanPrice p (δ n) (N n)) x := by
  let a := Real.log (y / x) / (2 * p.volatility)
  have hyx : 1 < y / x := (lt_div_iff₀ hx).mpr (by simpa using hxy)
  have hlog := Real.log_pos hyx
  have ha : 0 < a := div_pos hlog (mul_pos (by norm_num) p.volatility_pos)
  have hlim' : Tendsto (fun n ↦ (δ n : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.mpr hlim
  have hD : Tendsto (fun n ↦ Dividends.drift p * (δ n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim'.const_mul (Dividends.drift p)
  refine ⟨a, ha, ?_⟩
  filter_upwards [(tendsto_order.mp hD).2 _ (half_pos hlog)] with n hn
  let A := bermudanPrice p (δ n) (N n)
  let ν := gaussianReal 0 (δ n)
  have hstock (z : ℝ) (hz : z ≤ a) : stockTransition p (δ n) x z ≤ y := by
    have hvol : p.volatility * a = Real.log (y / x) / 2 := by
      dsimp only [a]
      field_simp [p.volatility_pos.ne']
    have hexp : Dividends.drift p * (δ n : ℝ) + p.volatility * z ≤ Real.log (y / x) := by
      linarith [mul_le_mul_of_nonneg_left hz p.volatility_pos.le]
    calc
      _ ≤ x * Real.exp (Real.log (y / x)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hx.le
      _ = y := by
        rw [Real.exp_log (zero_lt_one.trans hyx)]
        field_simp
  have hI : Integrable ((Iic a).indicator (fun _ : ℝ ↦ A y)) ν :=
    (integrable_const _).indicator measurableSet_Iic
  unfold gaussianStockStep
  calc
    _ = ∫ z, (Iic a).indicator (fun _ : ℝ ↦ A y) z ∂ν := by
      rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := by
      apply integral_mono hI (integrable_bermudan_step p (δ n) (N n) x)
      intro z
      by_cases hz : z ≤ a
      · rw [indicator_of_mem (show z ∈ Iic a from hz)]
        exact antitone_bermudanPrice p (δ n) (N n) (hstock z hz)
      · rw [indicator_of_notMem (show z ∉ Iic a from hz)]
        exact (bermudanPrice_bounds p (δ n) (N n) _).1

private theorem antitone_gaussianStockStep_bermudanPrice (p : Dividends.Parameters) (δ : ℝ≥0) (N : ℕ) :
    Antitone (gaussianStockStep p δ (bermudanPrice p δ N)) := by
  intro x y hxy
  exact integral_mono (integrable_bermudan_step p δ N y) (integrable_bermudan_step p δ N x)
    (fun z ↦ antitone_bermudanPrice p δ N (mul_le_mul_of_nonneg_right hxy (Real.exp_nonneg _)))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- At a strict continuation point, the one-step continuation value eventually exceeds
the immediate payoff along every converging sequence of spots and exercise maturities. -/
theorem eventually_bermudanCorrection_eq_zero_of_continuation (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W μ)
    (hm : ∀ t, StronglyMeasurable (W t)) (hWm : Measurable W.uncurry)
    {x : ℝ} (hx : 0 < x) {stock : ℕ → ℝ} (hstock : Tendsto stock atTop (𝓝 x))
    {T : ℝ≥0} (hT : 0 < T) {δ : ℕ → ℝ≥0} {N : ℕ → ℕ}
    (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hNlim : Tendsto (fun n ↦ gridDate (δ n) (N n)) atTop (𝓝 T))
    (hcont : bermudanPayoff p x < optimalStoppingPut p μ (Filtration.natural W hm) W x T) :
    ∀ᶠ n in atTop, bermudanCorrection p (δ n) (N n) (stock n) = 0 := by
  let F := Filtration.natural W hm
  let V (y : ℝ) := optimalStoppingPut p μ F W y T
  have hVc : ContinuousAt V x :=
    ((continuousOn_optimalStoppingPut p μ F W hWm hW T) x hx.le).continuousAt (Ici_mem_nhds hx)
  have hnear : ∀ᶠ y in 𝓝[>] x, bermudanPayoff p x < V y :=
    nhdsWithin_le_nhds (continuousAt_const.eventually_lt hVc hcont)
  obtain ⟨y, hVy, hy⟩ := (hnear.and (self_mem_nhdsWithin (a := x) (s := Ioi x))).exists
  let z := (x + y) / 2
  have hxy : x < y := hy
  have hxz : x < z := by dsimp [z]; linarith
  have hzy : z < y := by dsimp [z]; linarith
  obtain ⟨a, ha, hB⟩ := eventually_bermudan_step_lower p (hx.trans hxz) hzy (N := N) hδlim
  have hP := tendsto_bermudanPrice_of_grid_horizons p μ W hW hm hWm (hx.le.trans hxy.le) hT hδ hδlim hNlim
  have hMass := tendsto_gaussianReal_measure_Iic_one ha hδ hδlim
  have hδlim' : Tendsto (fun n ↦ (δ n : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.mpr hδlim
  have hD₀ : Tendsto (fun n ↦ -p.rate * (δ n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδlim'.const_mul (-p.rate)
  have hD : Tendsto (fun n ↦ Real.exp (-p.rate * (δ n : ℝ))) atTop (𝓝 1) := by
    change Tendsto (Real.exp ∘ fun n ↦ -p.rate * (δ n : ℝ)) atTop (𝓝 1)
    rw [← Real.exp_zero]
    exact (Real.continuous_exp.continuousAt.tendsto (x := 0)).comp hD₀
  have hL : Tendsto (fun n ↦ Real.exp (-p.rate * (δ n : ℝ)) *
      (bermudanPrice p (δ n) (N n) y * (gaussianReal 0 (δ n)).real (Iic a))) atTop (𝓝 (V y)) := by
    simpa only [mul_one, one_mul, V, F] using hD.mul (hP.mul hMass)
  have hPay : Tendsto (fun n ↦ bermudanPayoff p (stock n)) atTop (𝓝 (bermudanPayoff p x)) := by
    have h : Continuous (bermudanPayoff p) := by unfold bermudanPayoff; fun_prop
    exact h.continuousAt.tendsto.comp hstock
  filter_upwards [hPay.eventually_lt hL hVy, hB, (tendsto_order.mp hstock).2 z hxz] with n hlt hb hz
  have h := hb.trans (antitone_gaussianStockStep_bermudanPrice p (δ n) (N n) hz.le)
  exact max_eq_right (sub_nonpos.mpr (hlt.le.trans (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _))))

theorem tendsto_bermudanCorrection_div_of_continuation (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W μ)
    (hm : ∀ t, StronglyMeasurable (W t)) (hWm : Measurable W.uncurry)
    {x : ℝ} (hx : 0 < x) {stock : ℕ → ℝ} (hstock : Tendsto stock atTop (𝓝 x))
    {T : ℝ≥0} (hT : 0 < T) {δ : ℕ → ℝ≥0} {N : ℕ → ℕ}
    (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hNlim : Tendsto (fun n ↦ gridDate (δ n) (N n)) atTop (𝓝 T))
    (hcont : bermudanPayoff p x < optimalStoppingPut p μ (Filtration.natural W hm) W x T) :
    Tendsto (fun n ↦ bermudanCorrection p (δ n) (N n) (stock n) / (δ n : ℝ)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_bermudanCorrection_eq_zero_of_continuation p μ W hW hm hWm hx hstock hT hδ hδlim
    hNlim hcont] with n hn
  rw [hn, zero_div]

end AmericanPut.Stochastic
