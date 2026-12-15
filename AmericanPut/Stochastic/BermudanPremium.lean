import AmericanPut.Stochastic.Bermudan

/-! # The exact discrete early-exercise premium -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The increase in the one-step value from permitting immediate exercise. -/
noncomputable def bermudanCorrection (p : Dividends.Parameters) (δ : ℝ≥0) (n : ℕ) (x : ℝ) : ℝ :=
  max (bermudanPayoff p x - Real.exp (-p.rate * (δ : ℝ)) *
    gaussianStockStep p δ (bermudanPrice p δ n) x) 0

theorem bermudanPrice_succ_eq_add_correction (p : Dividends.Parameters) (δ : ℝ≥0)
    (n : ℕ) (x : ℝ) :
    bermudanPrice p δ (n + 1) x = Real.exp (-p.rate * (δ : ℝ)) *
      gaussianStockStep p δ (bermudanPrice p δ n) x + bermudanCorrection p δ n x := by
  rw [bermudanPrice, bermudanCorrection]
  rw [add_max, add_zero, add_comm _ (bermudanPayoff p x - _), sub_add_cancel]

theorem integral_stockTransition (p : Dividends.Parameters) (δ : ℝ≥0) (x : ℝ) :
    Integrable (stockTransition p δ x) (gaussianReal 0 δ) ∧
    (∫ z, stockTransition p δ x z ∂gaussianReal 0 δ) =
      x * Real.exp ((p.rate - p.dividend) * (δ : ℝ)) := by
  have h (z : ℝ) : stockTransition p δ x z =
      (x * Real.exp (Dividends.drift p * (δ : ℝ))) * Real.exp (p.volatility * z) := by
    rw [stockTransition, Real.exp_add, mul_assoc]
  rw [funext h]
  refine ⟨(integrable_exp_mul_gaussianReal (μ := 0) (v := δ) p.volatility).const_mul
    (x * Real.exp (Dividends.drift p * (δ : ℝ))), ?_⟩
  rw [integral_const_mul]
  change (x * Real.exp _) * mgf (fun z : ℝ ↦ z) (gaussianReal 0 δ) p.volatility = _
  simp only [mgf_fun_id_gaussianReal, zero_mul, zero_add, mul_assoc, ← Real.exp_add]
  congr 2
  unfold Dividends.drift Dividends.diffusionTimeScale
  ring

theorem gaussianStockStep_bermudanPrice_integrable (p : Dividends.Parameters)
    (δ : ℝ≥0) (n : ℕ) (x : ℝ) :
    Integrable (fun z ↦ bermudanPrice p δ n (stockTransition p δ x z)) (gaussianReal 0 δ) := by
  have h : Measurable (fun z ↦ bermudanPrice p δ n (stockTransition p δ x z)) := by
    have hB := measurable_bermudanPrice p δ n
    unfold stockTransition
    fun_prop
  refine (integrable_const p.strike).mono' h.aestronglyMeasurable ?_
  exact Eventually.of_forall fun z ↦
    (Real.norm_of_nonneg (bermudanPrice_bounds p δ n (stockTransition p δ x z)).1).trans_le
      (bermudanPrice_bounds p δ n (stockTransition p δ x z)).2

/-- The discrete premium per step is no greater than the loss of interest on the strike.
In particular, division by the step length bounds the discrete source by the exercise rate
at zero stock. -/
theorem bermudanCorrection_bounds (p : Dividends.Parameters) (δ : ℝ≥0) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bermudanCorrection p δ n x ∧ bermudanCorrection p δ n x ≤
      p.strike * p.rate * (δ : ℝ) := by
  let A := gaussianStockStep p δ (bermudanPrice p δ n) x
  let d := Real.exp (-p.rate * (δ : ℝ))
  have hd : d ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.rate_pos.le) δ.2)
  have hlo : 0 ≤ p.strike * (1 - d) := mul_nonneg p.strike_pos.le (sub_nonneg.mpr hd)
  have hsmall : p.strike * (1 - d) ≤ p.strike * p.rate * (δ : ℝ) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ p.strike_pos.le
    have hh := Real.add_one_le_exp (-p.rate * (δ : ℝ))
    change 1 - Real.exp (-p.rate * (δ : ℝ)) ≤ p.rate * (δ : ℝ)
    linarith
  refine ⟨le_max_right _ _, le_trans (max_le ?_ hlo) hsmall⟩
  change bermudanPayoff p x - d * A ≤ p.strike * (1 - d)
  by_cases hxK : x ≤ p.strike
  · obtain ⟨hSi, hS⟩ := integral_stockTransition p δ x
    have hmean : p.strike - x * Real.exp ((p.rate - p.dividend) * (δ : ℝ)) ≤ A := by
      have hint : (∫ z, p.strike - stockTransition p δ x z ∂gaussianReal 0 δ) =
          p.strike - x * Real.exp ((p.rate - p.dividend) * (δ : ℝ)) := by
        rw [integral_sub (integrable_const p.strike) hSi, hS]
        simp
      rw [← hint]
      apply integral_mono ((integrable_const p.strike).sub hSi)
        (gaussianStockStep_bermudanPrice_integrable p δ n x)
      intro z
      have hz : 0 ≤ stockTransition p δ x z := mul_nonneg hx (Real.exp_nonneg _)
      have hh : p.strike - stockTransition p δ x z ≤ bermudanPayoff p (stockTransition p δ x z) := by
        rw [bermudanPayoff, max_eq_left hz]
        exact le_max_left _ _
      exact hh.trans (bermudanPayoff_le_bermudanPrice p δ n _)
    have hstock : d * (x * Real.exp ((p.rate - p.dividend) * (δ : ℝ))) =
        x * Real.exp (-p.dividend * (δ : ℝ)) := by
      unfold d
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    have hdq := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.dividend_nonneg) δ.2)
    have hmax : bermudanPayoff p x = p.strike - x := by
      rw [bermudanPayoff, max_eq_left hx, max_eq_left (sub_nonneg.mpr hxK)]
    have hm := mul_le_mul_of_nonneg_left hmean (show 0 ≤ d from Real.exp_nonneg _)
    rw [mul_sub, hstock] at hm
    have hql : x * Real.exp (-p.dividend * (δ : ℝ)) ≤ x := mul_le_of_le_one_right hx hdq
    have hc : d * p.strike - x ≤ d * A := (sub_le_sub_left hql _).trans hm
    rw [hmax, mul_sub, mul_one, mul_comm p.strike d]
    linarith only [hc]
  · have hmax : bermudanPayoff p x = 0 := by
      rw [bermudanPayoff, max_eq_left hx, max_eq_right (sub_nonpos.mpr (lt_of_not_ge hxK).le)]
    have hA : 0 ≤ A := integral_nonneg fun _ ↦ (bermudanPrice_bounds p δ n _).1
    rw [hmax]
    exact (sub_nonpos.mpr (mul_nonneg (Real.exp_nonneg _) hA)).trans hlo

/-- Exact early-exercise premium identity on the uniform exercise grid. -/
theorem bermudanPrice_eq_european_add_corrections (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ)
    (hm : ∀ t, StronglyMeasurable (W t)) {stock : ℝ} (hs : 0 ≤ stock) (δ : ℝ≥0) (N : ℕ) :
    bermudanPrice p δ N stock =
      (∫ ω, discountedPutPayoff p W stock (fun _ ↦ gridDate δ N) ω ∂μ) +
      ∑ n ∈ Finset.range N, ∫ ω, Real.exp (-p.rate * (gridDate δ n : ℝ)) *
        bermudanCorrection p δ (N - (n + 1)) (stockProcess p W stock (gridDate δ n) ω) ∂μ := by
  let F := Filtration.natural W hm
  let D (n : ℕ) := Real.exp (-p.rate * (gridDate δ n : ℝ))
  let S (n : ℕ) := stockProcess p W stock (gridDate δ n)
  let Y (n : ℕ) (ω : Ω) := D n * bermudanPrice p δ (N - n) (S n ω)
  let C (n : ℕ) (ω : Ω) := D n * bermudanCorrection p δ (N - (n + 1)) (S n ω)
  let Z (n : ℕ) := ∫ ω, Y n ω ∂μ
  have hS (n : ℕ) : Measurable (S n) := by
    have hh := (hm (gridDate δ n)).measurable
    unfold S stockProcess
    fun_prop
  have hd (n : ℕ) : D n ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.rate_pos.le) (gridDate δ n).2)
  have hY (n : ℕ) : Integrable (Y n) μ := by
    have hy : Measurable (Y n) :=
      measurable_const.mul ((measurable_bermudanPrice p δ _).comp (hS n))
    refine (integrable_const p.strike).mono' hy.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    obtain ⟨h₀, h₁⟩ := bermudanPrice_bounds p δ (N - n) (S n ω)
    change ‖D n * bermudanPrice p δ (N - n) (S n ω)‖ ≤ p.strike
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) h₀)]
    exact (mul_le_mul_of_nonneg_left h₁ (Real.exp_nonneg _)).trans
      (mul_le_of_le_one_left p.strike_pos.le (hd n))
  have hC (n : ℕ) : Integrable (C n) μ := by
    have hc : Measurable (C n) := by
      have hp : Measurable (bermudanPayoff p) := by unfold bermudanPayoff; fun_prop
      have hg := measurable_gaussianStockStep p δ (measurable_bermudanPrice p δ (N - (n + 1)))
      unfold C bermudanCorrection
      fun_prop
    have hK : 0 ≤ p.strike * p.rate * (δ : ℝ) :=
      mul_nonneg (mul_nonneg p.strike_pos.le p.rate_pos.le) δ.2
    refine (integrable_const (p.strike * p.rate * (δ : ℝ))).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    obtain ⟨h₀, h₁⟩ := bermudanCorrection_bounds p δ (N - (n + 1))
      (show 0 ≤ S n ω from mul_nonneg hs (Real.exp_nonneg _))
    change ‖D n * bermudanCorrection p δ (N - (n + 1)) (S n ω)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) h₀)]
    exact (mul_le_mul_of_nonneg_left h₁ (Real.exp_nonneg _)).trans (mul_le_of_le_one_left hK (hd n))
  have hrec (n : ℕ) (hn : n < N) : Z n - Z (n + 1) = ∫ ω, C n ω ∂μ := by
    let g := bermudanPrice p δ (N - (n + 1))
    have hg : Measurable g := measurable_bermudanPrice p δ _
    have hgb (x : ℝ) : ‖g x‖ ≤ p.strike :=
      (Real.norm_of_nonneg (bermudanPrice_bounds p δ _ x).1).trans_le (bermudanPrice_bounds p δ _ x).2
    have hclock : gridDate δ (n + 1) = gridDate δ n + δ := by simp [gridDate, add_mul]
    have hdiff : gridDate δ (n + 1) - gridDate δ n = δ := by rw [hclock, add_tsub_cancel_left]
    have hmarkov := condExp_stockProcess_natural p hW hm (gridDate_mono δ (Nat.le_succ n)) stock hg hgb
    rw [hdiff] at hmarkov
    have ha : μ[Y (n + 1) | F (gridDate δ n)] =ᵐ[μ]
        (fun ω ↦ D (n + 1) * gaussianStockStep p δ g (S n ω)) := by
      change μ[D (n + 1) • (fun ω ↦ g (S (n + 1) ω)) | F (gridDate δ n)] =ᵐ[μ] _
      refine (condExp_smul (D (n + 1)) _ _).trans ?_
      filter_upwards [hmarkov] with ω hω
      exact congrArg (D (n + 1) * ·) hω
    have hD : D (n + 1) = D n * Real.exp (-p.rate * (δ : ℝ)) := by
      unfold D
      rw [hclock, NNReal.coe_add, mul_add, Real.exp_add]
    have hrem : N - n = (N - (n + 1)) + 1 := by omega
    have hEq : Y n =ᵐ[μ] (fun ω ↦ (μ[Y (n + 1) | F (gridDate δ n)]) ω + C n ω) := by
      filter_upwards [ha] with ω hω
      change D n * bermudanPrice p δ (N - n) (S n ω) = _
      rw [hω, hD, mul_assoc, hrem, bermudanPrice_succ_eq_add_correction, mul_add]
    have hInt := integral_congr_ae hEq
    rw [integral_add integrable_condExp (hC n), integral_condExp (F.le _)] at hInt
    change Z n = Z (n + 1) + _ at hInt
    linarith
  have h₀ : Z 0 = bermudanPrice p δ N stock := by
    change (∫ ω, Y 0 ω ∂μ) = _
    calc
      _ = ∫ _ : Ω, bermudanPrice p δ N stock ∂μ := by
        apply integral_congr_ae
        filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
        simp [Y, D, S, gridDate, stockProcess, hω]
      _ = _ := by simp
  have hN : Z N = ∫ ω, discountedPutPayoff p W stock (fun _ ↦ gridDate δ N) ω ∂μ := by
    apply integral_congr_ae
    filter_upwards with ω
    have hS₀ : 0 ≤ S N ω := mul_nonneg hs (Real.exp_nonneg _)
    change D N * bermudanPrice p δ (N - N) (S N ω) = D N * max (p.strike - S N ω) 0
    simp [Nat.sub_self, bermudanPrice, bermudanPayoff, max_eq_left hS₀]
  have hsum : (∑ n ∈ Finset.range N, (Z n - Z (n + 1))) = Z 0 - Z N :=
    Finset.sum_range_sub' Z N
  have heq : (∑ n ∈ Finset.range N, ∫ ω, C n ω ∂μ) = Z 0 - Z N := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun n hn ↦ (hrec n (Finset.mem_range.mp hn)).symm
  change bermudanPrice p δ N stock = _ + ∑ n ∈ Finset.range N, ∫ ω, C n ω ∂μ
  rw [heq, h₀, hN]
  ring

end AmericanPut.Stochastic
