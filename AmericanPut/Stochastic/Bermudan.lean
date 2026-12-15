import AmericanPut.Stochastic.BrownianMarkov
import AmericanPut.Stochastic.FiniteSnell
import AmericanPut.Stochastic.StoppingSampling

/-! # The Gaussian backward recursion on a finite exercise grid -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The put payoff, extended as a bounded function to all real spots. -/
noncomputable def bermudanPayoff (p : Dividends.Parameters) (x : ℝ) : ℝ :=
  max (p.strike - max x 0) 0

/-- Backward Gaussian recursion when exercise is permitted at integer multiples
of the length of one time step. -/
noncomputable def bermudanPrice (p : Dividends.Parameters) (δ : ℝ≥0) : ℕ → ℝ → ℝ
  | 0 => bermudanPayoff p
  | n + 1 => fun x ↦ max (bermudanPayoff p x)
      (Real.exp (-p.rate * (δ : ℝ)) * gaussianStockStep p δ (bermudanPrice p δ n) x)

theorem measurable_bermudanPrice (p : Dividends.Parameters) (δ : ℝ≥0) (n : ℕ) :
    Measurable (bermudanPrice p δ n) := by
  have hp : Measurable (bermudanPayoff p) := by unfold bermudanPayoff; fun_prop
  induction n with
  | zero => exact hp
  | succ n hn =>
    exact hp.max (measurable_const.mul (measurable_gaussianStockStep p δ hn))

theorem bermudanPayoff_le_bermudanPrice (p : Dividends.Parameters) (δ : ℝ≥0) (n : ℕ) (x : ℝ) :
    bermudanPayoff p x ≤ bermudanPrice p δ n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

theorem bermudanPrice_bounds (p : Dividends.Parameters) (δ : ℝ≥0) (n : ℕ) (x : ℝ) :
    0 ≤ bermudanPrice p δ n x ∧ bermudanPrice p δ n x ≤ p.strike := by
  have hp (x : ℝ) : 0 ≤ bermudanPayoff p x ∧ bermudanPayoff p x ≤ p.strike :=
    ⟨le_max_right _ _, max_le (sub_le_self _ (le_max_right _ _)) p.strike_pos.le⟩
  refine ⟨(hp x).1.trans (bermudanPayoff_le_bermudanPrice p δ n x), ?_⟩
  induction n generalizing x with
  | zero => exact (hp x).2
  | succ n hn =>
    refine max_le (hp x).2 ((mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)).trans
      (mul_le_of_le_one_left p.strike_pos.le (Real.exp_le_one_iff.mpr ?_)))
    · rw [gaussianStockStep, ← show (∫ _ : ℝ, p.strike ∂gaussianReal 0 δ) = p.strike by simp]
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun z ↦ (hp _).1.trans
          (bermudanPayoff_le_bermudanPrice p δ n (stockTransition p δ x z))
      · exact integrable_const _
      · exact Eventually.of_forall fun z ↦ hn (stockTransition p δ x z)
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.rate_pos.le) δ.2

noncomputable def gridDate (δ : ℝ≥0) (n : ℕ) : ℝ≥0 := (n : ℝ≥0) * δ

theorem gridDate_mono (δ : ℝ≥0) : Monotone (gridDate δ) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le

private theorem gridDate_succ (δ : ℝ≥0) (n : ℕ) : gridDate δ (n + 1) = gridDate δ n + δ := by
  simp [gridDate, add_mul]

/-- Restrict a time filtration to the equally spaced grid. -/
noncomputable def gridFiltration (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (δ : ℝ≥0) :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq n := F (gridDate δ n)
  mono' _ _ h := F.mono (gridDate_mono δ h)
  le' n := F.le (gridDate δ n)

/-- Stopped payoff values on the discrete exercise grid. -/
def gridStoppingValues (p : Dividends.Parameters) (μ : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ)
    (stock : ℝ) (δ : ℝ≥0) (N : ℕ) : Set ℝ :=
  {v | ∃ τ : Ω → ℕ, IsStoppingTime (gridFiltration F δ) (fun ω ↦ (τ ω : WithTop ℕ)) ∧
    (∀ ω, τ ω ≤ N) ∧ v = ∫ ω, discountedPutPayoff p W stock (fun x ↦ gridDate δ (τ x)) ω ∂μ}

/-- Gaussian backward induction gives exactly the maximum expected payoff on a finite grid
in the natural Brownian filtration. -/
theorem bermudanPrice_isGreatest_gridStoppingValues (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ)
    (hm : ∀ t, StronglyMeasurable (W t)) {stock : ℝ} (hs : 0 ≤ stock) (δ : ℝ≥0) (N : ℕ) :
    IsGreatest (gridStoppingValues p μ (Filtration.natural W hm) W stock δ N)
      (bermudanPrice p δ N stock) := by
  let F := Filtration.natural W hm
  let S (n : ℕ) := stockProcess p W stock (gridDate δ n)
  let D (n : ℕ) := Real.exp (-p.rate * (gridDate δ n : ℝ))
  let H (n : ℕ) (ω : Ω) := D n * bermudanPayoff p (S n ω)
  let Y (n : ℕ) (ω : Ω) := D n * bermudanPrice p δ (N - n) (S n ω)
  have ha : StronglyAdapted F W := Filtration.stronglyAdapted_natural hm
  have hS (n : ℕ) : Measurable[gridFiltration F δ n] (S n) := by
    have hh := (ha (gridDate δ n)).measurable
    unfold S stockProcess
    exact measurable_const.mul
      (Real.measurable_exp.comp (measurable_const.add (measurable_const.mul hh)))
  have hYa : StronglyAdapted (gridFiltration F δ) Y := fun n ↦
    (measurable_const.mul ((measurable_bermudanPrice p δ (N - n)).comp (hS n))).stronglyMeasurable
  have hHa : StronglyAdapted (gridFiltration F δ) H := fun n ↦
    (measurable_const.mul ((measurable_bermudanPrice p δ 0).comp (hS n))).stronglyMeasurable
  have hB (n : ℕ) (ω : Ω) : ‖Y n ω‖ ≤ p.strike := by
    obtain ⟨hy₀, hy₁⟩ := bermudanPrice_bounds p δ (N - n) (S n ω)
    have hd : D n ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.rate_pos.le) (gridDate δ n).2)
    change ‖D n * bermudanPrice p δ (N - n) (S n ω)‖ ≤ p.strike
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hy₀)]
    exact (mul_le_mul_of_nonneg_left hy₁ (Real.exp_nonneg _)).trans
      (mul_le_of_le_one_left p.strike_pos.le hd)
  have hdom (n : ℕ) (ω : Ω) : H n ω ≤ Y n ω :=
    mul_le_mul_of_nonneg_left (bermudanPayoff_le_bermudanPrice p δ (N - n) (S n ω)) (Real.exp_nonneg _)
  have hYi (n : ℕ) : Integrable (Y n) μ := (integrable_const p.strike).mono'
    (((hYa n).mono ((gridFiltration F δ).le n)).aestronglyMeasurable) (Eventually.of_forall (hB n))
  have hHi (n : ℕ) : Integrable (H n) μ := (hYi n).mono'
    (((hHa n).mono ((gridFiltration F δ).le n)).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by
      have hH₀ : 0 ≤ H n ω := mul_nonneg (Real.exp_nonneg _) (le_max_right _ _)
      exact (Real.norm_of_nonneg hH₀).trans_le (hdom n ω))
  have hT : Y N = H N := by simp [Y, H, bermudanPrice]
  have hnext (n : ℕ) (hn : n < N) :
      Y n =ᵐ[μ] (fun ω ↦ max (H n ω) ((μ[Y (n + 1) | gridFiltration F δ n]) ω)) := by
    let g := bermudanPrice p δ (N - (n + 1))
    have hg : Measurable g := measurable_bermudanPrice p δ _
    have hgb (x : ℝ) : ‖g x‖ ≤ p.strike :=
      (Real.norm_of_nonneg (bermudanPrice_bounds p δ _ x).1).trans_le
        (bermudanPrice_bounds p δ _ x).2
    have hk := condExp_stockProcess_natural p hW hm (gridDate_mono δ (Nat.le_succ n)) stock hg hgb
    have hdiff : gridDate δ (n + 1) - gridDate δ n = δ := by
      rw [gridDate_succ, add_tsub_cancel_left]
    rw [hdiff] at hk
    have hclock : D (n + 1) = D n * Real.exp (-p.rate * (δ : ℝ)) := by
      unfold D
      rw [gridDate_succ, NNReal.coe_add, mul_add, Real.exp_add]
    have hCE : μ[Y (n + 1) | gridFiltration F δ n] =ᵐ[μ]
        (fun ω ↦ D (n + 1) * gaussianStockStep p δ g (S n ω)) := by
      change μ[D (n + 1) • (fun ω ↦ g (S (n + 1) ω)) | F (gridDate δ n)] =ᵐ[μ] _
      refine (condExp_smul (D (n + 1)) _ _).trans ?_
      filter_upwards [hk] with ω hω
      change D (n + 1) * _ = _
      exact congrArg (D (n + 1) * ·) hω
    have hrem : N - n = (N - (n + 1)) + 1 := by omega
    filter_upwards [hCE] with ω hω
    change D n * bermudanPrice p δ (N - n) (S n ω) = max (H n ω) _
    rw [hrem, bermudanPrice, mul_max_of_nonneg _ _ (Real.exp_nonneg _), hω, hclock, mul_assoc]
  have hvalue := finiteSnell_isGreatest hHa hYa hHi hYi hdom hT hnext
  have hY₀ : ∫ ω, Y 0 ω ∂μ = bermudanPrice p δ N stock := by
    calc
      _ = ∫ _ : Ω, bermudanPrice p δ N stock ∂μ := by
        apply integral_congr_ae
        filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
        simp [Y, D, S, gridDate, stockProcess, hω]
      _ = _ := by simp
  have hHpay (n : ℕ) (ω : Ω) : H n ω =
      discountedPutPayoff p W stock (fun _ ↦ gridDate δ n) ω := by
    have hSn : 0 ≤ S n ω := mul_nonneg hs (Real.exp_nonneg _)
    simp [H, D, S, bermudanPayoff, discountedPutPayoff, max_eq_left (show
      0 ≤ stockProcess p W stock (gridDate δ n) ω from hSn)]
  simp_rw [hHpay] at hvalue
  simpa only [hY₀, gridStoppingValues, discountedPutPayoff] using hvalue

end AmericanPut.Stochastic
