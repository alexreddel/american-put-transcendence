import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.HittingTime

/-! # Finite-horizon Snell verification by first contact -/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℕ ‹MeasurableSpace Ω›}

private theorem integrable_gridStoppedValue {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, Integrable (Y n) μ) {τ : Ω → ℕ}
    (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℕ))) {N : ℕ} (ht : ∀ ω, τ ω ≤ N) :
    Integrable (fun ω ↦ Y (τ ω) ω) μ := by
  have heq (ω : Ω) : stoppedValue Y (fun x ↦ (τ x : WithTop ℕ)) ω = Y (τ ω) ω := by
    change Y (τ ω : WithTop ℕ).untopA ω = _
    exact congrArg (Y · ω) (WithTop.untopA_eq_untop WithTop.coe_ne_top)
  simpa only [funext heq] using integrable_stoppedValue ℕ hτ hY
    (fun ω ↦ WithTop.coe_le_coe.mpr (ht ω))

private theorem integral_gridStoppedValue_sub {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, Integrable (Y n) μ) {τ : Ω → ℕ}
    (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℕ))) {N : ℕ} (ht : ∀ ω, τ ω ≤ N) :
    (∫ ω, Y (τ ω) ω ∂μ) - (∫ ω, Y 0 ω ∂μ) =
      ∑ n ∈ Finset.range (N + 1), ∫ ω in {ω | n < τ ω},
        (μ[Y (n + 1) | F n]) ω - Y n ω ∂μ := by
  have ha (n : ℕ) : MeasurableSet[F n] {ω | n < τ ω} := by
    convert (hτ n).compl using 1
    ext ω
    change n < τ ω ↔ ¬ (τ ω : WithTop ℕ) ≤ (n : WithTop ℕ)
    exact not_le.symm.trans (not_congr WithTop.coe_le_coe.symm)
  have hdiff := stoppedValue_sub_eq_sum' (u := Y) (τ := fun _ ↦ (0 : WithTop ℕ))
    (π := fun ω ↦ (τ ω : WithTop ℕ)) (fun ω ↦ WithTop.coe_le_coe.mpr (Nat.zero_le (τ ω)))
    (fun ω ↦ WithTop.coe_le_coe.mpr (ht ω))
  have heq (ω : Ω) : stoppedValue Y (fun x ↦ (τ x : WithTop ℕ)) ω = Y (τ ω) ω := by
    change Y (τ ω : WithTop ℕ).untopA ω = _
    exact congrArg (Y · ω) (WithTop.untopA_eq_untop WithTop.coe_ne_top)
  have hdiff' : (fun ω ↦ Y (τ ω) ω - Y 0 ω) =
      fun ω ↦ (∑ n ∈ Finset.range (N + 1), indicator {ω | n < τ ω} (Y (n + 1) - Y n)) ω := by
    have hzero : stoppedValue Y (fun _ ↦ (0 : WithTop ℕ)) = Y 0 := by
      change stoppedValue Y (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) = _
      exact stoppedValue_const Y 0
    rw [funext heq, hzero] at hdiff
    have hset (n : ℕ) : {ω | (0 : WithTop ℕ) ≤ (n : WithTop ℕ) ∧
        (n : WithTop ℕ) < (τ ω : WithTop ℕ)} = {ω | n < τ ω} := by
      ext ω
      change ((0 : WithTop ℕ) ≤ (n : WithTop ℕ) ∧ (n : WithTop ℕ) < (τ ω : WithTop ℕ)) ↔
        n < τ ω
      exact ⟨fun h ↦ WithTop.coe_lt_coe.mp h.2, fun h ↦
        ⟨WithTop.coe_le_coe.mpr (Nat.zero_le n), WithTop.coe_lt_coe.mpr h⟩⟩
    funext ω
    simpa only [Pi.sub_apply, hset] using congrFun hdiff ω
  rw [← integral_sub (integrable_gridStoppedValue hY hτ ht) (hY 0), hdiff']
  simp only [Finset.sum_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    change (∫ ω, indicator {ω | n < τ ω} (Y (n + 1) - Y n) ω ∂μ) = _
    rw [integral_indicator (F.le n _ (ha n))]
    change (∫ ω in {ω | n < τ ω}, Y (n + 1) ω - Y n ω ∂μ) = _
    rw [integral_sub (hY (n + 1)).integrableOn (hY n).integrableOn,
      integral_sub integrable_condExp.integrableOn (hY n).integrableOn,
      setIntegral_condExp (F.le n) (hY (n + 1)) (ha n)]
  · intro n _
    exact ((hY (n + 1)).sub (hY n)).indicator (F.le n _ (ha n))

/-- A Snell recursion verified until a finite horizon attains the maximum expected payoff over
all grid stopping times. A first-contact rule is optimal. -/
theorem finiteSnell_isGreatest {H Y : ℕ → Ω → ℝ} {N : ℕ}
    (hH : StronglyAdapted F H) (hYadapt : StronglyAdapted F Y)
    (hHi : ∀ n, Integrable (H n) μ) (hYi : ∀ n, Integrable (Y n) μ)
    (hdom : ∀ n ω, H n ω ≤ Y n ω) (hT : Y N = H N)
    (hnext : ∀ n < N, Y n =ᵐ[μ] (fun ω ↦ max (H n ω) ((μ[Y (n + 1) | F n]) ω))) :
    IsGreatest {v | ∃ τ : Ω → ℕ, IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℕ)) ∧
      (∀ ω, τ ω ≤ N) ∧ v = ∫ ω, H (τ ω) ω ∂μ} (∫ ω, Y 0 ω ∂μ) := by
  classical
  have hstopDiff {τ : Ω → ℕ} (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℕ)))
      (ht : ∀ ω, τ ω ≤ N) :
      (∫ ω, Y (τ ω) ω ∂μ) ≤ ∫ ω, Y 0 ω ∂μ := by
    refine sub_nonpos.mp ?_
    rw [integral_gridStoppedValue_sub hYi hτ ht]
    refine Finset.sum_nonpos fun n hn ↦ ?_
    by_cases hnN : n < N
    · apply setIntegral_nonpos_of_ae
      filter_upwards [hnext n hnN] with ω hω
      exact sub_nonpos.mpr ((le_max_right _ _).trans_eq hω.symm)
    · have hempty : {ω | n < τ ω} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (ht ω).trans (not_lt.mp hnN)
      simp [hempty]
  let U (n : ℕ) (ω : Ω) := Y n ω - H n ω
  let τ (ω : Ω) := hittingBtwn U (Iic 0) 0 N ω
  have hUa : Adapted F U := (hYadapt.sub hH).adapted
  have hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℕ)) :=
    hUa.isStoppingTime_hittingBtwn measurableSet_Iic
  have ht : ∀ ω, τ ω ≤ N := hittingBtwn_le
  have hhit (ω : Ω) : Y (τ ω) ω = H (τ ω) ω := by
    have hmem : U (τ ω) ω ∈ Iic (0 : ℝ) := hittingBtwn_mem_set (u := U)
      ⟨N, ⟨Nat.zero_le N, le_rfl⟩, by simp [U, hT]⟩
    exact le_antisymm (sub_nonpos.mp hmem) (hdom _ _)
  have hopt : (∫ ω, Y (τ ω) ω ∂μ) = ∫ ω, Y 0 ω ∂μ := by
    apply sub_eq_zero.mp
    rw [integral_gridStoppedValue_sub hYi hτ ht]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    by_cases hnN : n < N
    · apply setIntegral_eq_zero_of_ae_eq_zero
      filter_upwards [hnext n hnN] with ω hnω hω
      have hnonmem : U n ω ∉ Iic (0 : ℝ) := notMem_of_lt_hittingBtwn hω (Nat.zero_le n)
      have hstrict : H n ω < Y n ω := sub_pos.mp (not_le.mp hnonmem)
      exact sub_eq_zero.mpr (eq_of_le_of_not_lt ((le_max_right _ _).trans_eq hnω.symm)
        fun hh ↦ (max_lt hstrict hh).ne hnω.symm)
    · have hempty : {ω | n < τ ω} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (ht ω).trans (not_lt.mp hnN)
      simp [hempty]
  refine ⟨⟨τ, hτ, ht, hopt.symm.trans (integral_congr_ae (Eventually.of_forall hhit))⟩, ?_⟩
  rintro v ⟨σ, hσ, hσN, rfl⟩
  exact (integral_mono (integrable_gridStoppedValue hHi hσ hσN)
    (integrable_gridStoppedValue hYi hσ hσN) (fun ω ↦ hdom _ _)).trans (hstopDiff hσ hσN)

end AmericanPut.Stochastic
