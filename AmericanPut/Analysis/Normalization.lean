import AmericanPut.Boundary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Normalization for the heat and Laplace equations

The time scale, parameter, and log boundary are those of Section 3.
The transformed integral identity is a separate analytic obligation.
-/

namespace AmericanPut

noncomputable def timeScale (p : Parameters) : ℝ :=
  (p.volatility ^ 2 + 2 * p.rate) ^ 2 / (8 * p.volatility ^ 2)

noncomputable def rho (p : Parameters) : ℝ :=
  (p.volatility ^ 2 - 2 * p.rate) / (p.volatility ^ 2 + 2 * p.rate)

noncomputable def mu (p : Parameters) : ℝ :=
  Real.log (2 / (1 - rho p)) / (1 + rho p)

noncomputable def logBoundary (p : Parameters) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  -Real.log (b (t / timeScale p) / p.strike) / (1 + rho p)

noncomputable def boundaryGap (p : Parameters) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  mu p - logBoundary p b t

noncomputable def rescaledGap (p : Parameters) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp t * boundaryGap p b t

theorem timeScale_pos (p : Parameters) : 0 < timeScale p := by
  unfold timeScale
  have := p.rate_pos
  have := p.volatility_pos
  positivity

theorem rho_mem_Ioo (p : Parameters) : rho p ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hr := p.rate_pos
  have hs : 0 < p.volatility ^ 2 := pow_pos p.volatility_pos _
  have hd : 0 < p.volatility ^ 2 + 2 * p.rate := by positivity
  refine ⟨(lt_div_iff₀ hd).2 ?_, (div_lt_iff₀ hd).2 ?_⟩ <;> linarith

theorem one_add_rho_pos (p : Parameters) : 0 < 1 + rho p := by
  have := (rho_mem_Ioo p).1
  linarith

theorem one_sub_rho_pos (p : Parameters) : 0 < 1 - rho p :=
  sub_pos.mpr (rho_mem_Ioo p).2

theorem perpetualBoundary_eq_rho (p : Parameters) :
    perpetualBoundary p = p.strike * ((1 - rho p) / 2) := by
  have hd : 0 < p.volatility ^ 2 + 2 * p.rate := by
    have := p.rate_pos
    positivity
  unfold perpetualBoundary rho
  field_simp
  ring

theorem exp_log_scale (p : Parameters) :
    Real.exp (-(1 + rho p) * mu p) = (1 - rho p) / 2 := by
  have h₂ : 0 < 2 / (1 - rho p) := div_pos (by norm_num) (one_sub_rho_pos p)
  have he : -(1 + rho p) * mu p = -Real.log (2 / (1 - rho p)) := by
    unfold mu
    field_simp [(one_add_rho_pos p).ne']
  rw [he, Real.exp_neg, Real.exp_log h₂, inv_div]

theorem mu_pos (p : Parameters) : 0 < mu p := by
  have hden : 0 < 1 - rho p := one_sub_rho_pos p
  have h : 1 < 2 / (1 - rho p) := (lt_div_iff₀ hden).2
    (by linarith [(rho_mem_Ioo p).1])
  exact div_pos (Real.log_pos h) (one_add_rho_pos p)

theorem perpetualBoundary_pos (p : Parameters) : 0 < perpetualBoundary p := by
  rw [perpetualBoundary_eq_rho]
  exact mul_pos p.strike_pos (div_pos (one_sub_rho_pos p) (by norm_num))

theorem perpetualBoundary_le_boundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 ≤ t) :
    perpetualBoundary p ≤ b t := by
  apply le_of_tendsto hb.perpetual
  filter_upwards [Filter.eventually_ge_atTop t] with s hs
  exact hb.antitone ht (ht.trans hs) hs

theorem boundary_pos_of_nonneg {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 ≤ t) :
    0 < b t := (perpetualBoundary_pos p).trans_le (perpetualBoundary_le_boundary hb ht)

theorem boundary_le_strike_of_nonneg {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 ≤ t) :
    b t ≤ p.strike := by
  have hzero : (0 : ℝ) ∈ Set.Ici 0 := Set.self_mem_Ici
  simpa only [hb.expiry] using hb.antitone hzero ht ht

/-- The gap stays between zero and its expiry value in rescaled time. -/
theorem boundaryGap_mem_Icc {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 ≤ t) :
    boundaryGap p b t ∈ Set.Icc 0 (mu p) := by
  have hτ : 0 ≤ t / timeScale p := div_nonneg ht (timeScale_pos p).le
  have hratio : 0 < b (t / timeScale p) / p.strike :=
    div_pos (boundary_pos_of_nonneg hb hτ) p.strike_pos
  have hlogUpper : Real.log (b (t / timeScale p) / p.strike) ≤ 0 :=
    Real.log_nonpos hratio.le
      ((div_le_one p.strike_pos).2 (boundary_le_strike_of_nonneg hb hτ))
  have hratioLower : Real.exp (-(1 + rho p) * mu p) ≤ b (t / timeScale p) / p.strike := by
    rw [exp_log_scale]
    have h := div_le_div_of_nonneg_right (perpetualBoundary_le_boundary hb hτ) p.strike_pos.le
    rw [perpetualBoundary_eq_rho, mul_comm p.strike, mul_div_cancel_right₀ _ p.strike_pos.ne'] at h
    exact h
  have hlogLower : -(1 + rho p) * mu p ≤ Real.log (b (t / timeScale p) / p.strike) := by
    rw [← Real.log_exp (-(1 + rho p) * mu p)]
    exact Real.log_le_log (Real.exp_pos _) hratioLower
  unfold boundaryGap logBoundary
  rw [neg_div, sub_neg_eq_add]
  refine ⟨?_, add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hlogUpper (one_add_rho_pos p).le)⟩
  have hl : -mu p ≤ Real.log (b (t / timeScale p) / p.strike) / (1 + rho p) := by
    apply (le_div_iff₀ (one_add_rho_pos p)).2
    linear_combination hlogLower
  linarith

theorem boundaryGap_zero {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b) :
    boundaryGap p b 0 = mu p := by
  simp [boundaryGap, logBoundary, hb.expiry, p.strike_pos.ne']

theorem continuousOn_boundaryGap {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : ContinuousOn (boundaryGap p b) (Set.Ici 0) := by
  have hScale : Continuous (fun t : ℝ ↦ t / timeScale p) := continuous_id.div_const _
  have hs : Set.MapsTo (fun t : ℝ ↦ t / timeScale p) (Set.Ici 0) (Set.Ici 0) :=
    fun _ ht ↦ div_nonneg ht (timeScale_pos p).le
  have hRatio : ContinuousOn (fun t ↦ b (t / timeScale p) / p.strike) (Set.Ici 0) :=
    (hb.continuous.comp hScale.continuousOn hs).div_const _
  have hLog : ContinuousOn (fun t ↦ Real.log (b (t / timeScale p) / p.strike)) (Set.Ici 0) :=
    hRatio.log (fun t ht ↦
      (div_pos (boundary_pos_of_nonneg hb (hs ht)) p.strike_pos).ne')
  exact continuousOn_const.sub (hLog.neg.div_const _)

theorem antitoneOn_boundaryGap {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : AntitoneOn (boundaryGap p b) (Set.Ici 0) := by
  intro s hs t ht hst
  have hScale (x : ℝ) (hx : 0 ≤ x) : x / timeScale p ∈ Set.Ici 0 :=
    div_nonneg hx (timeScale_pos p).le
  have hScaleLe : s / timeScale p ≤ t / timeScale p :=
    div_le_div_of_nonneg_right hst (timeScale_pos p).le
  have hRatio := div_le_div_of_nonneg_right (hb.antitone (hScale s hs) (hScale t ht) hScaleLe)
    p.strike_pos.le
  have hLog := Real.log_le_log
    (div_pos (boundary_pos_of_nonneg hb (hScale t ht)) p.strike_pos) hRatio
  simp only [boundaryGap, logBoundary, neg_div, sub_neg_eq_add]
  exact add_le_add_right (div_le_div_of_nonneg_right hLog (one_add_rho_pos p).le) _

open MeasureTheory Set in
/-- Finite exponential mass of the gap gives the pointwise bound used in the slit continuation. -/
theorem exists_exponential_bound_of_integrable_rescaledGap {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hi : IntegrableOn (rescaledGap p b) (Ioi 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t > 0, |boundaryGap p b t| ≤ M * Real.exp (-t) := by
  let total := ∫ s in Ioi (0 : ℝ), rescaledGap p b s
  let M := Real.exp 1 * max (mu p) total
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le
    ((mu_pos p).le.trans (le_max_left _ _))
  refine ⟨M, hM, fun t ht ↦ ?_⟩
  have htgap := boundaryGap_mem_Icc hb ht.le
  rw [abs_of_nonneg htgap.1]
  have hmul : Real.exp t * boundaryGap p b t ≤ M := by
    by_cases ht1 : t ≤ 1
    · exact mul_le_mul (Real.exp_le_exp.mpr ht1) (htgap.2.trans (le_max_left _ _))
        htgap.1 (Real.exp_pos _).le
    · have hsub : Ioc (t - 1) t ⊆ Ioi (0 : ℝ) :=
        fun _ hs ↦ (sub_nonneg.mpr (le_of_lt (lt_of_not_ge ht1))).trans_lt hs.1
      have hpoint (s : ℝ) (hs : s ∈ Ioc (t - 1) t) :
          Real.exp (t - 1) * boundaryGap p b t ≤ rescaledGap p b s := by
        have hs0 : s ∈ Ici 0 := (show 0 < s from hsub hs).le
        have ht0 : t ∈ Ici 0 := ht.le
        exact mul_le_mul (Real.exp_le_exp.mpr hs.1.le)
          (antitoneOn_boundaryGap hb hs0 ht0 hs.2) htgap.1 (Real.exp_pos _).le
      have hfirst := setIntegral_ge_of_const_le_real measurableSet_Ioc
        (ne_of_lt (measure_Ioc_lt_top : volume (Ioc (t - 1) t) < ⊤)) hpoint (hi.mono_set hsub)
      rw [Real.volume_real_Ioc_of_le (by linarith : t - 1 ≤ t), sub_sub_cancel, mul_one] at hfirst
      have hmass : (∫ s in Ioc (t - 1) t, rescaledGap p b s) ≤ total := by
        apply setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall hsub)
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
        exact mul_nonneg (Real.exp_pos _).le (boundaryGap_mem_Icc hb hs.le).1
      calc
        Real.exp t * boundaryGap p b t =
            Real.exp 1 * (Real.exp (t - 1) * boundaryGap p b t) := by
              rw [← mul_assoc, ← Real.exp_add]
              congr 2
              ring
        _ ≤ M := mul_le_mul_of_nonneg_left
          (hfirst.trans (hmass.trans (le_max_right _ _))) (Real.exp_pos _).le
  calc
    boundaryGap p b t = Real.exp (-t) * (Real.exp t * boundaryGap p b t) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ M * Real.exp (-t) := by
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le

/-- The constant extension to negative times provides an everywhere continuous representative. -/
noncomputable def extendedBoundaryGap (p : Parameters) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  boundaryGap p b (max t 0)

theorem extendedBoundaryGap_eq {p : Parameters} {b : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    extendedBoundaryGap p b t = boundaryGap p b t := by
  rw [extendedBoundaryGap, max_eq_left ht]

theorem extendedBoundaryGap_mem_Icc {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (t : ℝ) : extendedBoundaryGap p b t ∈ Set.Icc 0 (mu p) :=
  boundaryGap_mem_Icc hb (le_max_right t 0)

theorem continuous_extendedBoundaryGap {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) : Continuous (extendedBoundaryGap p b) := by
  rw [← continuousOn_univ]
  exact (continuousOn_boundaryGap hb).comp (continuous_id.max continuous_const).continuousOn
    (fun t _ ↦ le_max_right t 0)

theorem boundary_eq_exp_gap (p : Parameters) (b : ℝ → ℝ) {τ : ℝ}
    (hb : 0 < b τ) :
    b τ = perpetualBoundary p * Real.exp ((1 + rho p) * boundaryGap p b (timeScale p * τ)) := by
  have ht := (timeScale_pos p).ne'
  have hρ := (one_add_rho_pos p).ne'
  have hK := p.strike_pos
  have htime : timeScale p * τ / timeScale p = τ := by field_simp
  have he : (1 + rho p) * boundaryGap p b (timeScale p * τ) =
      (1 + rho p) * mu p + Real.log (b τ / p.strike) := by
    unfold boundaryGap logBoundary
    rw [htime]
    field_simp
    ring
  rw [perpetualBoundary_eq_rho, ← exp_log_scale, he, Real.exp_add, ← mul_assoc,
    mul_assoc p.strike, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one,
    Real.exp_log (div_pos hb hK), mul_comm, div_mul_cancel₀ _ hK.ne']

end AmericanPut
