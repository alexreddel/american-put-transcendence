import AmericanPut.Analysis.BoundaryCutTransfer
import AmericanPut.Analysis.GapBankData
import AmericanPut.Analysis.InitialExpansion
import AmericanPut.Analysis.NormalizationTransfer
import AmericanPut.Analysis.OddGapIdentity
import AmericanPut.Analysis.PolynomialKernels
import AmericanPut.Analysis.TailRegularity
import AmericanPut.Analysis.WatsonExpansion

/-!
# Combining the analytic inputs for Theorem A

The theorem keeps the global bank equations and the small-cut inversion
estimates explicit.
-/

namespace AmericanPut

open Complex MeasureTheory Set PowerSeries
open scoped PowerSeries ComplexConjugate ContDiff

set_option maxHeartbeats 800000

/-- Differential transcendence follows from the stated analytic inputs. -/
theorem boundary_transcendental_of_bank_data
    (p : Parameters) (b : ℝ → ℝ) (hb : IsExerciseBoundary p b)
    (hreg : AnalyticOnNhd ℝ b (Ioi 0))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    {M : ℝ} (hM : 0 ≤ M) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hlead : deriv (initialJumpPullback p u) 0 ≠ 0)
    {Yplus Yminus D : ℝ → ℂ} (hYplus_c : Continuous Yplus) (hYplus₀ : Yplus 0 = 0)
    (hYplus_q : HasQuadrantContinuation Yplus)
    (hYminus_q : HasQuadrantContinuation (fun x ↦ conj (Yminus x)))
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hInit : EqOn (fun x ↦ initialJumpPullback p u (Real.sqrt x)) Yplus (Ico 0 r₀))
    (hagree : EqOn Yplus Yminus (Iio r₀)) (hYminus₀ : ∀ x ≤ 0, Yminus x = 0)
    (hD₀ : ∀ x ≤ 0, D x = 0)
    (hplus : ∀ x > 0, D x = Yplus x + jumpOperator (bankKernel (rho p) Complex.I) D x)
    (hminus : ∀ x > 0, D x = Yminus x + jumpOperator (bankKernel (rho p) (-Complex.I)) D x)
    (hCut : ∀ L ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∀ m : ℕ, ∃ C : ℝ, ∀ t ≥ 2,
      ‖Complex.ofReal (iteratedDeriv m (rescaledGap p b) t) - finiteCutIntegral D m L t‖ ≤
        C * Real.exp (-δ * t))
    (I : Set ℝ) (hI : IsOpen I) (hInonempty : I.Nonempty) (hIpos : I ⊆ Ioi 0) :
    DifferentiallyTranscendentalOn b I := by
  intro n P hP heq
  obtain ⟨t, ht⟩ := hInonempty
  obtain ⟨a, c, ht', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds ht)
  have heq' := equation_on_positive_of_eqOn_interval hreg P (ht'.1.trans ht'.2)
    (hsub.trans hIpos) (heq.mono hsub)
  obtain ⟨A, base, r₁, hr₁, hA, hbase, hnorm⟩ :=
    Formal.initialJump_normalizedBase p hu hM hdecay hlead
  let c₀ := Formal.gammaWeight 3 * deriv (initialJumpPullback p u) 0
  have hc₀ : c₀ ≠ 0 := mul_ne_zero (Formal.gammaWeight_ne_zero (by decide)) hlead
  let r := min (min r₀ r₁) 1
  have hr : 0 < r := lt_min (lt_min hr₀ hr₁) zero_lt_one
  have hrr₀ : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hrr₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₁' : r ≤ 1 := min_le_right _ _
  have hYseries : Formal.HasHalfPowerExpansion Yplus A r :=
    (hA.mono_radius hrr₁).congr (hInit.mono (Ico_subset_Ico_right hrr₀))
  have hDlocal : EqOn Yplus D (Icc (0 : ℝ) 1) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | hz
    · subst x
      rw [hYplus₀, hD₀ _ le_rfl]
    · have hh := hplus x hz
      rw [jumpOperator_eq_zero_of_le_one (bankKernel_zero (rho p) Complex.I) hx.2,
        add_zero] at hh
      exact hh.symm
  have hDseries : Formal.HasHalfPowerExpansion D A r :=
    hYseries.congr (hDlocal.mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hr₁')))
  let L := r / 2
  have hL : L ∈ Ioo 0 r := ⟨by dsimp [L]; linarith, by dsimp [L]; linarith⟩
  have hL₁ : L ∈ Ioo (0 : ℝ) 1 := ⟨hL.1, hL.2.trans_le hr₁'⟩
  have hDcont : ContinuousOn D (Icc 0 L) :=
    (hYplus_c.continuousOn.congr hDlocal.symm).mono (Icc_subset_Icc_right hL₁.2.le)
  obtain ⟨δ, hδ, hCut'⟩ := hCut L hL₁
  have hseries (m : ℕ) : Formal.HasAsymptoticSeries
      (fun x : ℝ ↦ Complex.ofReal (iteratedDeriv m (rescaledGap p b) (x ^ 2)⁻¹))
      ((Formal.rawSectorDeriv 0)^[m] (Formal.formalLaplace A)) := by
    obtain ⟨C, hC⟩ := hCut' m
    refine hDseries.derivative_series_of_finiteCut_exp_error
      (g := fun t ↦ Complex.ofReal (iteratedDeriv m (rescaledGap p b) t)) hL hDcont m hδ
      (C := C) fun t ht ↦ ?_
    rw [← Formal.finiteCutIntegral_eq_shiftJet_laplace]
    exact hC t ht
  obtain ⟨m, Q, hQ, _, hqeval⟩ := Analysis.regular_zerothSector_relation_of_boundary p b hreg
    (fun _ ht ↦ (hb.interior _ ht).1) hP heq' (Formal.formalLaplace A) hseries
  have hρ : (rho p : ℂ) ^ 2 ≠ 1 := by
    have hlt : (rho p) ^ 2 < 1 :=
      (sq_lt_one_iff_abs_lt_one _).2 (abs_lt.mpr (rho_mem_Ioo p))
    exact_mod_cast hlt.ne
  apply Formal.no_polynomial_baseEquation_of_bankIdentities (m := m) (rho p) hρ
    hc₀ hr hbase hYseries hnorm hYplus_c hYplus₀ hYplus_q hYminus_q
    (hagree.mono fun x hx ↦ hx.trans_le hrr₀) hYminus₀ hD₀ hplus hminus
  exact ⟨Q, hQ, by simpa only [hnorm] using hqeval⟩

/-- The conditional obstruction for the actual normalized gap, with its
leading coefficient and exponential bound deduced from the transform and mass. -/
theorem boundary_transcendental_of_normalized_bank_data
    (p : Parameters) (b : ℝ → ℝ) (hb : IsExerciseBoundary p b)
    (hreg : AnalyticOnNhd ℝ b (Ioi 0))
    (hint : IntegrableOn (rescaledGap p b) (Ioi 0))
    (hEq : SatisfiesGapEquation p (extendedBoundaryGap p b))
    {Yplus Yminus D : ℝ → ℂ} (hYplus_c : Continuous Yplus) (hYplus₀ : Yplus 0 = 0)
    (hYplus_q : HasQuadrantContinuation Yplus)
    (hYminus_q : HasQuadrantContinuation (fun x ↦ conj (Yminus x)))
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hInit : EqOn (fun x ↦ initialJumpPullback p (extendedBoundaryGap p b) (Real.sqrt x))
      Yplus (Ico 0 r₀))
    (hagree : EqOn Yplus Yminus (Iio r₀)) (hYminus₀ : ∀ x ≤ 0, Yminus x = 0)
    (hD₀ : ∀ x ≤ 0, D x = 0)
    (hplus : ∀ x > 0, D x = Yplus x + jumpOperator (bankKernel (rho p) Complex.I) D x)
    (hminus : ∀ x > 0, D x = Yminus x + jumpOperator (bankKernel (rho p) (-Complex.I)) D x)
    (hCut : ∀ L ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∀ m : ℕ, ∃ C : ℝ, ∀ t ≥ 2,
      ‖Complex.ofReal (iteratedDeriv m (rescaledGap p b) t) - finiteCutIntegral D m L t‖ ≤
        C * Real.exp (-δ * t))
    (I : Set ℝ) (hI : IsOpen I) (hInonempty : I.Nonempty) (hIpos : I ⊆ Ioi 0) :
    DifferentiallyTranscendentalOn b I := by
  obtain ⟨M, hM, hdecay⟩ := exists_exponential_bound_of_integrable_extendedBoundaryGap hb hint
  have hlead := extendedBoundaryGap_initialJump_deriv_ne_zero hb hint hEq
  exact boundary_transcendental_of_bank_data p b hb hreg
    (continuous_extendedBoundaryGap hb).continuousOn hM hdecay hlead
    hYplus_c hYplus₀ hYplus_q hYminus_q hr₀ hInit hagree hYminus₀ hD₀ hplus hminus hCut
    I hI hInonempty hIpos

/-- The analytic continuation and arithmetic argument for the normalized
exercise boundary. Its remaining inputs are the financial transform and
finite mass, positive-time analyticity, and the real tail derivative bounds. -/
theorem boundary_transcendental_of_gap_inputs
    (p : Parameters) (b : ℝ → ℝ) (hb : IsExerciseBoundary p b)
    (hA : AnalyticOnNhd ℝ b (Ioi 0))
    (hint : IntegrableOn (rescaledGap p b) (Ioi 0))
    (hEq : SatisfiesGapEquation p (extendedBoundaryGap p b))
    (hreg : ∀ t > 0, ContDiffAt ℝ ∞ (scaledGap (extendedBoundaryGap p b)) t)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ t ≥ 1,
      ‖iteratedDeriv n (scaledGap (extendedBoundaryGap p b)) t‖ ≤ N * Real.exp t)
    (I : Set ℝ) (hI : IsOpen I) (hInonempty : I.Nonempty) (hIpos : I ⊆ Ioi 0) :
    DifferentiallyTranscendentalOn b I := by
  obtain ⟨M, hM, hd⟩ := exists_exponential_bound_of_integrable_extendedBoundaryGap hb hint
  have hdecay (t : ℝ) (ht : 0 < t) :
      0 ≤ extendedBoundaryGap p b t ∧ extendedBoundaryGap p b t ≤ M * Real.exp (-t) := by
    exact ⟨(extendedBoundaryGap_mem_Icc hb t).1, (le_abs_self _).trans (hd t ht)⟩
  have hu := continuous_extendedBoundaryGap hb
  obtain ⟨Yplus, Yminus, D, hyc, hy₀, hyq, hyq', hInit, hagree, hy'₀, hD₀, hplus, hminus, hcut⟩ :=
    exists_bank_data_of_gap_equation p hu.measurable hu.continuousOn hM hdecay hEq hreg hderiv
  refine boundary_transcendental_of_normalized_bank_data p b hb hA hint hEq
    hyc hy₀ hyq hyq' zero_lt_one hInit hagree hy'₀ hD₀ hplus hminus ?_ I hI hInonempty hIpos
  intro L hL
  obtain ⟨δ, hδ, hδ'⟩ := hcut L hL
  refine ⟨δ, hδ, fun m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hδ' m
  refine ⟨C, fun t ht ↦ ?_⟩
  rw [← Analysis.iteratedDeriv_scaledGap_extendedBoundaryGap p hb hA m (by linarith : 0 < t)]
  exact hC t ht

/-- It suffices to prove the financial transform and finite gap mass,
together with the positive-time family of controlled holomorphic extensions. -/
theorem boundary_transcendental_of_uniform_gap_extensions
    (p : Parameters) (b : ℝ → ℝ) (hb : IsExerciseBoundary p b)
    (hint : IntegrableOn (rescaledGap p b) (Ioi 0))
    (hEq : SatisfiesGapEquation p (extendedBoundaryGap p b))
    (hExt : ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∃ M ≥ 0, ∀ t : ℝ, ε ≤ t → ∃ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f (Metric.ball (t : ℂ) (2 * r)) ∧
      (∀ z ∈ Metric.sphere (t : ℂ) r, ‖f z‖ ≤ M) ∧
      EqOn (fun x : ℝ ↦ (extendedBoundaryGap p b x : ℂ)) (fun x ↦ f (x : ℂ))
        (Ioo (t - r) (t + r)))
    (I : Set ℝ) (hI : IsOpen I) (hInonempty : I.Nonempty) (hIpos : I ⊆ Ioi 0) :
    DifferentiallyTranscendentalOn b I := by
  obtain ⟨hu, hreg, hderiv⟩ := Analysis.scaledGap_regular_of_uniform_extensions _ hExt
  exact boundary_transcendental_of_gap_inputs p b hb
    (Analysis.analyticOnNhd_boundary_of_extendedBoundaryGap hb hu) hint hEq hreg hderiv
    I hI hInonempty hIpos

end AmericanPut
