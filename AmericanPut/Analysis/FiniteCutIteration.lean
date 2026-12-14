import AmericanPut.Analysis.GapFiniteCutInversion
import AmericanPut.Analysis.GapTraceRegularity
import AmericanPut.Analysis.GlobalContinuation
import Mathlib.Topology.MetricSpace.Holder

/-! # Iteration of finite-cut inversion to increasing depths -/

namespace AmericanPut

open Complex MeasureTheory Set
open scoped ContDiff Interval

/-- At each available cut, a Hölder density gives the inversion estimate for
every derivative, with every positive loss in the exponential rate. -/
def HasFiniteCutInversion (u : ℝ → ℝ) (N : ℝ) : Prop :=
  ∀ L ∈ Ioo (0 : ℝ) N, ∃ D : ℝ → ℂ,
    ContinuousOn D (Icc 0 L) ∧ D 0 = 0 ∧
    (∃ α B : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 ≤ B ∧
      ∀ x ∈ Icc (0 : ℝ) L, ∀ y ∈ Icc (0 : ℝ) L, ‖D x - D y‖ ≤ B * |x - y| ^ α) ∧
    ∀ ε > 0, ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ t ≥ 2,
      ‖iteratedDeriv m (scaledGap u) t - finiteCutIntegral D m L t‖ ≤ C * Real.exp (-(L - ε) * t)

theorem exists_tapered_approximation_of_finiteCut {u : ℝ → ℝ} {M N L : ℝ}
    (hM : 0 ≤ M) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hN : 0 < N) (hL : L < N + 1) (hcuts : HasFiniteCutInversion u N) :
    ∃ (D : ℝ → ℂ) (R l α BD MD B C : ℝ),
      0 ≤ R ∧ L < l + 1 ∧ Continuous D ∧ Integrable D ∧
      (∀ x ≤ 0, D x = 0) ∧ (∀ x ≥ R, D x = 0) ∧
      0 < α ∧ α ≤ 1 ∧ 0 ≤ BD ∧ (∀ x, ‖D x‖ ≤ MD) ∧
      (∀ x y, ‖D x - D y‖ ≤ BD * |x - y| ^ α) ∧
      1 ≤ B ∧ M ≤ B ∧ 0 ≤ C ∧ (∀ t > 0, ‖densityLaplace D t‖ ≤ B) ∧
      ∀ t > 0, ‖scaledGap u t - densityLaplace D t‖ ≤ C * Real.exp (-l * t) := by
  let l := (max (L - 1) 0 + N) / 2
  let R := (l + N) / 2
  let ε := (R - l) / 2
  have hm : max (L - 1) 0 < N := max_lt (by linarith) hN
  have hl₀ : 0 ≤ l := by dsimp [l]; positivity [le_max_right (L - 1) 0]
  have hlN : l < N := by dsimp [l]; linarith
  have hldepth : L < l + 1 := by dsimp [l]; linarith [le_max_left (L - 1) 0]
  have hlR : l < R := by dsimp [R]; linarith
  have hR : R ∈ Ioo (0 : ℝ) N := ⟨hl₀.trans_lt hlR, by dsimp [R]; linarith⟩
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨D, hD, hD0, ⟨α, BD, hα₀, hα₁, hBD, hHolder⟩, hinvert⟩ := hcuts R hR
  obtain ⟨K, hK, hCut⟩ := hinvert ε hε 0
  have hCut' (t : ℝ) (ht : 2 ≤ t) :
      ‖scaledGap u t - ∫ x in (0 : ℝ)..R, Complex.exp (-(t : ℂ) * x) * D x‖ ≤
        K * Real.exp (-(R - ε) * t) := by
    simpa [finiteCutIntegral, mul_comm (-(t : ℂ)), ← neg_mul] using hCut t ht
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  obtain ⟨B₀, hB₀, hHolder'⟩ := taperedDensity_holder hlR hR.1.le hα₀ hα₁ hBD hM₀ hHolder
  have hlε : l ≤ R - ε := by dsimp [ε]; linarith
  obtain ⟨B, hB, hMB, hDB, C, hC, herr⟩ :=
    exists_taperedGap_error hM hdecay hl₀ hlR hR.1.le hD hD0 hlε hK hCut'
  let D' := taperedDensity D l R hR.1.le
  have hD' := continuous_taperedDensity (l := l) hR.1.le hD
  have hD'0 (x : ℝ) (hx : x ≤ 0) := taperedDensity_eq_zero_of_nonpos (l := l) hD0 hR.1.le hx
  have hD'R (x : ℝ) (hx : R ≤ x) := taperedDensity_eq_zero_of_ge (D := D) hlR hR.1.le hx
  have hBound (x : ℝ) : ‖D' x‖ ≤ M₀ := by
    change ‖(densityTaper l R x : ℂ) * D (projIcc 0 R hR.1.le x)‖ ≤ M₀
    rw [norm_mul, norm_real, Real.norm_of_nonneg (densityTaper_mem_Icc l R x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (densityTaper_mem_Icc l R x).2).trans
      (hM₀ _ (projIcc 0 R hR.1.le x).property)
  exact ⟨D', R, l, α, B₀, M₀, B, C, hR.1.le, hldepth, hD', integrable_taperedDensity hlR hR.1.le hD hD0,
    hD'0, hD'R, hα₀, hα₁, hB₀, hBound, hHolder', hB, hMB, hC, hDB, herr⟩

private theorem continuousOn_of_holderBound {f : ℝ → ℂ} {s : Set ℝ} {C α : ℝ} (hC : 0 ≤ C)
    (hα : 0 < α) (h : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * |x - y| ^ α) : ContinuousOn f s := by
  let c : NNReal := ⟨C, hC⟩
  let a : NNReal := ⟨α, hα.le⟩
  have hh : HolderOnWith c a f s := by
    intro x hx y hy
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ a.coe_nonneg,
      ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow, ← dist_nndist, ← dist_nndist,
      dist_eq_norm, Real.dist_eq]
    exact h x hx y hy
  exact hh.continuousOn hα

private theorem exists_finiteCut_of_tapered_approximation (p : Parameters) {u : ℝ → ℝ} {D : ℝ → ℂ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M R B C l L α BD MD : ℝ} {J : ℕ}
    (hJ : 1 ≤ J) (hM : 0 ≤ M) (hdecay : ∀ t > 0, 0 ≤ u t ∧ u t ≤ M * Real.exp (-t))
    (hD : Continuous D) (hDi : Integrable D) (hD0 : ∀ x ≤ 0, D x = 0) (hR : 0 ≤ R)
    (hDR : ∀ x ≥ R, D x = 0) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hMD : ∀ x, ‖D x‖ ≤ MD) (hBD₀ : 0 ≤ BD) (hBD : ∀ x y, ‖D x - D y‖ ≤ BD * |x - y| ^ α)
    (hB : 1 ≤ B) (hMB : M ≤ B) (hC : 0 ≤ C) (hDB : ∀ t > 0, ‖densityLaplace D t‖ ≤ B)
    (herr : ∀ t > 0, ‖scaledGap u t - densityLaplace D t‖ ≤ C * Real.exp (-l * t))
    (hL : 0 ≤ L) (hLJ : L < J) (hLl : L < l + 1) (hEq : SatisfiesGapEquation p u)
    (hreg : ∀ x > 0, ContDiffAt ℝ ∞ (scaledGap u) x)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ x ≥ 1, ‖iteratedDeriv n (scaledGap u) x‖ ≤ N * Real.exp x) :
    ∃ D' : ℝ → ℂ, ContinuousOn D' (Icc 0 L) ∧ D' 0 = 0 ∧
      (∃ α B : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 ≤ B ∧
        ∀ x ∈ Icc (0 : ℝ) L, ∀ y ∈ Icc (0 : ℝ) L, ‖D' x - D' y‖ ≤ B * |x - y| ^ α) ∧
      ∀ ε > 0, ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ t ≥ 2,
        ‖iteratedDeriv m (scaledGap u) t - finiteCutIntegral D' m L t‖ ≤ C * Real.exp (-(L - ε) * t) := by
  have hd (t : ℝ) (ht : 0 < t) : |u t| ≤ M * Real.exp (-t) := by
    rw [abs_of_nonneg (hdecay t ht).1]
    exact (hdecay t ht).2
  have hBanks := continuedGapRealBank_holder p humeas hu J hM hd hD hDi hD0 hR hDR
    hα hα₁ hMD hBD₀ hBD hB hMB hC hDB herr hL hLJ hLl
  obtain ⟨T, hT, hT'⟩ := continuedGapJump_holder_of_banks hBanks
  let H := min (J : ℝ) (l + 1)
  have hLH : L < H := lt_min hLJ hLl
  have hα₂ : 0 < α / 2 := by positivity
  refine ⟨continuedGapJump p u D J, continuousOn_of_holderBound hT hα₂ hT', continuedGapJump_zero p u J hD0,
    ⟨α / 2, T, hα₂, by linarith, hT, hT'⟩, ?_⟩
  intro ε hε m
  exact continuedGapJump_finiteCut p humeas hu hJ hM hdecay hD hDi hD0 hR hDR hα hMD hBD
    hB hMB hC hDB herr (min_le_left (J : ℝ) (l + 1)) (min_le_right (J : ℝ) (l + 1))
    hL hLH hEq hreg hderiv hε m

/-- The normalized Laplace equation, positivity, and the derivative bounds
give finite-cut inversion at every positive cut and for every derivative. -/
theorem hasFiniteCutInversion_all (p : Parameters) {u : ℝ → ℝ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, 0 ≤ u t ∧ u t ≤ M * Real.exp (-t)) (hEq : SatisfiesGapEquation p u)
    (hreg : ∀ x > 0, ContDiffAt ℝ ∞ (scaledGap u) x)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ x ≥ 1, ‖iteratedDeriv n (scaledGap u) x‖ ≤ N * Real.exp x)
    (H : ℝ) : HasFiniteCutInversion u H := by
  have hd (t : ℝ) (ht : 0 < t) : |u t| ≤ M * Real.exp (-t) := by
    rw [abs_of_nonneg (hdecay t ht).1]
    exact (hdecay t ht).2
  have hD0 (t : ℝ) : densityLaplace (0 : ℝ → ℂ) t = 0 := by simp [densityLaplace, oneSidedLaplace]
  have hbase : HasFiniteCutInversion u 1 := by
    intro L hL
    have hApprox (t : ℝ) (ht : t > 0) :
        ‖scaledGap u t - densityLaplace (0 : ℝ → ℂ) t‖ ≤ M * Real.exp (-0 * t) := by
      rw [hD0, sub_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
      exact norm_scaledGap_le hd ht
    exact exists_finiteCut_of_tapered_approximation p humeas hu (J := 1) (by omega) hM hdecay
      continuous_zero (by simp) (R := 0) (l := 0) (α := 1) (BD := 0) (MD := 0) (B := 1 + M)
      (by simp) le_rfl (by simp) one_pos le_rfl (by simp) le_rfl (by simp) (by linarith)
      (by linarith) hM (fun t ht ↦ by rw [hD0, norm_zero]; positivity) hApprox hL.1.le
      (by simpa using hL.2) (by linarith [hL.2]) hEq hreg hderiv
  have hstep (n : ℕ) (hn : HasFiniteCutInversion u ((n : ℝ) + 1)) :
      HasFiniteCutInversion u ((n : ℝ) + 2) := by
    intro L hL
    obtain ⟨D, R, l, α, BD, MD, B, C, hR, hl, hD, hDi, hD0', hDR, hα, hα₁, hBD₀, hMD, hBD,
        hB, hMB, hC, hDB, herr⟩ := exists_tapered_approximation_of_finiteCut hM hd
      (show 0 < (n : ℝ) + 1 by positivity) (show L < (n : ℝ) + 1 + 1 by linarith [hL.2]) hn
    have hLJ : L < ((n + 2 : ℕ) : ℝ) := by simpa using hL.2
    exact exists_finiteCut_of_tapered_approximation p humeas hu (J := n + 2) (by omega) hM hdecay
      hD hDi hD0' hR hDR hα hα₁ hMD hBD₀ hBD hB hMB hC hDB herr hL.1.le hLJ hl hEq hreg hderiv
  have hn (n : ℕ) : HasFiniteCutInversion u ((n : ℝ) + 1) := by
    induction n with
    | zero => simpa using hbase
    | succ n ih => simpa [Nat.cast_succ, add_assoc, one_add_one_eq_two] using hstep n ih
  obtain ⟨n, hnH⟩ := exists_nat_gt H
  intro L hL
  exact hn n L ⟨hL.1, by linarith [hL.2]⟩

/-- A local continuation whose jump gives the finite-cut estimates and
has a Hölder estimate on every compact subcut. -/
theorem exists_gapContinuationAt_of_finiteCut (p : Parameters) {u : ℝ → ℝ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M H : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hdecay : ∀ t > 0, 0 ≤ u t ∧ u t ≤ M * Real.exp (-t)) (hEq : SatisfiesGapEquation p u)
    (hreg : ∀ x > 0, ContDiffAt ℝ ∞ (scaledGap u) x)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ x ≥ 1, ‖iteratedDeriv n (scaledGap u) x‖ ≤ N * Real.exp x)
    (hcuts : HasFiniteCutInversion u (H + 1)) :
    ∃ F : GapContinuationAt u H, gapBanksJump F.bank 0 = 0 ∧
      ∀ L ∈ Ioo (0 : ℝ) H,
        (∃ α B : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 ≤ B ∧
          ∀ x ∈ Icc (0 : ℝ) L, ∀ y ∈ Icc (0 : ℝ) L, ‖gapBanksJump F.bank x - gapBanksJump F.bank y‖ ≤ B * |x - y| ^ α) ∧
        ∀ ε > 0, ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ t ≥ 2,
          ‖iteratedDeriv m (scaledGap u) t - finiteCutIntegral (gapBanksJump F.bank) m L t‖ ≤ C * Real.exp (-(L - ε) * t) := by
  have hd (t : ℝ) (ht : 0 < t) : |u t| ≤ M * Real.exp (-t) := by
    rw [abs_of_nonneg (hdecay t ht).1]
    exact (hdecay t ht).2
  obtain ⟨J, hJ⟩ := exists_nat_gt (max H 1)
  have hHJ : H < (J : ℝ) := (le_max_left H 1).trans_lt hJ
  have hJ₁ : 1 ≤ J := by exact_mod_cast (show (1 : ℝ) ≤ J from (le_max_right H 1).trans hJ.le)
  obtain ⟨D, R, l, α, BD, MD, B, C, hR, hl, hD, hDi, hD0, hDR, hα, hα₁, hBD₀, hMD, hBD,
      hB, hMB, hC, hDB, herr⟩ := exists_tapered_approximation_of_finiteCut hM hd
    (show 0 < H + 1 by linarith) (show H < H + 1 + 1 by linarith) hcuts
  let F : GapContinuationAt u H := ⟨continuedGapStep p u D J, continuedGapBank p u D J,
    analyticOnNhd_continuedGapStep p humeas hu J hM hd hD hD0 hR hDR hB hMB hC hDB herr hHJ.le hl.le,
    fun _ ht ↦ continuedGapStep_eq_real p humeas hM hd hD hDi hD0 hR hDR hJ₁ hEq ht,
    continuousOn_continuedGapBank p humeas hu J hM hd hD hDi hD0 hR hDR hα hMD hBD hB hMB hC hDB herr hHJ.le hl.le,
    fun upper s hs hi ↦ continuedGapBank_eq J upper hi⟩
  have hJump (x : ℝ) (hx : 0 ≤ x) : gapBanksJump F.bank x = continuedGapJump p u D J x := by
    simp [F, gapBanksJump, continuedGapJump, hx]
  refine ⟨F, (hJump 0 le_rfl).trans (continuedGapJump_zero p u J hD0), ?_⟩
  intro L hL
  have hBanks := continuedGapRealBank_holder p humeas hu J hM hd hD hDi hD0 hR hDR
    hα hα₁ hMD hBD₀ hBD hB hMB hC hDB herr hL.1.le (hL.2.trans hHJ) (hL.2.trans hl)
  obtain ⟨T, hT, hT'⟩ := continuedGapJump_holder_of_banks hBanks
  refine ⟨⟨α / 2, T, by positivity, by linarith, hT, ?_⟩, ?_⟩
  · intro x hx y hy
    rw [hJump x hx.1, hJump y hy.1]
    exact hT' x hx y hy
  · intro ε hε m
    have hI (t : ℝ) : finiteCutIntegral (gapBanksJump F.bank) m L t =
        finiteCutIntegral (continuedGapJump p u D J) m L t := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hL.1.le] at hx
      dsimp only
      rw [hJump x hx.1]
    obtain ⟨K, hK, hK'⟩ := continuedGapJump_finiteCut p humeas hu hJ₁ hM hdecay hD hDi hD0 hR hDR hα hMD hBD
      hB hMB hC hDB herr hHJ.le hl.le hL.1.le hL.2 hEq hreg hderiv hε m
    exact ⟨K, hK, fun t ht ↦ (hI t).symm ▸ hK' t ht⟩

/-- The normalized gap transform has a single global cut density, and the
finite-cut estimates for all derivatives use that same density. -/
theorem exists_gapContinuation_finiteCut (p : Parameters) {u : ℝ → ℝ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, 0 ≤ u t ∧ u t ≤ M * Real.exp (-t)) (hEq : SatisfiesGapEquation p u)
    (hreg : ∀ x > 0, ContDiffAt ℝ ∞ (scaledGap u) x)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ x ≥ 1, ‖iteratedDeriv n (scaledGap u) x‖ ≤ N * Real.exp x) :
    ∃ G : GapContinuation u, G.jump 0 = 0 ∧ ∀ L > 0,
      (∃ α B : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 ≤ B ∧
        ∀ x ∈ Icc (0 : ℝ) L, ∀ y ∈ Icc (0 : ℝ) L, ‖G.jump x - G.jump y‖ ≤ B * |x - y| ^ α) ∧
      ∀ ε > 0, ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ t ≥ 2,
        ‖iteratedDeriv m (scaledGap u) t - finiteCutIntegral G.jump m L t‖ ≤ C * Real.exp (-(L - ε) * t) := by
  have hcut := hasFiniteCutInversion_all p humeas hu hM hdecay hEq hreg hderiv
  obtain ⟨G, hG⟩ := exists_gapContinuation_of_local (fun A hA ↦ by
    obtain ⟨F, _⟩ := exists_gapContinuationAt_of_finiteCut p humeas hu hM hA hdecay hEq hreg hderiv (hcut (A + 1))
    exact ⟨F⟩)
  have heq (A : ℝ) (hA : 0 ≤ A) (F : GapContinuationAt u A) :
      EqOn G.jump (gapBanksJump F.bank) (Ico 0 A) :=
    gapBanksJump_eqOn_of_bank_eqOn (hG A hA F).2
  refine ⟨G, ?_, ?_⟩
  · obtain ⟨F, h0, _⟩ := exists_gapContinuationAt_of_finiteCut p humeas hu hM zero_le_one hdecay hEq
      hreg hderiv (hcut ((1 : ℝ) + 1))
    exact (heq 1 zero_le_one F ⟨le_rfl, zero_lt_one⟩).trans h0
  · intro L hL
    let A := L + 1
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hLA : L < A := lt_add_one L
    obtain ⟨F, _, hF⟩ := exists_gapContinuationAt_of_finiteCut p humeas hu hM hA hdecay hEq
      hreg hderiv (hcut (A + 1))
    have hsame : EqOn G.jump (gapBanksJump F.bank) (Icc 0 L) := by
      intro x hx
      exact heq A hA F (show x ∈ Ico 0 A from ⟨hx.1, hx.2.trans_lt hLA⟩)
    obtain ⟨⟨α, B, hα₀, hα₁, hB, hHolder⟩, hInv⟩ := hF L ⟨hL, hLA⟩
    refine ⟨⟨α, B, hα₀, hα₁, hB, ?_⟩, ?_⟩
    · intro x hx y hy
      rw [hsame hx, hsame hy]
      exact hHolder x hx y hy
    · intro ε hε m
      obtain ⟨C, hC, hBound⟩ := hInv ε hε m
      refine ⟨C, hC, fun t ht ↦ ?_⟩
      have hI : finiteCutIntegral G.jump m L t = finiteCutIntegral (gapBanksJump F.bank) m L t := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hL.le] at hx
        dsimp only
        rw [hsame hx]
      rw [hI]
      exact hBound t ht

end AmericanPut
