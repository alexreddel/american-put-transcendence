import AmericanPut.Analysis.ContinuationBanks
import AmericanPut.Analysis.FiniteCutIteration
import AmericanPut.Analysis.JumpRecursion

/-! # The exact delayed-convolution jump equation -/

namespace AmericanPut

open Complex MeasureTheory Set
open scoped Interval

/-- The finite powers in the Taylor jump formula give the locally finite
shift operator wherever the cut lies below the Taylor order. -/
theorem finite_convolution_sum_eq_jumpOperator (ρ ω : ℂ) {D : ℝ → ℂ} {x : ℝ} {J : ℕ}
    (hD0 : ∀ y ≤ 0, D y = 0) (hxJ : x ≤ J) :
    (∑ j ∈ Finset.Icc 2 J, bankKernel ρ ω (j - 1) x * rayConvolutionPower D (j - 1)
      (x - (j - 1 : ℕ))) = jumpOperator (bankKernel ρ ω) D x := by
  classical
  rw [jumpOperator, integerShiftSum_eq_sum hxJ]
  let f (k : ℕ) := bankKernel ρ ω k x * rayConvolutionPower D k (x - k)
  have hTerm (k : ℕ) : integerShift k (fun y ↦ bankKernel ρ ω k (y + k) * rayConvolutionPower D k y) x = f k := by
    by_cases hk : (k : ℝ) < x
    · simp [integerShift, hk, f]
    · rw [integerShift, ite_eq_right hk]
      have harg : x - (k : ℝ) ≤ 0 := sub_nonpos.mpr (le_of_not_gt hk)
      simp [f, rayConvolutionPower_eq_zero_of_nonpos hD0 k harg]
  simp only [hTerm]
  change (∑ j ∈ Finset.Icc 2 J, f (j - 1)) = _
  have hzero : f 0 = 0 := by simp [f]
  calc
    _ = ∑ k ∈ (Finset.range J).erase 0, f k := by
      apply Finset.sum_bij (fun j _ ↦ j - 1)
      · intro j hj
        obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      · intro i hi j hj hij
        have h₁ := (Finset.mem_Icc.mp hi).1
        have h₂ := (Finset.mem_Icc.mp hj).1
        omega
      · intro k hk
        obtain ⟨h₁, h₂⟩ := Finset.mem_erase.mp hk
        have h₃ := Finset.mem_range.mp h₂
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rfl
    _ = ∑ k ∈ Finset.range J, f k := by
      apply Finset.sum_subset (Finset.erase_subset _ _)
      intro k hk hn
      have hk₀ : k = 0 := by by_contra he; exact hn (Finset.mem_erase.mpr ⟨he, hk⟩)
      rwa [hk₀]

/-- At arguments up to one unit past the taper onset, the genuine jump
obeys (10) with the original density in the shifted convolutions. -/
theorem continuedGapJump_eq_sameBank_add_jumpOperator (p : Parameters) (u : ℝ → ℝ)
    {D : ℝ → ℂ} {l R : ℝ} (hlR : l < R) (hR : 0 ≤ R) (hD0 : ∀ y ≤ 0, D y = 0)
    (J : ℕ) (upper : Bool) {x : ℝ} (hx : 0 ≤ x) (hxJ : x ≤ J) (hxl : x ≤ l + 1) :
    continuedGapJump p u (taperedDensity D l R hR) J x =
      continuedGapSameBankTrace p u (taperedDensity D l R hR) J upper x +
        jumpOperator (bankKernel (rho p) (if upper then I else -I)) D x := by
  rw [continuedGapJump_eq_sameBank_add p u _ J upper hx,
    ← finite_convolution_sum_eq_jumpOperator (rho p) (if upper then I else -I) hD0 hxJ]
  apply congrArg (fun w : ℂ ↦ continuedGapSameBankTrace p u (taperedDensity D l R hR) J upper x + w)
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := (Finset.mem_Icc.mp hj).1
  have h₁ : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - 1 by omega)
  rw [rayConvolutionPower_taperedDensity_eq hlR hR hD0 (j - 1) (by linarith : x - (j - 1 : ℕ) ≤ l)]

/-- The delayed-kernel correction gives the two continuations of the
same leading jump on the real cut-depth axis. -/
noncomputable def GapContinuation.sameBankTrace {u : ℝ → ℝ} (G : GapContinuation u)
    (ρ : ℂ) (upper : Bool) (x : ℝ) : ℂ :=
  G.jump x - jumpOperator (bankKernel ρ (if upper then I else -I)) G.jump x

theorem GapContinuation.jump_eq_zero_of_nonpos {u : ℝ → ℝ} (G : GapContinuation u)
    (hG0 : G.jump 0 = 0) {x : ℝ} (hx : x ≤ 0) : G.jump x = 0 := by
  rcases lt_or_eq_of_le hx with h | h
  · simp [GapContinuation.jump, gapBanksJump, h.not_ge]
  · simpa [h] using hG0

/-- The global jump, tapered beyond a requested cut depth. -/
noncomputable def GapContinuation.taperedJump {u : ℝ → ℝ} (G : GapContinuation u)
    (A : ℝ) (hA : 0 ≤ A) : ℝ → ℂ := taperedDensity G.jump A (A + 1) (by positivity)

theorem GapContinuation.sameBankTrace_zero {u : ℝ → ℝ} (G : GapContinuation u)
    (ρ : ℂ) (upper : Bool) (hG0 : G.jump 0 = 0) : G.sameBankTrace ρ upper 0 = 0 := by
  simp [GapContinuation.sameBankTrace, hG0, jumpOperator]

/-- Before the first delay, the same-bank trace is the normalized jump. -/
theorem GapContinuation.sameBankTrace_eq_jump_of_le_one {u : ℝ → ℝ} (G : GapContinuation u)
    (ρ : ℂ) (upper : Bool) {x : ℝ} (hx : x ≤ 1) : G.sameBankTrace ρ upper x = G.jump x := by
  rw [GapContinuation.sameBankTrace, jumpOperator, integerShiftSum_eq_sum (N := 1) (by simpa using hx)]
  simp [integerShift]

theorem GapContinuation.continuousOn_jump {u : ℝ → ℝ} (G : GapContinuation u) :
    ContinuousOn G.jump (Ici 0) := by
  have hU : ContinuousOn (fun x : ℝ ↦ G.bank true (-(x : ℂ))) (Ici 0) :=
    (G.continuousBank true).comp continuous_ofReal.neg.continuousOn (fun x hx ↦ by simp)
  have hL : ContinuousOn (fun x : ℝ ↦ G.bank false (x : ℂ)) (Ici 0) :=
    (G.continuousBank false).comp continuous_ofReal.continuousOn (fun x hx ↦ by simp)
  apply ((hL.sub hU).div_const (2 * (Real.pi : ℂ) * I)).congr
  intro x hx
  simp [GapContinuation.jump, gapBanksJump, show 0 ≤ x from hx]

theorem GapContinuation.continuous_jump {u : ℝ → ℝ} (G : GapContinuation u) (hG0 : G.jump 0 = 0) :
    Continuous G.jump := by
  have hL : ContinuousOn G.jump (Iic 0) := continuousOn_const.congr (fun x hx ↦ G.jump_eq_zero_of_nonpos hG0 hx)
  have h := hL.union_of_isClosed G.continuousOn_jump isClosed_Iic isClosed_Ici
  rwa [Iic_union_Ici, continuousOn_univ] at h

theorem GapContinuation.continuous_sameBankTrace {u : ℝ → ℝ} (G : GapContinuation u)
    (ρ : ℂ) (upper : Bool) (hG0 : G.jump 0 = 0) : Continuous (G.sameBankTrace ρ upper) := by
  have hD := G.continuous_jump hG0
  unfold GapContinuation.sameBankTrace jumpOperator
  apply hD.sub
  apply continuous_integerShiftSum
  · intro n
    exact ((continuous_bankKernel _ _ n).comp (continuous_id.add continuous_const)).mul
      (continuous_rayConvolutionPower hD n)
  · intro n
    rw [rayConvolutionPower_eq_zero_of_nonpos (fun _ hx ↦ G.jump_eq_zero_of_nonpos hG0 hx) n le_rfl, mul_zero]

/-- The global jump and its opposite same-bank trace admit the exact
integer-shift expansions of (12). -/
theorem GapContinuation.shift_expansions {u : ℝ → ℝ} (G : GapContinuation u)
    (ρ : ℂ) (hG0 : G.jump 0 = 0) :
    G.jump = integerShiftSum (jumpShiftFamily (bankKernel ρ I) (G.sameBankTrace ρ true)) ∧
      ∀ x > 0, G.sameBankTrace ρ false x = integerShiftSum
        (oppositeTraceFamily (bankKernel ρ I) (bankKernel ρ (-I)) (G.sameBankTrace ρ true)) x := by
  apply shift_expansions_of_jump_equations (bankKernel_zero ρ I) (continuous_bankKernel ρ I)
    (G.continuous_sameBankTrace ρ true hG0) (G.sameBankTrace_zero ρ true hG0)
    (fun _ hx ↦ G.jump_eq_zero_of_nonpos hG0 hx)
  · intro x hx
    simp [GapContinuation.sameBankTrace]
  · intro x hx
    simp [GapContinuation.sameBankTrace]

/-- A tapered global jump supplies the data for the same-bank expression
on every finite cut. Its real trace agrees with the globally defined
delayed-kernel correction. -/
theorem exists_taperedGlobalJump_data (p : Parameters) {u : ℝ → ℝ} (G : GapContinuation u)
    (hG0 : G.jump 0 = 0) (humeas : Measurable u) (hu : ContinuousOn u (Ici 0))
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) (hEq : SatisfiesGapEquation p u)
    (hHolder : ∃ α B : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 ≤ B ∧
      ∀ x ∈ Icc (0 : ℝ) (A + 1), ∀ y ∈ Icc (0 : ℝ) (A + 1), ‖G.jump x - G.jump y‖ ≤ B * |x - y| ^ α)
    (hinv : ∃ C ≥ (0 : ℝ), ∀ t ≥ 2,
      ‖scaledGap u t - finiteCutIntegral G.jump 0 (A + 1) t‖ ≤ C * Real.exp (-(A + 1 / 2) * t)) :
    let D := G.taperedJump A hA
    ∃ α BD MD B C : ℝ, Continuous D ∧ Integrable D ∧ (∀ x ≤ 0, D x = 0) ∧ (∀ x ≥ A + 1, D x = 0) ∧
      0 < α ∧ α ≤ 1 ∧ 0 ≤ BD ∧ (∀ x, ‖D x‖ ≤ MD) ∧ (∀ x y, ‖D x - D y‖ ≤ BD * |x - y| ^ α) ∧
      1 ≤ B ∧ M ≤ B ∧ 0 ≤ C ∧ (∀ t > 0, ‖densityLaplace D t‖ ≤ B) ∧
      (∀ t > 0, ‖scaledGap u t - densityLaplace D t‖ ≤ C * Real.exp (-A * t)) ∧
      ∀ J : ℕ, 1 ≤ J → A < J → ∀ upper : Bool,
        EqOn (continuedGapSameBankTrace p u D J upper) (G.sameBankTrace (rho p) upper) (Icc 0 A) := by
  let R := A + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hAR : A < R := lt_add_one A
  let D := G.taperedJump A hA
  have hGc : ContinuousOn G.jump (Icc 0 R) := G.continuousOn_jump.mono (fun _ h ↦ h.1)
  have hD : Continuous D := continuous_taperedDensity hR hGc
  have hD0 (x : ℝ) (hx : x ≤ 0) : D x = 0 := taperedDensity_eq_zero_of_nonpos hG0 hR hx
  have hDR (x : ℝ) (hx : R ≤ x) : D x = 0 := taperedDensity_eq_zero_of_ge hAR hR hx
  have hDi : Integrable D := integrable_taperedDensity hAR hR hGc hG0
  obtain ⟨MD, hMD⟩ := isCompact_Icc.exists_bound_of_continuousOn hGc
  obtain ⟨α, B₀, hα, hα₁, hB₀, hHolder₀⟩ := hHolder
  obtain ⟨BD, hBD, hHolder'⟩ := taperedDensity_holder hAR hR hα hα₁ hB₀ hMD hHolder₀
  obtain ⟨C₀, hC₀, hinv₀⟩ := hinv
  have hcut (t : ℝ) (ht : 2 ≤ t) :
      ‖scaledGap u t - ∫ x in (0 : ℝ)..R, Complex.exp (-(t : ℂ) * x) * G.jump x‖ ≤
        C₀ * Real.exp (-(A + 1 / 2) * t) := by
    simpa [finiteCutIntegral, R, mul_comm (-(t : ℂ)), ← neg_mul] using hinv₀ t ht
  obtain ⟨B, hB, hMB, hBound, C, hC, herr⟩ := exists_taperedGap_error hM hdecay hA hAR hR hGc hG0
    (show A ≤ A + 1 / 2 by linarith) hC₀ hcut
  have hMD' (x : ℝ) : ‖D x‖ ≤ MD := by
    change ‖(densityTaper A R x : ℂ) * G.jump (projIcc 0 R hR x)‖ ≤ MD
    rw [norm_mul, norm_real, Real.norm_of_nonneg (densityTaper_mem_Icc A R x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (densityTaper_mem_Icc A R x).2).trans
      (hMD _ (projIcc 0 R hR x).property)
  refine ⟨α, BD, MD, B, C, hD, hDi, hD0, hDR, hα, hα₁, hBD, hMD', hHolder', hB, hMB, hC, hBound, herr, ?_⟩
  intro J hJ hAJ upper x hx
  let H := min (J : ℝ) (A + 1)
  have hAH : A < H := lt_min hAJ hAR
  have hH : 0 ≤ H := hA.trans hAH.le
  have hHJ : H ≤ (J : ℝ) := min_le_left _ _
  have hHl : H ≤ A + 1 := min_le_right _ _
  let F : GapContinuationAt u H := ⟨continuedGapStep p u D J, continuedGapBank p u D J,
    analyticOnNhd_continuedGapStep p humeas hu J hM hdecay hD hD0 hR hDR hB hMB hC hBound herr hHJ hHl,
    fun _ ht ↦ continuedGapStep_eq_real p humeas hM hdecay hD hDi hD0 hR hDR hJ hEq ht,
    continuousOn_continuedGapBank p humeas hu J hM hdecay hD hDi hD0 hR hDR hα hMD' hHolder'
      hB hMB hC hBound herr hHJ hHl, fun upper s _ hi ↦ continuedGapBank_eq J upper hi⟩
  have heq := gapBanksJump_eqOn_of_bank_eqOn (G.eqOn_bank_of_local hH F)
    (show x ∈ Ico 0 H from ⟨hx.1, hx.2.trans_lt hAH⟩)
  have htrue : G.jump x = continuedGapJump p u D J x := by
    simpa [GapContinuation.jump, gapBanksJump, continuedGapJump, hx.1, F] using heq
  have hrec : continuedGapJump p u D J x = continuedGapSameBankTrace p u D J upper x +
      jumpOperator (bankKernel (rho p) (if upper then I else -I)) G.jump x :=
    continuedGapJump_eq_sameBank_add_jumpOperator p u hAR hR
      (fun _ h ↦ G.jump_eq_zero_of_nonpos hG0 h) J upper hx.1 (hx.2.trans hAJ.le) (hx.2.trans hAR.le)
  rw [GapContinuation.sameBankTrace, htrue, hrec, add_sub_cancel_right]

/-- The global jump agrees with the initial analytic square-root germ
throughout the first unit of the cut. -/
theorem GapContinuation.jump_eq_initialJumpPullback {u : ℝ → ℝ} (G : GapContinuation u)
    (p : Parameters) (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) (hEq : SatisfiesGapEquation p u)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : G.jump x = initialJumpPullback p u (Real.sqrt x) := by
  have hDB (t : ℝ) (_ : 0 < t) : ‖densityLaplace (0 : ℝ → ℂ) t‖ ≤ 1 + M := by
    simp [densityLaplace, oneSidedLaplace]
    positivity
  have herr (t : ℝ) (ht : 0 < t) :
      ‖scaledGap u t - densityLaplace (0 : ℝ → ℂ) t‖ ≤ M * Real.exp (-(0 : ℝ) * t) := by
    simpa [densityLaplace, oneSidedLaplace] using norm_scaledGap_le hdecay ht
  have hB : (1 : ℝ) ≤ 1 + M := by linarith
  have hMB : M ≤ 1 + M := by linarith
  let F : GapContinuationAt u 1 := ⟨continuedGapStep p u 0 1, continuedGapBank p u 0 1,
    analyticOnNhd_continuedGapStep p humeas hu 1 hM hdecay continuous_zero (by simp)
      (L := 0) le_rfl (by simp) hB hMB hM hDB herr (by norm_num) (by norm_num),
    fun _ ht ↦ continuedGapStep_eq_real p humeas hM hdecay continuous_zero (by simp) (by simp)
      (L := 0) le_rfl (by simp) le_rfl hEq ht,
    continuousOn_continuedGapBank p humeas hu 1 hM hdecay continuous_zero (by simp) (by simp) (L := 0)
      le_rfl (by simp) (α := 1) (BD := 0) (MD := 0) one_pos (by simp) (by simp) hB hMB hM hDB herr
      (by norm_num) (by norm_num), fun upper s _ hs ↦ continuedGapBank_eq 1 upper hs⟩
  have heq := gapBanksJump_eqOn_of_bank_eqOn (G.eqOn_bank_of_local zero_le_one F) hx
  have hjump : G.jump x = continuedGapJump p u 0 1 x := by
    simpa [GapContinuation.jump, gapBanksJump, continuedGapJump, hx.1, F] using heq
  exact hjump.trans (continuedGapJump_one_eq_initialJumpPullback p u 0 hx.1)

end AmericanPut
