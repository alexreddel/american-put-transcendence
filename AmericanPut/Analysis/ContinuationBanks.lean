import AmericanPut.Analysis.ContinuationStep
import AmericanPut.Analysis.InitialTraces
import AmericanPut.Analysis.BankKernel

/-!
# Banks of a Taylor continuation step

The continuous principal-root branches and shifted Cauchy banks give
continuous representatives for both sides of a finite Taylor continuation.
-/

namespace AmericanPut

open Complex Set

/-- The argument of the slit transform when the lower bank is rotated. -/
def gapBankArgument (upper : Bool) (s : ℂ) : ℂ := if upper then s else -s

theorem continuous_gapBankArgument (upper : Bool) : Continuous (gapBankArgument upper) := by
  cases upper <;> unfold gapBankArgument <;> simp <;> fun_prop

@[simp] theorem gapBankArgument_involutive (upper : Bool) (s : ℂ) :
    gapBankArgument upper (gapBankArgument upper s) = s := by
  cases upper <;> simp [gapBankArgument]

/-- Both bank coordinates use the upper closed half-plane. -/
def gapBankStrip (upper : Bool) (A : ℝ) : Set ℂ :=
  {s | 0 ≤ s.im ∧ -A < (gapBankArgument upper s).re}

private theorem bankSqrt_false_sq {s : ℂ} (hs : s.im ≤ 0) : bankSqrt false s ^ (2 : ℕ) = s := by
  rcases lt_or_eq_of_le hs with h | h
  · rw [bankSqrt_false_eq h, complexSqrt_sq]
  · have hc : (starRingEnd ℂ) s = s := by
      apply Complex.ext <;> simp [h]
    have hconj : bankSqrt false s = (starRingEnd ℂ) (bankSqrt true s) := by
      unfold bankSqrt
      simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
      apply Complex.ext <;> simp
    rw [hconj, ← map_pow, bankSqrt_true_eq (by simp [h]), complexSqrt_sq, hc]

theorem bankSqrt_gapBankArgument_sq (upper : Bool) {s : ℂ} (hs : 0 ≤ s.im) :
    bankSqrt upper (gapBankArgument upper s) ^ (2 : ℕ) = gapBankArgument upper s := by
  cases upper
  · exact bankSqrt_false_sq (by change (-s).im ≤ 0; simp [hs])
  · exact (congrArg (fun z : ℂ ↦ z ^ (2 : ℕ)) (bankSqrt_true_eq hs)).trans (complexSqrt_sq s)

theorem bankSqrt_gapBankArgument_eq (upper : Bool) {s : ℂ} (hs : 0 < s.im) :
    bankSqrt upper (gapBankArgument upper s) = Complex.sqrt (gapBankArgument upper s) := by
  cases upper
  · exact bankSqrt_false_eq (by simpa [gapBankArgument] using hs)
  · exact bankSqrt_true_eq hs.le

theorem bankSqrt_ne_neg_one (upper : Bool) (s : ℂ) : bankSqrt upper s ≠ -1 := by
  have h := bankSqrt_re_nonneg upper s
  intro he
  rw [he] at h
  norm_num at h

/-- Continuous upper and rotated lower representatives of the Taylor continuation. -/
noncomputable def continuedGapBank (p : Parameters) (u : ℝ → ℝ) (D : ℝ → ℂ)
    (J : ℕ) (upper : Bool) (s : ℂ) : ℂ :=
  let z := bankSqrt upper (gapBankArgument upper s)
  let powBank := if upper then continuedPowerUpperBank else continuedPowerReflectedLowerBank
  continuedElementaryTransform p z +
    (∑ j ∈ Finset.Icc 2 J, gapTaylorWeight ((rho p : ℂ) + z) j *
      powBank (scaledGap u) D (j - 1) s) +
    continuedGapRemainder u J (rho p) z

theorem continuedGapBank_eq {p : Parameters} {u : ℝ → ℝ} {D : ℝ → ℂ} (J : ℕ) (upper : Bool)
    {s : ℂ} (hs : 0 < s.im) :
    continuedGapBank p u D J upper s = continuedGapStep p u D J (gapBankArgument upper s) := by
  simp only [continuedGapBank, continuedGapStep, bankSqrt_gapBankArgument_eq upper hs]
  cases upper <;> simp [gapBankArgument, continuedPowerReflectedLowerBank_eq _ hs,
    continuedPowerUpperBank_eq _ hs]

set_option maxHeartbeats 800000 in
theorem continuousOn_continuedGapBank (p : Parameters) {u : ℝ → ℝ} {D : ℝ → ℂ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M L B C l A α BD MD : ℝ} (J : ℕ)
    (hM : 0 ≤ M) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hD : Continuous D) (hDi : MeasureTheory.Integrable D)
    (hD0 : ∀ x ≤ 0, D x = 0) (hL : 0 ≤ L) (hDL : ∀ x ≥ L, D x = 0)
    (hα : 0 < α) (hMD : ∀ x, ‖D x‖ ≤ MD) (hBD : ∀ x y, ‖D x - D y‖ ≤ BD * |x - y| ^ α)
    (hB : 1 ≤ B) (hMB : M ≤ B) (hC : 0 ≤ C) (hDB : ∀ t > 0, ‖densityLaplace D t‖ ≤ B)
    (herr : ∀ t > 0, ‖scaledGap u t - densityLaplace D t‖ ≤ C * Real.exp (-l * t))
    (hAJ : A ≤ J) (hAl : A ≤ l + 1) (upper : Bool) :
    ContinuousOn (continuedGapBank p u D J upper) (gapBankStrip upper A) := by
  let U := gapBankStrip upper A
  let z := bankSqrt upper ∘ gapBankArgument upper
  have hZ : Continuous z := (continuous_bankSqrt upper).comp (continuous_gapBankArgument upper)
  have hElem : ContinuousOn (continuedElementaryTransform p ∘ z) U := by
    intro s hs
    have hne : z s ≠ -1 := bankSqrt_ne_neg_one upper (gapBankArgument upper s)
    have ha := analyticOnNhd_continuedElementaryTransform p (z s) hne
    exact (ha.continuousAt.comp (hZ.continuousAt (x := s))).continuousWithinAt
  have hRem : ContinuousOn (continuedGapRemainder u J (rho p) ∘ z) U := by
    intro s hs
    have hsq : -(J : ℝ) < (z s ^ (2 : ℕ)).re := by
      change -(J : ℝ) < (bankSqrt upper (gapBankArgument upper s) ^ (2 : ℕ)).re
      rw [bankSqrt_gapBankArgument_sq upper hs.1]
      exact (neg_le_neg hAJ).trans_lt hs.2
    have ha := analyticOnNhd_continuedGapRemainder J (rho p) hu hM hdecay (z s) hsq
    exact (ha.continuousAt.comp (hZ.continuousAt (x := s))).continuousWithinAt
  have hF : Measurable (scaledGap u) := by unfold scaledGap; fun_prop
  have hPow (j : ℕ) (hj : j ∈ Finset.Icc 2 J) :
      ContinuousOn ((if upper then continuedPowerUpperBank else continuedPowerReflectedLowerBank)
        (scaledGap u) D (j - 1)) U := by
    have hj1 : 1 ≤ j - 1 := by have h := (Finset.mem_Icc.mp hj).1; omega
    have hj1' : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast hj1
    have hErr := analyticOnNhd_laplacePowerError_density hF hD hL hDL hB hC
      (fun t ht ↦ (norm_scaledGap_le hdecay ht).trans hMB) hDB herr (j - 1)
    have hBanks := continuousOn_continuedPowerBanks hD hDi hD0 hL hDL hα hMD hBD (j - 1) hErr
    have hRe (s : ℂ) (hs : s ∈ U) : -l < (gapBankArgument upper s + (↑(j - 1) : ℂ)).re := by
      rw [add_re, natCast_re]
      linarith [show -A < (gapBankArgument upper s).re from hs.2]
    cases upper
    · exact hBanks.2.mono (fun s hs ↦ ⟨hs.1, hRe s hs⟩)
    · exact hBanks.1.mono (fun s hs ↦ ⟨hs.1, hRe s hs⟩)
  have hSum : ContinuousOn (fun s : ℂ ↦ ∑ j ∈ Finset.Icc 2 J,
      gapTaylorWeight ((rho p : ℂ) + z s) j *
        (if upper then continuedPowerUpperBank else continuedPowerReflectedLowerBank)
          (scaledGap u) D (j - 1) s) U := by
    apply continuousOn_finsetSum
    intro j hj
    have hW : Continuous (fun s : ℂ ↦ gapTaylorWeight ((rho p : ℂ) + z s) j) := by
      unfold gapTaylorWeight
      fun_prop
    exact hW.continuousOn.mul (hPow j hj)
  exact (hElem.add hSum).add hRem

/-- The root expression in (5) when the higher-power values have already
been fixed at a point of the cut. -/
noncomputable def gapRootExpression (p : Parameters) (u : ℝ → ℝ) (J : ℕ)
    (powers : ℕ → ℂ) (z : ℂ) : ℂ :=
  continuedElementaryTransform p z +
    (∑ j ∈ Finset.Icc 2 J, gapTaylorWeight ((rho p : ℂ) + z) j * powers (j - 1)) +
    continuedGapRemainder u J (rho p) z

/-- Both root values use the same power bank, as in the two traces of (9).
`upper` describes the trace in the cut-depth variable `w = -s`. -/
noncomputable def continuedGapSameBankTrace (p : Parameters) (u : ℝ → ℝ) (D : ℝ → ℂ)
    (J : ℕ) (upper : Bool) (x : ℝ) : ℂ :=
  let z := I * (Real.sqrt x : ℂ)
  let powers k := if upper then continuedPowerReflectedLowerBank (scaledGap u) D k (x : ℂ)
    else continuedPowerUpperBank (scaledGap u) D k (-(x : ℂ))
  (gapRootExpression p u J powers (-z) - gapRootExpression p u J powers z) / (2 * (Real.pi : ℂ) * I)

/-- The true density takes the difference across the two banks in `s`. -/
noncomputable def continuedGapJump (p : Parameters) (u : ℝ → ℝ) (D : ℝ → ℂ)
    (J : ℕ) (x : ℝ) : ℂ :=
  (continuedGapBank p u D J false (x : ℂ) - continuedGapBank p u D J true (-(x : ℂ))) /
    (2 * (Real.pi : ℂ) * I)

private theorem gapRootExpression_sub_of_powerJump (p : Parameters) (u : ℝ → ℝ) (J : ℕ)
    {P Q : ℕ → ℂ} {D : ℝ → ℂ} {x : ℝ} (z : ℂ)
    (hP : ∀ k, P k - Q k = (2 * (Real.pi : ℂ) * I) * rayConvolutionPower D k (x - k)) :
    gapRootExpression p u J P z - gapRootExpression p u J Q z =
      (2 * (Real.pi : ℂ) * I) * ∑ j ∈ Finset.Icc 2 J,
        gapTaylorWeight ((rho p : ℂ) + z) j * rayConvolutionPower D (j - 1) (x - (j - 1 : ℕ)) := by
  unfold gapRootExpression
  rw [show ∀ a b c d : ℂ, (a + b + d) - (a + c + d) = b - c by intros; ring]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_sub, hP (j - 1)]
  ring

/-- Replacing the opposite power banks by a common bank changes the jump
by the delayed convolutions with the corresponding kernel, as in (10). -/
theorem continuedGapJump_eq_sameBank_add (p : Parameters) (u : ℝ → ℝ) (D : ℝ → ℂ)
    (J : ℕ) (upper : Bool) {x : ℝ} (hx : 0 ≤ x) :
    continuedGapJump p u D J x = continuedGapSameBankTrace p u D J upper x +
      ∑ j ∈ Finset.Icc 2 J, bankKernel (rho p) (if upper then I else -I) (j - 1) x *
        rayConvolutionPower D (j - 1) (x - (j - 1 : ℕ)) := by
  let z := I * (Real.sqrt x : ℂ)
  let P k := continuedPowerReflectedLowerBank (scaledGap u) D k (x : ℂ)
  let Q k := continuedPowerUpperBank (scaledGap u) D k (-(x : ℂ))
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  have hc : c ≠ 0 := by
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hp) I_ne_zero
  have hp (k : ℕ) : P k - Q k = c * rayConvolutionPower D k (x - k) :=
    continuedPowerBanks_sub_eq_jump (scaledGap u) D k x
  have hl : continuedGapBank p u D J false (x : ℂ) = gapRootExpression p u J P (-z) := by
    have hs : bankSqrt false (gapBankArgument false (x : ℂ)) = -z := by
      change bankSqrt false (-(x : ℂ)) = -z
      rw [bankSqrt_neg_real false hx]
      dsimp [z]
      simp [mul_comm]
    simp [continuedGapBank, gapRootExpression, hs, P]
  have hu : continuedGapBank p u D J true (-(x : ℂ)) = gapRootExpression p u J Q z := by
    have hs : bankSqrt true (gapBankArgument true (-(x : ℂ))) = z := by
      change bankSqrt true (-(x : ℂ)) = z
      rw [bankSqrt_neg_real true hx]
      dsimp [z]
      simp [mul_comm]
    simp [continuedGapBank, gapRootExpression, hs, Q]
  have hk (j : ℕ) (hj : j ∈ Finset.Icc 2 J) (b : Bool) :
      bankKernel (rho p) (if b then I else -I) (j - 1) x =
        gapTaylorWeight ((rho p : ℂ) + if b then z else -z) j := by
    have hj2 := (Finset.mem_Icc.mp hj).1
    have hj0 : j - 1 ≠ 0 := by omega
    have hj1 : j - 1 + 1 = j := by omega
    cases b <;> simp [bankKernel, hj0, hj1, z]
  unfold continuedGapJump
  rw [hl, hu]
  simp only [continuedGapSameBankTrace]
  change (gapRootExpression p u J P (-z) - gapRootExpression p u J Q z) / c = _
  cases upper
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := gapRootExpression_sub_of_powerJump p u J (-z) hp
    have hsum : (∑ j ∈ Finset.Icc 2 J, bankKernel (rho p) (-I) (j - 1) x *
        rayConvolutionPower D (j - 1) (x - (j - 1 : ℕ))) =
        ∑ j ∈ Finset.Icc 2 J, gapTaylorWeight ((rho p : ℂ) + -z) j *
          rayConvolutionPower D (j - 1) (x - (j - 1 : ℕ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [show bankKernel (rho p) (-I) (j - 1) x = _ from hk j hj false]
      rfl
    rw [hsum]
    have hd : (gapRootExpression p u J P (-z) - gapRootExpression p u J Q (-z)) / c =
        ∑ j ∈ Finset.Icc 2 J, gapTaylorWeight ((rho p : ℂ) + -z) j *
          rayConvolutionPower D (j - 1) (x - (j - 1 : ℕ)) :=
      (div_eq_iff hc).2 (by rw [h]; ring)
    change _ = (gapRootExpression p u J Q (-z) - gapRootExpression p u J Q z) / c + _
    rw [← hd]
    ring
  · simp only [↓reduceIte]
    have h := gapRootExpression_sub_of_powerJump p u J z hp
    have hsum : (∑ j ∈ Finset.Icc 2 J, bankKernel (rho p) I (j - 1) x *
        rayConvolutionPower D (j - 1) (x - (j - 1 : ℕ))) =
        ∑ j ∈ Finset.Icc 2 J, gapTaylorWeight ((rho p : ℂ) + z) j *
          rayConvolutionPower D (j - 1) (x - (j - 1 : ℕ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [show bankKernel (rho p) I (j - 1) x = _ from hk j hj true]
      rfl
    rw [hsum]
    have hd : (gapRootExpression p u J P z - gapRootExpression p u J Q z) / c =
        ∑ j ∈ Finset.Icc 2 J, gapTaylorWeight ((rho p : ℂ) + z) j *
          rayConvolutionPower D (j - 1) (x - (j - 1 : ℕ)) :=
      (div_eq_iff hc).2 (by rw [h]; ring)
    change _ = (gapRootExpression p u J P (-z) - gapRootExpression p u J P z) / c + _
    rw [← hd]
    ring

end AmericanPut
