import AmericanPut.Analysis.GapBankCompatibility

/-!
# Same-bank continuation of the initial jump

Both square-root terms use the same continued power transform. The lower
quadrant is rotated so that both bank coordinates have positive imaginary part.
-/

namespace AmericanPut

open Complex Filter Set
open scoped Topology

/-- The open quadrant of a same-bank formula of depth `H`, with the lower
quadrant rotated into the upper half-plane. -/
def sameBankQuadrant (upper : Bool) (H : ℝ) : Set ℂ :=
  {s | 0 < (gapBankArgument upper s).re ∧ (gapBankArgument upper s).re < H ∧ 0 < s.im}

/-- The bank coordinate domain together with both finite edges. -/
def sameBankQuadrantWithTrace (upper : Bool) (H : ℝ) : Set ℂ :=
  {s | 0 ≤ (gapBankArgument upper s).re ∧ (gapBankArgument upper s).re < H ∧ 0 ≤ s.im}

private noncomputable def sameBankPower (u : ℝ → ℝ) (D : ℝ → ℂ) (upper : Bool)
    (k : ℕ) (s : ℂ) : ℂ :=
  if upper then continuedPowerReflectedLowerBank (scaledGap u) D k s
  else continuedPowerUpperBank (scaledGap u) D k s

private noncomputable def sameBankRoot (upper : Bool) (s : ℂ) : ℂ :=
  I * bankSqrt upper (gapBankArgument upper s)

/-- Formula (9), using one bank for every continued power transform in
both square-root terms. -/
noncomputable def continuedGapSameBankFunction (p : Parameters) (u : ℝ → ℝ) (D : ℝ → ℂ)
    (J : ℕ) (upper : Bool) (s : ℂ) : ℂ :=
  (gapRootExpression p u J (fun k ↦ sameBankPower u D upper k s) (-sameBankRoot upper s) -
    gapRootExpression p u J (fun k ↦ sameBankPower u D upper k s) (sameBankRoot upper s)) /
      (2 * (Real.pi : ℂ) * I)

private theorem sameBankRoot_sq (upper : Bool) {s : ℂ} (hs : 0 ≤ s.im) :
    sameBankRoot upper s ^ (2 : ℕ) = -gapBankArgument upper s := by
  rw [sameBankRoot, mul_pow, I_sq, bankSqrt_gapBankArgument_sq upper hs, neg_one_mul]

private theorem continuous_sameBankRoot (upper : Bool) : Continuous (sameBankRoot upper) :=
  continuous_const.mul ((continuous_bankSqrt upper).comp (continuous_gapBankArgument upper))

private theorem sameBankPower_eq (u : ℝ → ℝ) (D : ℝ → ℂ) (upper : Bool) (k : ℕ)
    {s : ℂ} (hs : 0 < s.im) : sameBankPower u D upper k s =
      continuedPowerTransform (scaledGap u) D k (-gapBankArgument upper s) := by
  cases upper
  · simpa [sameBankPower, gapBankArgument] using
      (continuedPowerUpperBank_eq (f := scaledGap u) (D := D) k hs)
  · simpa [sameBankPower, gapBankArgument] using
      (continuedPowerReflectedLowerBank_eq (f := scaledGap u) (D := D) k hs)

/-- The real-axis trace is the same-bank trace used in the jump identity. -/
theorem continuedGapSameBankFunction_real (p : Parameters) (u : ℝ → ℝ) (D : ℝ → ℂ)
    (J : ℕ) (upper : Bool) {x : ℝ} (hx : 0 ≤ x) :
    continuedGapSameBankFunction p u D J upper (gapBankArgument upper (x : ℂ)) =
      continuedGapSameBankTrace p u D J upper x := by
  cases upper <;> simp [continuedGapSameBankFunction, continuedGapSameBankTrace, sameBankPower,
    sameBankRoot, gapBankArgument, bankSqrt_ofReal_nonneg _ hx]

private theorem analyticAt_sameBankRoot (upper : Bool) {s : ℂ}
    (hs : 0 < (gapBankArgument upper s).re) (hi : 0 < s.im) :
    AnalyticAt ℂ (sameBankRoot upper) s := by
  have harg : AnalyticAt ℂ (gapBankArgument upper) s := by
    cases upper <;> unfold gapBankArgument <;> simp <;> fun_prop
  have ha := (analyticAt_complexSqrt (Or.inl hs : gapBankArgument upper s ∈ slitPlane)).comp harg
  have hh : AnalyticAt ℂ (fun t : ℂ ↦ I * Complex.sqrt (gapBankArgument upper t)) s :=
    analyticAt_const.mul ha
  apply hh.congr
  filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_im).mem_nhds
    (show s ∈ {t : ℂ | 0 < t.im} from hi)] with t ht
  exact (congrArg (I * ·) (bankSqrt_gapBankArgument_eq upper ht)).symm

private theorem sameBankRootExpression_analyticAt {p : Parameters} {u : ℝ → ℝ} {J : ℕ}
    {s : ℂ} {r : ℂ → ℂ} {P : ℕ → ℂ → ℂ}
    (hr : AnalyticAt ℂ r s) (hr₁ : r s ≠ -1) (hrJ : -(J : ℝ) < ((r s) ^ (2 : ℕ)).re)
    (hP : ∀ j ∈ Finset.Icc 2 J, AnalyticAt ℂ (P (j - 1)) s)
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    AnalyticAt ℂ (fun t ↦ gapRootExpression p u J (fun k ↦ P k t) (r t)) s := by
  have hElem := (analyticOnNhd_continuedElementaryTransform p _ hr₁).comp hr
  have hRem := (analyticOnNhd_continuedGapRemainder J (rho p) hu hM hdecay _ hrJ).comp hr
  have hSum : AnalyticAt ℂ (fun t ↦ ∑ j ∈ Finset.Icc 2 J,
      gapTaylorWeight ((rho p : ℂ) + r t) j * P (j - 1) t) s := by
    apply Finset.analyticAt_fun_sum
    intro j hj
    have hWeight : AnalyticAt ℂ (fun z : ℂ ↦ gapTaylorWeight ((rho p : ℂ) + z) j) (r s) := by
      unfold gapTaylorWeight
      fun_prop
    exact (hWeight.comp hr).mul (hP j hj)
  exact (hElem.add hSum).add hRem

private theorem sameBankRootExpression_continuousOn {p : Parameters} {u : ℝ → ℝ} {J : ℕ}
    {S : Set ℂ} {r : ℂ → ℂ} {P : ℕ → ℂ → ℂ}
    (hr : Continuous r) (hr₁ : ∀ s ∈ S, r s ≠ -1)
    (hrJ : ∀ s ∈ S, -(J : ℝ) < ((r s) ^ (2 : ℕ)).re)
    (hP : ∀ j ∈ Finset.Icc 2 J, ContinuousOn (P (j - 1)) S)
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    ContinuousOn (fun t ↦ gapRootExpression p u J (fun k ↦ P k t) (r t)) S := by
  have hElem : ContinuousOn (continuedElementaryTransform p ∘ r) S := by
    intro s hs
    exact ((analyticOnNhd_continuedElementaryTransform p _ (hr₁ s hs)).continuousAt.comp
      hr.continuousAt).continuousWithinAt
  have hRem : ContinuousOn (continuedGapRemainder u J (rho p) ∘ r) S := by
    intro s hs
    exact ((analyticOnNhd_continuedGapRemainder J (rho p) hu hM hdecay _ (hrJ s hs)).continuousAt.comp
      hr.continuousAt).continuousWithinAt
  have hSum : ContinuousOn (fun t ↦ ∑ j ∈ Finset.Icc 2 J,
      gapTaylorWeight ((rho p : ℂ) + r t) j * P (j - 1) t) S := by
    apply continuousOn_finsetSum
    intro j hj
    have hWeight : Continuous (fun z : ℂ ↦ gapTaylorWeight ((rho p : ℂ) + z) j) := by
      unfold gapTaylorWeight
      fun_prop
    exact (hWeight.comp hr).continuousOn.mul (hP j hj)
  exact (hElem.add hSum).add hRem

set_option maxHeartbeats 1800000 in
/-- The expression on one bank is holomorphic inside its quadrant and
continuous up to the finite real and imaginary edges. -/
theorem continuedGapSameBankFunction_analytic_continuous (p : Parameters)
    {u : ℝ → ℝ} {D : ℝ → ℂ} (humeas : Measurable u) (hu : ContinuousOn u (Ici 0))
    {M L B C l H α BD MD : ℝ} (J : ℕ) (upper : Bool)
    (hM : 0 ≤ M) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hD : Continuous D) (hDi : MeasureTheory.Integrable D)
    (hD0 : ∀ x ≤ 0, D x = 0) (hL : 0 ≤ L) (hDL : ∀ x ≥ L, D x = 0)
    (hα : 0 < α) (hMD : ∀ x, ‖D x‖ ≤ MD) (hBD : ∀ x y, ‖D x - D y‖ ≤ BD * |x - y| ^ α)
    (hB : 1 ≤ B) (hMB : M ≤ B) (hC : 0 ≤ C) (hDB : ∀ t > 0, ‖densityLaplace D t‖ ≤ B)
    (herr : ∀ t > 0, ‖scaledGap u t - densityLaplace D t‖ ≤ C * Real.exp (-l * t))
    (hHJ : H ≤ J) (hHl : H ≤ l + 1) :
    AnalyticOnNhd ℂ (continuedGapSameBankFunction p u D J upper) (sameBankQuadrant upper H) ∧
      ContinuousOn (continuedGapSameBankFunction p u D J upper) (sameBankQuadrantWithTrace upper H) := by
  let S := sameBankQuadrantWithTrace upper H
  let r := sameBankRoot upper
  let P := sameBankPower u D upper
  have hF : Measurable (scaledGap u) := by unfold scaledGap; fun_prop
  have hr₀ (s : ℂ) (hs : s ∈ S) : (r s) ^ (2 : ℕ) = -gapBankArgument upper s :=
    sameBankRoot_sq upper hs.2.2
  have hr₁ (s : ℂ) (hs : s ∈ S) : r s ≠ -1 ∧ -(r s) ≠ -1 := by
    have hel : ∀ z : ℂ, z ^ (2 : ℕ) = -gapBankArgument upper s → z ≠ -1 := by
      intro z he hz
      rw [hz] at he
      have hh := congrArg Complex.re he
      simp at hh
      linarith [hs.1]
    exact ⟨hel _ (hr₀ s hs), hel _ (by rw [neg_sq, hr₀ s hs])⟩
  have hrJ (s : ℂ) (hs : s ∈ S) : -(J : ℝ) < ((r s) ^ (2 : ℕ)).re := by
    rw [hr₀ s hs, neg_re]
    linarith [hs.2.1]
  have hPower (j : ℕ) (hj : j ∈ Finset.Icc 2 J) :
      AnalyticOnNhd ℂ (P (j - 1)) (sameBankQuadrant upper H) ∧ ContinuousOn (P (j - 1)) S := by
    have hj1 : 1 ≤ j - 1 := by have h := (Finset.mem_Icc.mp hj).1; omega
    have hj1' : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast hj1
    have hErr := analyticOnNhd_laplacePowerError_density hF hD hL hDL hB hC
      (fun t ht ↦ (norm_scaledGap_le hdecay ht).trans hMB) hDB herr (j - 1)
    have hBanks := continuousOn_continuedPowerBanks hD hDi hD0 hL hDL hα hMD hBD (j - 1) hErr
    have hRe (s : ℂ) (hs : s ∈ S) : -l < (-gapBankArgument upper s + (↑(j - 1) : ℂ)).re := by
      rw [add_re, neg_re, natCast_re]
      linarith [hs.2.1]
    constructor
    · intro s hs
      have hs' : s ∈ S := ⟨hs.1.le, hs.2.1, hs.2.2.le⟩
      have hslit : -gapBankArgument upper s + (↑(j - 1) : ℂ) ∈ slitPlane := by
        apply Or.inr
        cases upper
        · simpa [gapBankArgument] using hs.2.2.ne'
        · simpa [gapBankArgument] using hs.2.2.ne'
      have hPow : AnalyticAt ℂ (continuedPowerTransform (scaledGap u) D (j - 1))
          (-gapBankArgument upper s) :=
        analyticOnNhd_continuedPowerTransform hD hD0 hL hDL (j - 1) hErr
          (-gapBankArgument upper s) ⟨hRe s hs', hslit⟩
      have ha : AnalyticAt ℂ (fun z ↦ -gapBankArgument upper z) s := by
        cases upper <;> simp [gapBankArgument] <;> fun_prop
      have hPC : AnalyticAt ℂ (fun z ↦ continuedPowerTransform (scaledGap u) D (j - 1)
          (-gapBankArgument upper z)) s :=
        AnalyticAt.fun_comp (g := continuedPowerTransform (scaledGap u) D (j - 1))
          (f := fun z : ℂ ↦ -gapBankArgument upper z) (x := s) hPow ha
      apply hPC.congr
      have hi : s ∈ {t : ℂ | 0 < t.im} := hs.2.2
      filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_im).mem_nhds hi]
        with z hz
      exact (sameBankPower_eq u D upper (j - 1) hz).symm
    · cases upper
      · exact hBanks.1.mono (fun s hs ↦ ⟨hs.2.2, by simpa [gapBankArgument] using hRe s hs⟩)
      · exact hBanks.2.mono (fun s hs ↦ ⟨hs.2.2, by simpa [gapBankArgument] using hRe s hs⟩)
  constructor
  · intro s hs
    have hs' : s ∈ S := ⟨hs.1.le, hs.2.1, hs.2.2.le⟩
    have ha := analyticAt_sameBankRoot upper hs.1 hs.2.2
    have hP (j : ℕ) (hj : j ∈ Finset.Icc 2 J) := (hPower j hj).1 s hs
    have hpos := sameBankRootExpression_analyticAt (p := p) ha (hr₁ s hs').1 (hrJ s hs') hP hu hM hdecay
    have hneg := sameBankRootExpression_analyticAt (p := p) ha.neg (hr₁ s hs').2
      (by simpa only [Pi.neg_apply, neg_sq] using hrJ s hs') hP hu hM hdecay
    exact (hneg.sub hpos).div_const
  · have hc := continuous_sameBankRoot upper
    have hP (j : ℕ) (hj : j ∈ Finset.Icc 2 J) := (hPower j hj).2
    have hpos := sameBankRootExpression_continuousOn (p := p) hc (fun s hs ↦ (hr₁ s hs).1)
      hrJ hP hu hM hdecay
    have hneg := sameBankRootExpression_continuousOn (p := p) hc.neg (fun s hs ↦ (hr₁ s hs).2)
      (fun s hs ↦ by simpa only [Pi.neg_apply, neg_sq] using hrJ s hs) hP hu hM hdecay
    exact (hneg.sub hpos).div_const _

private theorem gapRootExpression_eq_initialGapInRoot (p : Parameters) {u : ℝ → ℝ}
    (humeas : Measurable u) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) {z : ℂ}
    (hdepth : -(1 : ℝ) < (z ^ (2 : ℕ)).re) (ha : (rho p : ℂ) + z ≠ 0)
    {J : ℕ} (hJ : 1 ≤ J) :
    gapRootExpression p u J (fun k ↦ gapTransform u (k + 1) (z ^ 2)) z = initialGapInRoot p u z := by
  induction J, hJ using Nat.le_induction with
  | base => simp [gapRootExpression, initialGapInRoot]
  | succ J hJ ih =>
    have hJ₁ : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have hstep := continuedGapRemainder_sub_succ hJ humeas hM hdecay (by linarith [hdepth, hJ₁]) ha
    have hs : Finset.Icc 2 (J + 1) = insert (J + 1) (Finset.Icc 2 J) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : J + 1 ∉ Finset.Icc 2 J := by simp
    unfold gapRootExpression at ih ⊢
    simp only [hs, Finset.sum_insert hnot, show J + 1 - 1 + 1 = J + 1 by omega]
    linear_combination ih - hstep

/-- Either same-bank formula reproduces the depth-one square-root germ
where the higher transformed powers converge absolutely. -/
theorem continuedGapSameBankFunction_eq_initial (p : Parameters) {u : ℝ → ℝ}
    {D : ℝ → ℂ} (humeas : Measurable u) {M L : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hD : Continuous D) (hDi : MeasureTheory.Integrable D) (hD0 : ∀ x ≤ 0, D x = 0)
    (hL : 0 ≤ L) (hDL : ∀ x ≥ L, D x = 0) {J : ℕ} (hJ : 1 ≤ J) (upper : Bool) :
    EqOn (continuedGapSameBankFunction p u D J upper)
      (fun s ↦ initialJumpPullback p u (Complex.sqrt (gapBankArgument upper s)))
      (sameBankQuadrant upper 1) := by
  intro s hs
  let w := gapBankArgument upper s
  let z := sameBankRoot upper s
  have hF : Measurable (scaledGap u) := by unfold scaledGap; fun_prop
  have hz : z = I * Complex.sqrt w := by
    cases upper
    · exact congrArg (I * ·) (bankSqrt_false_eq (s := -s) (by simpa using hs.2.2))
    · exact congrArg (I * ·) (bankSqrt_true_eq hs.2.2.le)
  have hz₂ : z ^ (2 : ℕ) = -w := sameBankRoot_sq upper hs.2.2.le
  have hi : w.im ≠ 0 := by
    cases upper
    · simpa [w, gapBankArgument] using hs.2.2.ne'
    · exact hs.2.2.ne'
  have hp (k : ℕ) (hk : 1 ≤ k) : sameBankPower u D upper k s = gapTransform u (k + 1) (-w) := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hs' : 0 < (-w + (k : ℂ)).re := by
      rw [add_re, neg_re, natCast_re]
      have hw : w.re < 1 := hs.2.1
      linarith
    rw [sameBankPower_eq u D upper k hs.2.2, continuedPowerTransform_eq hF hD hDi hD0 hL hDL
      (fun t ht ↦ norm_scaledGap_le hdecay ht) k hs']
    exact (gapTransform_eq_shiftedLaplacePower u k (-w)).symm
  have hroot {v : ℂ} (hv : v ^ (2 : ℕ) = -w) :
      gapRootExpression p u J (fun k ↦ sameBankPower u D upper k s) v = initialGapInRoot p u v := by
    have ha : (rho p : ℂ) + v ≠ 0 := by
      intro ha
      have hv' : v = -(rho p : ℂ) := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
      apply hi
      have hh := congrArg Complex.im (show (-(rho p : ℂ)) ^ (2 : ℕ) = -w by rwa [← hv'])
      simpa only [neg_pow, even_two.neg_pow, ← ofReal_pow, ofReal_im, neg_im, zero_eq_neg] using hh
    have hd : -(1 : ℝ) < (v ^ (2 : ℕ)).re := by
      rw [hv, neg_re]
      have hw : w.re < 1 := hs.2.1
      linarith
    rw [← gapRootExpression_eq_initialGapInRoot p humeas hM hdecay hd ha hJ]
    unfold gapRootExpression
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    simp only [hp (j - 1) (by have hj' := (Finset.mem_Icc.mp hj).1; omega), hv]
  have hneg : (-z) ^ (2 : ℕ) = -w := by rwa [neg_sq]
  change (gapRootExpression p u J (fun k ↦ sameBankPower u D upper k s) (-z) -
    gapRootExpression p u J (fun k ↦ sameBankPower u D upper k s) z) / _ = _
  rw [hroot hneg, hroot hz₂]
  simp only [initialJumpPullback, hz, neg_mul, w]

/-- The bounded-width open bank quadrants are open. -/
theorem isOpen_sameBankQuadrant (upper : Bool) (H : ℝ) : IsOpen (sameBankQuadrant upper H) := by
  have h : Continuous (fun z ↦ (gapBankArgument upper z).re) :=
    continuous_re.comp (continuous_gapBankArgument upper)
  change IsOpen ({z : ℂ | 0 < (gapBankArgument upper z).re} ∩
    ({z : ℂ | (gapBankArgument upper z).re < H} ∩ {z : ℂ | 0 < z.im}))
  exact (isOpen_lt continuous_const h).inter
    ((isOpen_lt h continuous_const).inter (isOpen_lt continuous_const continuous_im))

private theorem isPreconnected_sameBankQuadrant (upper : Bool) (H : ℝ) :
    IsPreconnected (sameBankQuadrant upper H) := by
  let A : ℂ →ₗ[ℝ] ℂ := if upper then LinearMap.id else -LinearMap.id
  have hA (s : ℂ) : A s = gapBankArgument upper s := by
    cases upper <;> simp [A, gapBankArgument]
  have hv := (convex_halfSpace_re_gt (0 : ℝ)).inter (convex_halfSpace_re_lt H)
  have he : sameBankQuadrant upper H =
      (A ⁻¹' ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < H})) ∩ {z | 0 < z.im} := by
    ext s
    simp only [sameBankQuadrant, mem_ofPred_eq, mem_inter_iff, mem_preimage, hA, and_assoc]
  rw [he]
  exact ((hv.linear_preimage A).inter (convex_halfSpace_im_gt 0)).isPreconnected

private noncomputable def sameBankInteriorDirection (upper : Bool) : ℂ :=
  if upper then 1 + I else -1 + I

private theorem sameBankInterior_path_arg (upper : Bool) (s : ℂ) (y : ℝ) :
    (gapBankArgument upper (s + (y : ℂ) * sameBankInteriorDirection upper)).re =
      (gapBankArgument upper s).re + y := by
  cases upper <;> simp [sameBankInteriorDirection, gapBankArgument, mul_re, neg_re]
  ring

private theorem sameBankInterior_path_im (upper : Bool) (s : ℂ) (y : ℝ) :
    (s + (y : ℂ) * sameBankInteriorDirection upper).im = s.im + y := by
  cases upper <;> simp [sameBankInteriorDirection, mul_im, neg_im]

private theorem sameBankQuadrantWithTrace_subset_closure (upper : Bool) (H : ℝ) :
    sameBankQuadrantWithTrace upper H ⊆ closure (sameBankQuadrant upper H) := by
  intro s hs
  let γ (y : ℝ) := s + (y : ℂ) * sameBankInteriorDirection upper
  have hc : Continuous γ := by dsimp [γ]; fun_prop
  have ht : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 s) := by
    simpa only [γ, ofReal_zero, zero_mul, add_zero] using
      (hc.continuousAt.tendsto (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have he : 0 < H - (gapBankArgument upper s).re := sub_pos.mpr hs.2.1
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he)] with y hy hy'
  change 0 < (gapBankArgument upper (γ y)).re ∧ (gapBankArgument upper (γ y)).re < H ∧ 0 < (γ y).im
  rw [sameBankInterior_path_arg, sameBankInterior_path_im]
  exact ⟨add_pos_of_nonneg_of_pos hs.1 hy,
    by linarith [show y < H - (gapBankArgument upper s).re from hy'],
    add_pos_of_nonneg_of_pos hs.2.2 hy⟩

/-- Two local analytic formulas with a common initial germ agree throughout
their shared quadrant, including its continuous edges. -/
theorem sameBank_eqOn_of_common_germ {U V G : ℂ → ℂ} (upper : Bool) {H r : ℝ}
    (hH : 0 < H) (hr : 0 < r)
    (hU : AnalyticOnNhd ℂ U (sameBankQuadrant upper H))
    (hV : AnalyticOnNhd ℂ V (sameBankQuadrant upper H))
    (hUc : ContinuousOn U (sameBankQuadrantWithTrace upper H))
    (hVc : ContinuousOn V (sameBankQuadrantWithTrace upper H))
    (hUg : EqOn U G (sameBankQuadrant upper r))
    (hVg : EqOn V G (sameBankQuadrant upper r)) :
    EqOn U V (sameBankQuadrantWithTrace upper H) := by
  let b := min H r / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbH : b < H := by dsimp [b]; linarith [min_le_left H r]
  have hbr : b < r := by dsimp [b]; linarith [min_le_right H r]
  let s := (b : ℂ) * sameBankInteriorDirection upper
  have hsr : (gapBankArgument upper s).re = b := by
    have hzero : gapBankArgument upper 0 = 0 := by cases upper <;> simp [gapBankArgument]
    simpa only [zero_add, hzero, zero_re] using sameBankInterior_path_arg upper 0 b
  have hsi : s.im = b := by
    simpa only [zero_add, zero_im] using sameBankInterior_path_im upper 0 b
  have hsH : s ∈ sameBankQuadrant upper H :=
    ⟨by rwa [hsr], by rwa [hsr], by rwa [hsi]⟩
  have hsr' : s ∈ sameBankQuadrant upper r :=
    ⟨by rwa [hsr], by rwa [hsr], by rwa [hsi]⟩
  have heq : U =ᶠ[𝓝 s] V := by
    filter_upwards [(isOpen_sameBankQuadrant upper r).mem_nhds hsr'] with z hz
    exact (hUg hz).trans (hVg hz).symm
  have he := hU.eqOn_of_preconnected_of_eventuallyEq hV
    (isPreconnected_sameBankQuadrant upper H) hsH heq
  exact he.of_subset_closure hUc hVc (fun z hz ↦ ⟨hz.1.le, hz.2.1, hz.2.2.le⟩)
    (sameBankQuadrantWithTrace_subset_closure upper H)

end AmericanPut
