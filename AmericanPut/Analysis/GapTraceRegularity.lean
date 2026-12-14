import AmericanPut.Analysis.ContinuationBanks
import AmericanPut.Analysis.PowerTraceRegularity

/-! # Hölder regularity of the continued gap traces -/

namespace AmericanPut

open Complex MeasureTheory Set

private def LocalHolderBound (A α : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) A, ∀ y ∈ Icc (0 : ℝ) A, |x - y| ≤ 1 →
    ‖f x - f y‖ ≤ C * |x - y| ^ α

private theorem LocalHolderBound.add {A α : ℝ} {f g : ℝ → ℂ}
    (hf : LocalHolderBound A α f) (hg : LocalHolderBound A α g) :
    LocalHolderBound A α (fun x ↦ f x + g x) := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨G, hG, hG'⟩ := hg
  refine ⟨F + G, by positivity, fun x hx y hy hd ↦ ?_⟩
  rw [show f x + g x - (f y + g y) = (f x - f y) + (g x - g y) by ring, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hF' x hx y hy hd) (hG' x hx y hy hd))

private theorem LocalHolderBound.mul {A α : ℝ} {f g : ℝ → ℂ}
    (hf : LocalHolderBound A α f) (hg : LocalHolderBound A α g)
    (hfc : ContinuousOn f (Icc 0 A)) (hgc : ContinuousOn g (Icc 0 A)) :
    LocalHolderBound A α (fun x ↦ f x * g x) := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨G, hG, hG'⟩ := hg
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  refine ⟨F * max N 0 + G * max M 0, by positivity, fun x hx y hy hd ↦ ?_⟩
  have hfirst : ‖f x * (g x - g y)‖ ≤ max M 0 * (G * |x - y| ^ α) := by
    rw [norm_mul]
    exact mul_le_mul ((hM x hx).trans (le_max_left _ _)) (hG' x hx y hy hd) (norm_nonneg _) (le_max_right _ _)
  have hsecond : ‖(f x - f y) * g y‖ ≤ (F * |x - y| ^ α) * max N 0 := by
    rw [norm_mul]
    exact mul_le_mul (hF' x hx y hy hd) ((hN y hy).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  rw [show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by ring]
  refine (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq ?_)
  ring

private theorem localHolderBound_sum {A α : ℝ} {f : ℕ → ℝ → ℂ} (S : Finset ℕ)
    (hf : ∀ j ∈ S, LocalHolderBound A α (f j)) : LocalHolderBound A α (fun x ↦ ∑ j ∈ S, f j x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem abs_sqrt_sub_le_sqrt_abs_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm (Real.sqrt x) (Real.sqrt y), abs_sub_comm x y]
    exact this hy hx (le_of_not_ge h)
  apply Real.abs_le_sqrt
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
    mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]

private theorem localHolderBound_sqrt_comp {A α : ℝ} {F : ℂ → ℂ} {g : ℝ → ℂ} {U : Set ℂ}
    (hα : α ≤ 1 / 2) (hF : AnalyticOnNhd ℂ F U) (hg : ∀ x ∈ Icc (0 : ℝ) (Real.sqrt A), AnalyticAt ℝ g x)
    (hmap : MapsTo g (Icc (0 : ℝ) (Real.sqrt A)) U) :
    LocalHolderBound A α (fun x ↦ F (g (Real.sqrt x))) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_analyticOnNhd_comp_interval hF hg hmap
  refine ⟨K, K.coe_nonneg, fun x hx y hy hd ↦ ?_⟩
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) A) : Real.sqrt t ∈ Icc (0 : ℝ) (Real.sqrt A) :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt ht.2⟩
  have hLip := hK.dist_le_mul _ (hmem x hx) _ (hmem y hy)
  rw [dist_eq_norm, Real.dist_eq] at hLip
  refine hLip.trans (mul_le_mul_of_nonneg_left ((abs_sqrt_sub_le_sqrt_abs_sub hx.1 hy.1).trans ?_) K.coe_nonneg)
  rw [Real.sqrt_eq_rpow]
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, abs_zero, Real.zero_rpow (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
    positivity
  · exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr hxy)) hd hα

/-- Either real bank of a gap continuation in positive cut coordinates. -/
noncomputable def continuedGapRealBank (p : Parameters) (u : ℝ → ℝ) (D : ℝ → ℂ) (J : ℕ)
    (lower : Bool) (x : ℝ) : ℂ :=
  if lower then continuedGapBank p u D J false (x : ℂ) else continuedGapBank p u D J true (-(x : ℂ))

private theorem continuedGapRealBank_eq (p : Parameters) (u : ℝ → ℝ) (D : ℝ → ℂ) (J : ℕ)
    (lower : Bool) {x : ℝ} (hx : 0 ≤ x) :
    continuedGapRealBank p u D J lower x =
      gapRootExpression p u J (fun k ↦ if lower then continuedPowerReflectedLowerBank (scaledGap u) D k (x : ℂ)
        else continuedPowerUpperBank (scaledGap u) D k (-(x : ℂ)))
      ((if lower then -I else I) * (Real.sqrt x : ℂ)) := by
  cases lower <;> simp [continuedGapRealBank, continuedGapBank, gapRootExpression, gapBankArgument,
    bankSqrt_neg_real _ hx, mul_comm]

set_option maxHeartbeats 800000 in
/-- Hölder regularity of the real traces is preserved at every compact cut
within a Taylor continuation step. -/
theorem continuedGapRealBank_holder (p : Parameters) {u : ℝ → ℝ} {D : ℝ → ℂ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M L B C l A α BD MD : ℝ} (J : ℕ)
    (hM : 0 ≤ M) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hD : Continuous D) (hDi : Integrable D)
    (hD0 : ∀ x ≤ 0, D x = 0) (hL : 0 ≤ L) (hDL : ∀ x ≥ L, D x = 0)
    (hα : 0 < α) (hα1 : α ≤ 1) (hMD : ∀ x, ‖D x‖ ≤ MD) (hBD₀ : 0 ≤ BD)
    (hBD : ∀ x y, ‖D x - D y‖ ≤ BD * |x - y| ^ α)
    (hB : 1 ≤ B) (hMB : M ≤ B) (hC : 0 ≤ C) (hDB : ∀ t > 0, ‖densityLaplace D t‖ ≤ B)
    (herr : ∀ t > 0, ‖scaledGap u t - densityLaplace D t‖ ≤ C * Real.exp (-l * t))
    (hA : 0 ≤ A) (hAJ : A < J) (hAl : A < l + 1) (lower : Bool) :
    ∃ H ≥ (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) A, ∀ y ∈ Icc (0 : ℝ) A,
      ‖continuedGapRealBank p u D J lower x - continuedGapRealBank p u D J lower y‖ ≤
        H * |x - y| ^ (α / 2) := by
  let g (x : ℝ) : ℂ := (if lower then -I else I) * (x : ℂ)
  let z (x : ℝ) : ℂ := g (Real.sqrt x)
  let P (k : ℕ) (x : ℝ) := if lower then continuedPowerReflectedLowerBank (scaledGap u) D k (x : ℂ)
    else continuedPowerUpperBank (scaledGap u) D k (-(x : ℂ))
  let R (x : ℝ) := gapRootExpression p u J (fun k ↦ P k x) (z x)
  have hg (x : ℝ) (_ : x ∈ Icc (0 : ℝ) (Real.sqrt A)) : AnalyticAt ℝ g x := by
    have hreal : AnalyticAt ℝ (ofReal : ℝ → ℂ) x := ofRealCLM.analyticAt x
    exact analyticAt_const.mul hreal
  have hgRe (x : ℝ) : (g x).re = 0 := by cases lower <;> simp [g, mul_re]
  have hgSq (x : ℝ) : (g x ^ (2 : ℕ)).re = -(x ^ (2 : ℕ)) := by
    cases lower <;> simp [g, mul_pow, I_sq, ← ofReal_pow]
  have hα2 : α / 2 ≤ 1 / 2 := by linarith
  have hElem : LocalHolderBound A (α / 2) (fun x ↦ continuedElementaryTransform p (z x)) := by
    apply localHolderBound_sqrt_comp hα2 (analyticOnNhd_continuedElementaryTransform p) hg
    intro x hx he
    have hRe := hgRe x
    rw [he] at hRe
    norm_num at hRe
  have hRem : LocalHolderBound A (α / 2) (fun x ↦ continuedGapRemainder u J (rho p) (z x)) := by
    apply localHolderBound_sqrt_comp hα2 (analyticOnNhd_continuedGapRemainder J (rho p) hu hM hdecay) hg
    intro x hx
    change -(J : ℝ) < (g x ^ 2).re
    rw [hgSq]
    have hsq : x ^ 2 ≤ A := (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq (Real.sq_sqrt hA)
    linarith
  have hF : Measurable (scaledGap u) := by unfold scaledGap; fun_prop
  have hP (j : ℕ) (hj : j ∈ Finset.Icc 2 J) :
      LocalHolderBound A (α / 2) (P (j - 1)) ∧ ContinuousOn (P (j - 1)) (Icc 0 A) := by
    let k := j - 1
    have hk : 1 ≤ k := by have h := (Finset.mem_Icc.mp hj).1; dsimp [k]; omega
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hDepth : A < l + (k : ℝ) := by linarith
    have hErr := analyticOnNhd_laplacePowerError_density hF hD hL hDL hB hC
      (fun t ht ↦ (norm_scaledGap_le hdecay ht).trans hMB) hDB herr k
    refine ⟨continuedPowerRealBanks_holder hD hDi hD0 hL hDL hα hα1 hBD₀ hMD hBD k hDepth hErr lower, ?_⟩
    have hc := continuousOn_continuedPowerBanks hD hDi hD0 hL hDL hα hMD hBD k hErr
    cases lower
    · exact hc.1.comp continuous_ofReal.neg.continuousOn (fun x hx ↦ by
        change 0 ≤ (-(x : ℂ)).im ∧ -l < (-(x : ℂ) + (k : ℂ)).re
        simp only [neg_im, ofReal_im, neg_zero, le_refl, true_and, add_re, neg_re, ofReal_re, natCast_re]
        linarith [hx.2])
    · exact hc.2.comp continuous_ofReal.continuousOn (fun x hx ↦ by
        change 0 ≤ (x : ℂ).im ∧ -l < (-(x : ℂ) + (k : ℂ)).re
        simp only [ofReal_im, le_refl, true_and, add_re, neg_re, ofReal_re, natCast_re]
        linarith [hx.2])
  have hTerms : LocalHolderBound A (α / 2) (fun x ↦ ∑ j ∈ Finset.Icc 2 J,
      gapTaylorWeight ((rho p : ℂ) + z x) j * P (j - 1) x) := by
    apply localHolderBound_sum
    intro j hj
    have hw : AnalyticOnNhd ℂ (fun v : ℂ ↦ gapTaylorWeight ((rho p : ℂ) + v) j) univ := by
      intro v hv
      unfold gapTaylorWeight
      fun_prop
    have hb := localHolderBound_sqrt_comp hα2 hw hg (mapsTo_univ _ _)
    have hwc : Continuous (fun x : ℝ ↦ gapTaylorWeight ((rho p : ℂ) + z x) j) := by
      unfold gapTaylorWeight z g
      fun_prop
    exact hb.mul (hP j hj).1 hwc.continuousOn (hP j hj).2
  have hR : LocalHolderBound A (α / 2) R := (hElem.add hTerms).add hRem
  obtain ⟨H, hH, hH'⟩ := hR
  have hRcont : ContinuousOn R (Icc 0 A) := by
    have hs : A < min (J : ℝ) (l + 1) := lt_min hAJ hAl
    have hc := continuousOn_continuedGapBank p humeas hu J hM hdecay hD hDi hD0 hL hDL hα hMD hBD
      hB hMB hC hDB herr (min_le_left (J : ℝ) (l + 1)) (min_le_right (J : ℝ) (l + 1)) (!lower)
    apply ContinuousOn.congr (f := continuedGapRealBank p u D J lower)
    · cases lower
      · exact hc.comp continuous_ofReal.neg.continuousOn (fun x hx ↦ by
          change 0 ≤ (-(x : ℂ)).im ∧ -(min (J : ℝ) (l + 1)) < (-(x : ℂ)).re
          simp only [neg_im, ofReal_im, neg_zero, le_refl, true_and, neg_re, ofReal_re]
          linarith [hx.2])
      · exact hc.comp continuous_ofReal.continuousOn (fun x hx ↦ by
          change 0 ≤ (x : ℂ).im ∧ -(min (J : ℝ) (l + 1)) < (-(x : ℂ)).re
          simp only [ofReal_im, le_refl, true_and, neg_re, ofReal_re]
          linarith [hx.2])
    · exact fun x hx ↦ (continuedGapRealBank_eq p u D J lower hx.1).symm
  obtain ⟨T, hT⟩ := isCompact_Icc.exists_bound_of_continuousOn hRcont
  have hT₀ : 0 ≤ T := (norm_nonneg _).trans (hT 0 ⟨le_rfl, hA⟩)
  refine ⟨H + 2 * T, by positivity, fun x hx y hy ↦ ?_⟩
  rw [continuedGapRealBank_eq p u D J lower hx.1, continuedGapRealBank_eq p u D J lower hy.1]
  change ‖R x - R y‖ ≤ _
  by_cases hxy : |x - y| ≤ 1
  · exact (hH' x hx y hy hxy).trans (by gcongr; linarith)
  · have hpow := Real.one_le_rpow (le_of_not_ge hxy) (show 0 ≤ α / 2 by positivity)
    calc
      _ ≤ ‖R x‖ + ‖R y‖ := norm_sub_le _ _
      _ ≤ T + T := add_le_add (hT x hx) (hT y hy)
      _ ≤ (H + 2 * T) * |x - y| ^ (α / 2) := by
        apply (show T + T ≤ H + 2 * T by linarith).trans
        exact le_mul_of_one_le_right (by positivity) hpow

/-- The continued jump vanishes at the origin. -/
theorem continuedGapJump_zero (p : Parameters) (u : ℝ → ℝ) {D : ℝ → ℂ} (J : ℕ)
    (hD0 : ∀ x ≤ 0, D x = 0) : continuedGapJump p u D J 0 = 0 := by
  rw [continuedGapJump_eq_sameBank_add p u D J true le_rfl]
  have hsum : (∑ j ∈ Finset.Icc 2 J, bankKernel (rho p) I (j - 1) 0 *
      rayConvolutionPower D (j - 1) (0 - (j - 1 : ℕ))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [rayConvolutionPower_eq_zero_of_nonpos hD0 _ (sub_nonpos.mpr (Nat.cast_nonneg _)), mul_zero]
  simpa [continuedGapSameBankTrace] using hsum

/-- Hölder estimates on the two real banks imply the same exponent for the jump. -/
theorem continuedGapJump_holder_of_banks {p : Parameters} {u : ℝ → ℝ} {D : ℝ → ℂ} {J : ℕ}
    {A α : ℝ} (h : ∀ lower : Bool, ∃ H ≥ (0 : ℝ),
      ∀ x ∈ Icc (0 : ℝ) A, ∀ y ∈ Icc (0 : ℝ) A,
        ‖continuedGapRealBank p u D J lower x - continuedGapRealBank p u D J lower y‖ ≤
          H * |x - y| ^ α) :
    ∃ H ≥ (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) A, ∀ y ∈ Icc (0 : ℝ) A,
      ‖continuedGapJump p u D J x - continuedGapJump p u D J y‖ ≤ H * |x - y| ^ α := by
  obtain ⟨C, hC, hlow⟩ := h true
  obtain ⟨B, hB, hupp⟩ := h false
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  refine ⟨(C + B) / ‖c‖, by positivity, fun x hx y hy ↦ ?_⟩
  let P := continuedGapRealBank p u D J true
  let Q := continuedGapRealBank p u D J false
  change ‖(P x - Q x) / c - (P y - Q y) / c‖ ≤ _
  rw [← sub_div, show P x - Q x - (P y - Q y) = P x - P y - (Q x - Q y) by ring, norm_div]
  calc
    _ ≤ (‖P x - P y‖ + ‖Q x - Q y‖) / ‖c‖ := div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ (C * |x - y| ^ α + B * |x - y| ^ α) / ‖c‖ :=
      div_le_div_of_nonneg_right (add_le_add (hlow x hx y hy) (hupp x hx y hy)) (norm_nonneg _)
    _ = _ := by ring

end AmericanPut
