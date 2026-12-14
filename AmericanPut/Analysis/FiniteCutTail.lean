import AmericanPut.Analysis.FiniteCutInversion
import AmericanPut.Analysis.SegmentConvolution

/-!
# Finite-cut inversion for a smooth time tail

A forward time shift subtracts a compact initial Laplace integral and
multiplies both banks by an exponential. The translated jump contributes
the original finite-cut integral at the original time.
-/

namespace AmericanPut

open Complex Filter MeasureTheory Set
open scoped ContDiff Interval Topology

private noncomputable def initialLaplace (f : ℝ → ℂ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..T, Complex.exp (-s * t) * f t

private theorem analyticOnNhd_initialLaplace {f : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Ici 0)) : AnalyticOnNhd ℂ (initialLaplace f T) univ := by
  refine analyticOnNhd_intervalIntegral isOpen_univ ?_ (fun t _ z _ ↦ ?_)
  · have he : Continuous (fun q : ℂ × ℝ ↦ Complex.exp (-q.1 * (q.2 : ℂ))) := by fun_prop
    have hfs : ContinuousOn (fun q : ℂ × ℝ ↦ f q.2) (univ ×ˢ [[(0 : ℝ), T]]) :=
      hf.comp continuous_snd.continuousOn (by
        rw [uIcc_of_le hT]
        exact fun _ hz ↦ hz.2.1)
    exact he.continuousOn.mul hfs
  · exact (analyticAt_cexp.comp (analyticAt_id.neg.mul analyticAt_const)).mul analyticAt_const

private theorem initialLaplace_norm_bound {f : ℝ → ℂ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hf : ContinuousOn f (Ici 0)) : ∃ M ≥ (0 : ℝ), ∀ s : ℂ, -L ≤ s.re → ‖initialLaplace f T s‖ ≤ M := by
  have hfc : ContinuousOn f (Icc (0 : ℝ) T) := hf.mono Icc_subset_Ici_self
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  have hC₀ : 0 ≤ C := (norm_nonneg (f 0)).trans (hC _ ⟨le_rfl, hT⟩)
  refine ⟨Real.exp (L * T) * C * T, by positivity, fun z hz ↦ ?_⟩
  have hprod : ∀ t ∈ [[(0 : ℝ), T]], ‖Complex.exp (-z * (t : ℂ)) * f t‖ ≤ Real.exp (L * T) * C := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    rw [norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re]
    have he : -z.re * t ≤ L * T :=
      (mul_le_mul_of_nonneg_right (neg_le.mp hz) ht.1).trans (mul_le_mul_of_nonneg_left ht.2 hL)
    exact mul_le_mul (Real.exp_le_exp.mpr he) (hC t ht) (norm_nonneg _) (Real.exp_nonneg _)
  simpa only [initialLaplace, sub_zero, abs_of_nonneg hT] using
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht ↦ hprod t (uIoc_subset_uIcc ht))

private theorem preimage_addRight_Ioi (T : ℝ) : (Homeomorph.addRight T) ⁻¹' Ioi T = Ioi 0 := by
  ext t
  change T < t + T ↔ 0 < t
  constructor <;> intro h <;> linarith

private theorem laplace_translate_eq {f : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) {s : ℂ}
    (hI : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) (Ioi 0)) :
    oneSidedLaplace (fun t ↦ f (t + T)) s =
      Complex.exp (s * (T : ℂ)) * (oneSidedLaplace f s - initialLaplace f T s) := by
  let g := fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t
  have hsplit := intervalIntegral.integral_interval_add_Ioi hI (hI.mono_set (Ioi_subset_Ioi hT))
  change initialLaplace f T s + (∫ t in Ioi T, g t) = oneSidedLaplace f s at hsplit
  have he := (measurePreserving_add_right volume T).setIntegral_preimage_emb
    (Homeomorph.addRight T).isClosedEmbedding.measurableEmbedding g (Ioi T)
  change (∫ t in (Homeomorph.addRight T) ⁻¹' Ioi T, g (t + T)) = _ at he
  rw [preimage_addRight_Ioi] at he
  rw [← hsplit, add_sub_cancel_left, ← he, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp [g]
  rw [← mul_assoc, ← Complex.exp_add, ofReal_add]
  congr 2
  ring

private theorem laplace_integrable_of_damped {f : ℝ → ℂ} {c : ℝ}
    (hf : Measurable f) (hfi : Integrable (dampedPositive f c)) {s : ℂ} (hs : s.re = c) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) (Ioi 0) := by
  have hI : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(c : ℂ) * (t : ℂ)) * f t) (Ioi 0) :=
    (integrable_indicator_iff measurableSet_Ioi).mp hfi
  apply hI.norm.mono' ((by fun_prop : Measurable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t)).aestronglyMeasurable)
  apply Eventually.of_forall
  intro t
  simp only [norm_mul, norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero, hs]
  exact le_rfl

private theorem integrable_dampedPositive_translate {f : ℝ → ℂ} {c T : ℝ} (hT : 0 ≤ T)
    (hf : Measurable f) (hfi : Integrable (dampedPositive f c)) :
    Integrable (dampedPositive (fun t ↦ f (t + T)) c) := by
  let g := fun t : ℝ ↦ Complex.exp (-(c : ℂ) * (t : ℂ)) * f t
  have hI : IntegrableOn g (Ioi T) :=
    (laplace_integrable_of_damped hf hfi (s := (c : ℂ)) (by simp)).mono_set (Ioi_subset_Ioi hT)
  have he := ((measurePreserving_add_right volume T).integrableOn_comp_preimage
    (Homeomorph.addRight T).isClosedEmbedding.measurableEmbedding (f := g) (s := Ioi T)).mpr hI
  change IntegrableOn (fun t ↦ g (t + T)) ((Homeomorph.addRight T) ⁻¹' Ioi T) at he
  rw [preimage_addRight_Ioi] at he
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  refine (he.const_mul (Complex.exp ((c : ℂ) * (T : ℂ)))).congr (Eventually.of_forall fun t ↦ ?_)
  dsimp [g]
  rw [← mul_assoc, ← Complex.exp_add, ofReal_add]
  congr 2
  ring

private theorem finiteCutIntegral_translate (D : ℝ → ℂ) (m : ℕ) (L t T : ℝ) :
    finiteCutIntegral (fun x ↦ Complex.exp (-(x : ℂ) * (T : ℂ)) * D x) m L (t - T) =
      finiteCutIntegral D m L t := by
  unfold finiteCutIntegral
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [ofReal_sub]
  have he : -(x : ℂ) * ((t : ℂ) - (T : ℂ)) + -(x : ℂ) * (T : ℂ) = -(x : ℂ) * (t : ℂ) := by ring
  rw [← he, Complex.exp_add]
  ring

/-- A finite cut gives exponentially accurate inversion for every jet when
smoothness and growth bounds hold on a sufficiently late time tail. -/
theorem finiteCut_inversion_of_banks_on_tail {f D : ℝ → ℂ} {upper lower : ℂ → ℂ}
    {L c A : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) (hA : 0 ≤ A) (B : ℕ)
    (hu : ContinuousOn upper (Icc (-L) c ×ℂ Ici 0))
    (hl : ContinuousOn lower (Icc (-L) c ×ℂ Iic 0))
    (hud : ∀ s ∈ (Ioo (-L) c ×ℂ Ioi 0), DifferentiableAt ℂ upper s)
    (hld : ∀ s ∈ (Ioo (-L) c ×ℂ Iio 0), DifferentiableAt ℂ lower s)
    (huGrowth : ∀ s ∈ (Icc (-L) c ×ℂ Ici 0), ‖upper s‖ ≤ A * (1 + |s.im|) ^ B)
    (hlGrowth : ∀ s ∈ (Icc (-L) c ×ℂ Iic 0), ‖lower s‖ ≤ A * (1 + |s.im|) ^ B)
    (hjump : ∀ x ∈ Icc (0 : ℝ) L,
      lower (-(x : ℂ)) - upper (-(x : ℂ)) = (2 * Real.pi * I) * D x)
    (hagree : ∀ x ∈ Icc (0 : ℝ) c, lower (x : ℂ) = upper (x : ℂ))
    (hUeq : ∀ y : ℝ, 0 ≤ y → upper ((c : ℂ) + y * I) = oneSidedLaplace f (c + y * I))
    (hLeq : ∀ y : ℝ, y ≤ 0 → lower ((c : ℂ) + y * I) = oneSidedLaplace f (c + y * I))
    (hf : Measurable f) (hfc : ContinuousOn f (Ici 0)) (hfi : Integrable (dampedPositive f c))
    (hreg : ∀ᶠ x : ℝ in atTop, ContDiffAt ℝ ∞ f x)
    (hderiv : ∀ n : ℕ, ∃ N ≥ (0 : ℝ), ∀ᶠ x : ℝ in atTop, ‖iteratedDeriv n f x‖ ≤ N * Real.exp x)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t : ℝ in atTop,
      ‖iteratedDeriv m f t - finiteCutIntegral D m L t‖ ≤ C * Real.exp (-(L - ε) * t) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hreg
  let T := max 0 T₀
  have hT : 0 ≤ T := le_max_left _ _
  let g := fun t : ℝ ↦ f (t + T)
  let E := fun s : ℂ ↦ Complex.exp (s * (T : ℂ))
  let H := initialLaplace f T
  let U := fun s : ℂ ↦ E s * (upper s - H s)
  let V := fun s : ℂ ↦ E s * (lower s - H s)
  let J := fun x : ℝ ↦ Complex.exp (-(x : ℂ) * (T : ℂ)) * D x
  have hHa := analyticOnNhd_initialLaplace hT hfc
  have hHc := continuousOn_univ.mp hHa.continuousOn
  have hEc : Continuous E := by dsimp [E]; fun_prop
  have hEd (z : ℂ) : DifferentiableAt ℂ E z := by dsimp [E]; fun_prop
  obtain ⟨M, hM, hMg⟩ := initialLaplace_norm_bound hT hL hfc
  let A' := Real.exp (c * T) * (A + M)
  have hA' : 0 ≤ A' := by dsimp [A']; positivity
  have hGrowth {F : ℂ → ℂ} {s : ℂ} (hs : s.re ∈ Icc (-L) c)
      (hFg : ‖F s‖ ≤ A * (1 + |s.im|) ^ B) :
      ‖E s * (F s - H s)‖ ≤ A' * (1 + |s.im|) ^ B := by
    have he : ‖E s‖ ≤ Real.exp (c * T) := by
      dsimp [E]
      rw [norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 hT)
    have hpow : 1 ≤ (1 + |s.im|) ^ B := one_le_pow₀ (by linarith [abs_nonneg s.im])
    rw [norm_mul]
    dsimp only [A']
    rw [mul_assoc]
    apply mul_le_mul he _ (norm_nonneg _) (Real.exp_nonneg _)
    refine (norm_sub_le _ _).trans (add_le_add hFg (hMg s hs.1) |>.trans ?_)
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right hM hpow)
  have hUjump (x : ℝ) (hx : x ∈ Icc 0 L) : V (-(x : ℂ)) - U (-(x : ℂ)) = (2 * Real.pi * I) * J x := by
    simp only [U, V, ← mul_sub, sub_sub_sub_cancel_right, hjump x hx, E, J]
    ring
  have hUagree (x : ℝ) (hx : x ∈ Icc 0 c) : V (x : ℂ) = U (x : ℂ) := by
    simp only [U, V, hagree x hx]
  have hLaplace (y : ℝ) : oneSidedLaplace g ((c : ℂ) + y * I) =
      E ((c : ℂ) + y * I) * (oneSidedLaplace f ((c : ℂ) + y * I) - H ((c : ℂ) + y * I)) := by
    exact laplace_translate_eq hT (laplace_integrable_of_damped hf hfi (by simp [mul_re]))
  have hg : Measurable g := hf.comp (show Measurable (fun t : ℝ ↦ t + T) by fun_prop)
  have hgI : Integrable (dampedPositive g c) := integrable_dampedPositive_translate hT hf hfi
  have hgReg (x : ℝ) (hx : 0 < x) : ContDiffAt ℝ ∞ g x := by
    have hle : T₀ ≤ x + T := (le_max_right 0 T₀).trans (by linarith)
    exact (hT₀ _ hle).comp x (show ContDiffAt ℝ ∞ (fun t : ℝ ↦ t + T) x by fun_prop)
  have hgDeriv (j : ℕ) : ∃ N ≥ (0 : ℝ), ∀ x ≥ 1, ‖iteratedDeriv j g x‖ ≤ N * Real.exp x := by
    obtain ⟨N, hN, hNb⟩ := hderiv j
    obtain ⟨S, hS⟩ := eventually_atTop.mp hNb
    let R := max 1 S
    have hRc : ContinuousOn (iteratedDeriv j g) (Icc (1 : ℝ) R) := by
      intro x hx
      have hx₀ : 0 < x := zero_lt_one.trans_le hx.1
      have hD (j : ℕ) : ContDiffAt ℝ ∞ (iteratedDeriv j g) x := by
        induction j with
        | zero => simpa using hgReg x hx₀
        | succ j ih => rw [iteratedDeriv_succ]; exact ih.derivWithin (by simp)
      exact (hD j).continuousAt.continuousWithinAt
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hRc
    let C := max K (N * Real.exp T)
    have hC : 0 ≤ C := (mul_nonneg hN (Real.exp_nonneg _)).trans (le_max_right _ _)
    refine ⟨C, hC, fun x hx ↦ ?_⟩
    by_cases hxR : x ≤ R
    · exact (hK x ⟨hx, hxR⟩).trans ((le_max_left _ _).trans
        (le_mul_of_one_le_right hC (Real.one_le_exp_iff.mpr (zero_le_one.trans hx))))
    · have hx' : S ≤ x + T := (le_max_right 1 S).trans
        ((lt_of_not_ge hxR).le.trans (by linarith))
      change ‖iteratedDeriv j (fun u ↦ f (u + T)) x‖ ≤ _
      rw [iteratedDeriv_comp_add_const]
      refine (hS _ hx').trans ?_
      rw [add_comm x T, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  obtain ⟨C, hC, hCut⟩ := finiteCut_inversion_of_banks (f := g) (D := J) (upper := U) (lower := V)
    hL hc hA' B (hEc.continuousOn.mul (hu.sub hHc.continuousOn))
    (hEc.continuousOn.mul (hl.sub hHc.continuousOn))
    (fun s hs ↦ (hEd s).mul ((hud s hs).sub (hHa s (mem_univ _)).differentiableAt))
    (fun s hs ↦ (hEd s).mul ((hld s hs).sub (hHa s (mem_univ _)).differentiableAt))
    (fun s hs ↦ hGrowth (mem_reProdIm.mp hs).1 (huGrowth s hs))
    (fun s hs ↦ hGrowth (mem_reProdIm.mp hs).1 (hlGrowth s hs)) hUjump hUagree
    (fun y hy ↦ by simp only [U, hUeq y hy, hLaplace])
    (fun y hy ↦ by simp only [V, hLeq y hy, hLaplace]) hg hgI hgReg hgDeriv hε m
  refine ⟨C * Real.exp ((L - ε) * T), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (T + 2)] with t ht
  have hCut' := hCut (t - T) (by linarith)
  change ‖iteratedDeriv m (fun u ↦ f (u + T)) (t - T) - finiteCutIntegral J m L (t - T)‖ ≤ _ at hCut'
  simp only [iteratedDeriv_comp_add_const, sub_add_cancel, J, finiteCutIntegral_translate] at hCut'
  convert hCut' using 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

end AmericanPut
