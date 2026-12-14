import AmericanPut.Analysis.PremiumStieltjesVelocity

/-!
# The cutoff measure on positive times has a velocity density

Absolute continuity on compact positive intervals suffices for the whole
positive time axis. Monotone convergence extends the density formula to
intervals beginning at expiry.
-/

namespace AmericanPut.Analysis

open Filter MeasureTheory Set
open scoped Topology

theorem continuousStieltjes_restrict_positive_eq_withDensity_deriv {c : ℝ → ℝ}
    (hm : Monotone c) (hc : Continuous c)
    (hAC : ∀ a > 0, ∀ b ≥ a, AbsolutelyContinuousOnInterval c a b) :
    (continuousStieltjes c hm hc).measure.restrict (Ioi 0) =
      (volume.withDensity (fun x ↦ ENNReal.ofReal (deriv c x))).restrict (Ioi 0) := by
  let μ := (continuousStieltjes c hm hc).measure
  let ν := volume.withDensity (fun x ↦ ENNReal.ofReal (deriv c x))
  have hIoc (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : μ (Ioc a b) = ν (Ioc a b) := by
    have h := hAC a ha b hab
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp h.intervalIntegrable_deriv
    rw [show μ (Ioc a b) = ENNReal.ofReal (c b - c a) from StieltjesFunction.measure_Ioc _ _ _,
      show ν (Ioc a b) = ∫⁻ x in Ioc a b, ENNReal.ofReal (deriv c x) from
        withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ hm.deriv_nonneg),
      ← intervalIntegral.integral_of_le hab, h.integral_deriv_eq_sub]
  have hZero (b : ℝ) : μ (Ioc 0 b) = ν (Ioc 0 b) := by
    by_cases hb : 0 < b
    · let d := fun n : ℕ ↦ b * (1 / 2 : ℝ) ^ n
      have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
      have hd' (n : ℕ) : d n ≤ b := by
        exact mul_le_of_le_one_right hb.le (pow_le_one₀ (by norm_num) (by norm_num))
      have hanti : Antitone d := by
        apply antitone_nat_of_succ_le
        intro n
        dsimp [d]
        rw [pow_succ, ← mul_assoc]
        exact mul_le_of_le_one_right (hd n).le (by norm_num)
      have hd₀ : Tendsto d atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := b)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
      have hunion : (⋃ n, Ioc (d n) b) = Ioc 0 b := by
        ext x
        constructor
        · intro hx
          obtain ⟨n, hn⟩ := mem_iUnion.mp hx
          exact ⟨(hd n).trans hn.1, hn.2⟩
        · intro hx
          have hEventually : ∀ᶠ n : ℕ in atTop, d n < x := hd₀ (Iio_mem_nhds hx.1)
          obtain ⟨n, hn⟩ := hEventually.exists
          exact mem_iUnion.mpr ⟨n, hn, hx.2⟩
      have hmono : Monotone (fun n ↦ Ioc (d n) b) := fun i j hij ↦ Ioc_subset_Ioc_left (hanti hij)
      rw [← hunion, hmono.measure_iUnion, hmono.measure_iUnion]
      exact iSup_congr (fun n ↦ hIoc (d n) b (hd n) (hd' n))
    · rw [Ioc_eq_empty_of_le (le_of_not_gt hb), measure_empty, measure_empty]
  change μ.restrict (Ioi 0) = ν.restrict (Ioi 0)
  apply Measure.ext_of_Ioc
  intro a b hab
  rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc]
  have heq : Ioc a b ∩ Ioi (0 : ℝ) = Ioc (max a 0) b := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi, max_lt_iff]
    tauto
  rw [heq]
  by_cases ha : 0 < a
  · rw [max_eq_left ha.le]
    exact hIoc a b ha hab.le
  · rw [max_eq_right (le_of_not_gt ha)]
    exact hZero b

/-- An almost-everywhere velocity identity with a continuous right-hand
side determines the classical velocity on the whole positive time axis. -/
theorem hasDerivAt_of_locallyLipschitz_of_ae_eq_deriv {a v : ℝ → ℝ}
    (hLip : ∀ u w : ℝ, 0 < u → u < w → ∃ K : NNReal, LipschitzOnWith K a (Icc u w))
    (hv : ContinuousOn v (Ioi 0)) (hAE : ∀ᵐ t, 0 < t → deriv a t = v t)
    {t : ℝ} (ht : 0 < t) : HasDerivAt a (v t) t := by
  let l := t / 2
  let r := t + 1
  let V := fun s ↦ v (max s l)
  have hl : 0 < l := half_pos ht
  have hlt : l < t := half_lt_self ht
  have htr : t < r := lt_add_of_pos_right _ zero_lt_one
  have hV : Continuous V := hv.comp_continuous (continuous_id.max continuous_const)
    (fun s ↦ hl.trans_le (le_max_right s l))
  obtain ⟨K, hK⟩ := hLip l r hl (hlt.trans htr)
  have hEq : a =ᶠ[𝓝 t] fun s ↦ a l + ∫ u in l..s, V u := by
    filter_upwards [Ioo_mem_nhds hlt htr] with s hs
    have hAC : AbsolutelyContinuousOnInterval a l s := by
      apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
      rw [uIcc_of_le hs.1.le]
      exact hK.mono (Icc_subset_Icc_right hs.2.le)
    have hIntegrals : (∫ u in l..s, deriv a u) = ∫ u in l..s, V u := by
      rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hs.1.le]
      apply integral_congr_ae
      filter_upwards [hAE.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_Ioc] with u hu hu'
      exact (hu (hl.trans hu'.1)).trans (congrArg v (max_eq_left hu'.1.le)).symm
    rw [hAC.integral_deriv_eq_sub] at hIntegrals
    linarith only [hIntegrals]
  have h := (hV.integral_hasStrictDerivAt l t).hasDerivAt.const_add (a l)
  exact (h.congr_of_eventuallyEq hEq).congr_deriv (congrArg v (max_eq_left hlt.le))

end AmericanPut.Analysis

namespace AmericanPut

open Analysis Filter MeasureTheory Set
open scoped NNReal Topology

theorem lipschitzOnWith_extendedLogBoundary_of_sub_le {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {ε : ℝ} {K : ℝ≥0}
    (hLip : ∀ s ≥ ε, ∀ t ≥ s,
      extendedLogBoundary p b t - extendedLogBoundary p b s ≤ K * (t - s)) :
    LipschitzOnWith K (extendedLogBoundary p b) (Ici ε) := by
  let c := extendedLogBoundary p b
  let hm := monotone_extendedLogBoundary hb
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm x y, dist_comm (c x)]
    exact this y hy x hx (le_of_not_ge hxy)
  rw [dist_comm x y, dist_comm (c x), Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (hm hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact hLip x hx y hxy

theorem premiumCutoffMeasure_restrict_positive_eq_withDensity_deriv {p : Parameters}
    {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hTail : ∀ ε > 0, ∃ C ≥ (0 : ℝ), ∀ s ≥ ε, ∀ t ≥ s,
      extendedLogBoundary p b t - extendedLogBoundary p b s ≤ C * (t - s)) :
    (premiumCutoffMeasure hb).restrict (Ioi 0) =
      (volume.withDensity (fun t ↦ ENNReal.ofReal (deriv (extendedLogBoundary p b) t))).restrict (Ioi 0) := by
  let hm := monotone_extendedLogBoundary hb
  apply continuousStieltjes_restrict_positive_eq_withDensity_deriv hm (continuous_extendedLogBoundary hb)
  intro s hs t hst
  obtain ⟨C, hC, hLip⟩ := hTail s hs
  have hlip : LipschitzOnWith ⟨C, hC⟩ (extendedLogBoundary p b) (Ici s) :=
    lipschitzOnWith_extendedLogBoundary_of_sub_le hb hLip
  exact (hlip.mono (by rw [uIcc_of_le hst]; exact fun _ hx ↦ hx.1)).absolutelyContinuousOnInterval

theorem integral_premiumCutoffMeasure_eq_integral_deriv {p : Parameters}
    {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hTail : ∀ ε > 0, ∃ C ≥ (0 : ℝ), ∀ s ≥ ε, ∀ t ≥ s,
      extendedLogBoundary p b t - extendedLogBoundary p b s ≤ C * (t - s)) (t : ℝ) (f : ℝ → ℝ) :
    (∫ r in Ioc 0 t, f r ∂premiumCutoffMeasure hb) =
      ∫ r in Ioc 0 t, f r * deriv (extendedLogBoundary p b) r := by
  let c := extendedLogBoundary p b
  have heq := premiumCutoffMeasure_restrict_positive_eq_withDensity_deriv hb hTail
  have hsub : Ioc 0 t ⊆ Ioi (0 : ℝ) := fun _ hr ↦ hr.1
  have heq' := Measure.restrict_congr_mono hsub heq
  change (∫ r in Ioc 0 t, f r ∂premiumCutoffMeasure hb) = _
  rw [heq', setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_deriv c).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f measurableSet_Ioc]
  apply integral_congr_ae
  refine Eventually.of_forall fun r ↦ ?_
  change (ENNReal.ofReal (deriv c r)).toReal • f r = f r * deriv c r
  rw [ENNReal.toReal_ofReal (monotone_extendedLogBoundary hb).deriv_nonneg, smul_eq_mul, mul_comm]

theorem intervalIntegrable_deriv_extendedLogBoundary_of_tailLipschitz {p : Parameters}
    {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hTail : ∀ ε > 0, ∃ C ≥ (0 : ℝ), ∀ s ≥ ε, ∀ t ≥ s,
      extendedLogBoundary p b t - extendedLogBoundary p b s ≤ C * (t - s)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (deriv (extendedLogBoundary p b)) volume 0 t := by
  let c := extendedLogBoundary p b
  let μ := premiumCutoffMeasure hb
  let ν := volume.withDensity (fun x ↦ ENNReal.ofReal (deriv c x))
  have heq := premiumCutoffMeasure_restrict_positive_eq_withDensity_deriv hb hTail
  have heq' : μ.restrict (Ioc 0 t) = ν.restrict (Ioc 0 t) :=
    Measure.restrict_congr_mono (fun _ hr ↦ hr.1) heq
  have hμν : μ (Ioc 0 t) = ν (Ioc 0 t) := by
    have h := congrArg (fun η : Measure ℝ ↦ η univ) heq'
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter] using h
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
  refine ⟨(measurable_deriv c).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (monotone_extendedLogBoundary hb).deriv_nonneg),
    ← withDensity_apply _ measurableSet_Ioc, ← show μ (Ioc 0 t) = ν (Ioc 0 t) from hμν]
  exact measure_Ioc_lt_top

end AmericanPut
