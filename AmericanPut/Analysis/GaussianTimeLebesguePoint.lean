import AmericanPut.Analysis.GaussianTimeTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Gaussian time weights at one-sided Lebesgue points

An antitone majorant transfers a bound on averages over initial intervals to
the Gaussian time weight. This permits merely measurable velocities.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open IsUnifLocDoublingMeasure
open scoped Interval Topology

private theorem integral_mul_le_of_initial_integral_le {f W : ℝ → ℝ} {ε δ : ℝ}
    (hδ : 0 < δ) (hf : IntervalIntegrable f volume 0 δ)
    (hW : AbsolutelyContinuousOnInterval W 0 δ) (hanti : AntitoneOn W (Icc 0 δ))
    (hWδ : 0 ≤ W δ) (hfbound : ∀ t ∈ Icc 0 δ, (∫ h in (0 : ℝ)..t, f h) ≤ ε * t) :
    (∫ h in (0 : ℝ)..δ, W h * f h) ≤ ε * ∫ h in (0 : ℝ)..δ, W h := by
  let F (t : ℝ) := ∫ h in (0 : ℝ)..t, f h
  let G (t : ℝ) := ε * t
  have hF : AbsolutelyContinuousOnInterval F 0 δ :=
    hf.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hG : AbsolutelyContinuousOnInterval G 0 δ := by
    have h : ContDiff ℝ 1 G := by unfold G; fun_prop
    exact h.contDiffOn.absolutelyContinuousOnInterval
  have hDf : (fun h ↦ deriv F h) =ᵐ[volume.restrict (Ioc 0 δ)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hf.ae_hasDerivAt_integral]
      with h hh hder
    have hh' : h ∈ uIcc 0 δ := by rw [uIcc_of_le hδ.le]; exact ⟨hh.1.le, hh.2⟩
    exact (hder hh' 0 (by simp)).deriv
  have hDg (h : ℝ) : deriv G h = ε := by
    simpa only [G, id_eq, mul_one] using ((hasDerivAt_id h).const_mul ε).deriv
  have hFzero : F 0 = 0 := intervalIntegral.integral_same
  have hFparts := hW.integral_mul_deriv_eq_deriv_mul hF
  have hGparts := hW.integral_mul_deriv_eq_deriv_mul hG
  have hleft : (∫ h in (0 : ℝ)..δ, W h * deriv F h) = ∫ h in (0 : ℝ)..δ, W h * f h := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hδ.le]
    exact hDf.mono fun h hh ↦ congrArg (W h * ·) hh
  rw [hleft, hFzero, mul_zero, sub_zero] at hFparts
  simp only [hDg, mul_comm _ ε, intervalIntegral.integral_const_mul, G, mul_zero, sub_zero] at hGparts
  rw [hFparts, hGparts]
  have hiF := hW.intervalIntegrable_deriv.mul_continuousOn hF.continuousOn
  have hiG := hW.intervalIntegrable_deriv.mul_continuousOn hG.continuousOn
  refine sub_le_sub (mul_le_mul_of_nonneg_left (hfbound δ ⟨hδ.le, le_rfl⟩) hWδ) ?_
  apply intervalIntegral.integral_mono_on_of_le_Ioo hδ.le hiG hiF
  intro h hh
  have hd : deriv W h ≤ 0 := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hh.1 hh.2)]
    exact hanti.derivWithin_nonpos
  exact mul_le_mul_of_nonpos_left (hfbound h ⟨hh.1.le, hh.2.le⟩) hd

private noncomputable def gaussianEnvelopeMass : ℝ := 41 * (Real.sqrt (4 * Real.pi))⁻¹

private noncomputable def gaussianTimeEnvelope (y h : ℝ) : ℝ :=
  gaussianEnvelopeMass * y / (2 * (Real.sqrt (h + y ^ 2)) ^ 3)

private theorem gaussianTimeWeight_le_envelope {y h : ℝ} (hy : 0 < y) (hh : 0 < h) :
    gaussianTimeWeight y h ≤ gaussianTimeEnvelope y h := by
  let z := y ^ 2 / (4 * h)
  let a := 1 + 4 * z
  let C := (Real.sqrt (4 * Real.pi))⁻¹
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : 1 ≤ a := by dsimp [a]; linarith
  have he₀ : 1 ≤ Real.exp z := Real.one_le_exp_iff.mpr hz
  have he₁ : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have he₂ : z ^ 2 ≤ 2 * Real.exp z := by
    have he := Real.pow_div_factorial_le_exp z hz 2
    norm_num at he
    linarith
  have hab : a ^ 2 ≤ 41 * Real.exp z := by dsimp [a]; linarith only [he₀, he₁, he₂]
  have hsqa : Real.sqrt a ^ 3 ≤ a ^ 2 := by
    have hroot : Real.sqrt a ≤ a := (Real.sqrt_le_sqrt (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha₁)])).trans_eq
      (Real.sqrt_sq ha.le)
    calc
      _ = a * Real.sqrt a := by rw [pow_succ, Real.sq_sqrt ha.le]
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hroot ha.le
  have hexp : Real.exp (-z) ≤ 41 / (Real.sqrt a) ^ 3 := by
    rw [Real.exp_neg]
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).2 (hsqa.trans hab)
  have ha' : h + y ^ 2 = h * a := by dsimp [a, z]; field_simp [hh.ne']
  have hp : 0 ≤ C * y / (2 * (Real.sqrt h) ^ 3) := by dsimp [C]; positivity
  calc
    gaussianTimeWeight y h = C * y / (2 * (Real.sqrt h) ^ 3) * Real.exp (-z) := by
      unfold gaussianTimeWeight heatGaussian
      rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi), mul_inv_rev,
        pow_succ (Real.sqrt h) 2, Real.sq_sqrt hh.le]
      dsimp [C, z]
      rw [show -(y ^ 2) / (4 * h) = -(y ^ 2 / (4 * h)) by ring]
      ring
    _ ≤ C * y / (2 * (Real.sqrt h) ^ 3) * (41 / (Real.sqrt a) ^ 3) :=
      mul_le_mul_of_nonneg_left hexp hp
    _ = gaussianTimeEnvelope y h := by
      unfold gaussianTimeEnvelope gaussianEnvelopeMass
      rw [ha', Real.sqrt_mul hh.le, mul_pow]
      dsimp [C]
      ring

private theorem gaussianTimeEnvelope_spec {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) :
    AbsolutelyContinuousOnInterval (gaussianTimeEnvelope y) 0 δ ∧
      AntitoneOn (gaussianTimeEnvelope y) (Icc 0 δ) ∧ 0 ≤ gaussianTimeEnvelope y δ ∧
      (∫ h in (0 : ℝ)..δ, gaussianTimeEnvelope y h) ≤ gaussianEnvelopeMass := by
  let C := gaussianEnvelopeMass
  have hC : 0 ≤ C := by dsimp [C, gaussianEnvelopeMass]; positivity
  let P := fun h ↦ -(C * y) * (Real.sqrt (h + y ^ 2))⁻¹
  have hroot (h : ℝ) (hh : 0 ≤ h) : 0 < Real.sqrt (h + y ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hh (by positivity))
  have hargs (h : ℝ) (hh : 0 ≤ h) : 0 < h + y ^ 2 := add_pos_of_nonneg_of_pos hh (by positivity)
  have hArgSmooth (h : ℝ) (hh : 0 ≤ h) : ContDiffAt ℝ 1 (fun t ↦ Real.sqrt (t + y ^ 2)) h :=
    (Real.contDiffAt_sqrt (hargs h hh).ne').comp h
      (show ContDiffAt ℝ 1 (fun t : ℝ ↦ t + y ^ 2) h by fun_prop)
  have hP (h : ℝ) (hh : 0 ≤ h) : HasDerivAt P (gaussianTimeEnvelope y h) h := by
    have ha : HasDerivAt (fun t ↦ Real.sqrt (t + y ^ 2)) (1 / (2 * Real.sqrt (h + y ^ 2))) h := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (Real.hasDerivAt_sqrt (hargs h hh).ne').comp h ((hasDerivAt_id h).add_const (y ^ 2))
    have h := (ha.inv (hroot h hh).ne').const_mul (-(C * y))
    refine h.congr_deriv ?_
    unfold gaussianTimeEnvelope C
    ring
  have hW : AbsolutelyContinuousOnInterval (gaussianTimeEnvelope y) 0 δ := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hδ.le]
    intro h hh
    have hd := (hArgSmooth h hh.1).pow 3
    have hden : 2 * Real.sqrt (h + y ^ 2) ^ 3 ≠ 0 := by have := hroot h hh.1; positivity
    exact ((contDiffAt_const (c := gaussianEnvelopeMass * y)).div
      ((contDiffAt_const (c := (2 : ℝ))).mul hd) hden).contDiffWithinAt
  refine ⟨hW, ?_, by unfold gaussianTimeEnvelope gaussianEnvelopeMass; positivity, ?_⟩
  · intro u hu v hv huv
    unfold gaussianTimeEnvelope
    apply div_le_div_of_nonneg_left (mul_nonneg hC hy.le) (by have := hroot u hu.1; positivity)
    gcongr
  · have hPcont : ContinuousOn P (Icc 0 δ) := fun h hh ↦ (hP h hh.1).continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ.le hPcont
      (fun h hh ↦ hP h hh.1.le) (hW.continuousOn.intervalIntegrable)]
    have hP₀ : P 0 = -C := by
      dsimp [P]
      rw [zero_add, Real.sqrt_sq hy.le]
      field_simp [hy.ne']
    have hPδ : P δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg hC hy.le)) (by positivity)
    rw [hP₀]
    linarith

/-- At a fixed positive spatial argument, the time weight preserves
interval integrability on nonnegative elapsed times. -/
theorem intervalIntegrable_gaussianTimeWeight_mul {f : ℝ → ℝ} {y a b : ℝ}
    (hy : 0 < y) (ha : 0 ≤ a) (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun h ↦ gaussianTimeWeight y h * f h) volume a b := by
  have hW := (gaussianTimeEnvelope_spec hy (hy.trans_le (le_max_left y b))).1.continuousOn
  have hW' : ContinuousOn (gaussianTimeEnvelope y) (uIcc a b) := hW.mono (by
    rw [uIcc_of_le hab, uIcc_of_le (hy.le.trans (le_max_left y b))]
    exact Icc_subset_Icc ha (le_max_right _ _))
  have hD := hf.norm.continuousOn_mul hW'
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hf hD ⊢
  have hK : Measurable (gaussianTimeWeight y) := by unfold gaussianTimeWeight heatGaussian; fun_prop
  refine hD.mono' (hK.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
  have hh' := ha.trans_lt hh.1
  rw [norm_mul, Real.norm_eq_abs (gaussianTimeWeight y h), abs_of_nonneg (gaussianTimeWeight_nonneg hy.le hh'.le)]
  exact mul_le_mul_of_nonneg_right (gaussianTimeWeight_le_envelope hy hh') (norm_nonneg _)

private theorem integral_gaussianTimeWeight_mul_le {f : ℝ → ℝ} {y δ ε : ℝ}
    (hy : 0 < y) (hδ : 0 < δ) (hε : 0 ≤ ε) (hf : IntervalIntegrable f volume 0 δ)
    (hf₀ : ∀ h ∈ Ioo 0 δ, 0 ≤ f h)
    (hfbound : ∀ t ∈ Icc 0 δ, (∫ h in (0 : ℝ)..t, f h) ≤ ε * t) :
    (∫ h in (0 : ℝ)..δ, gaussianTimeWeight y h * f h) ≤ ε * gaussianEnvelopeMass := by
  obtain ⟨hW, hWa, hWδ, hWI⟩ := gaussianTimeEnvelope_spec hy hδ
  have hfi := intervalIntegrable_gaussianTimeWeight_mul hy le_rfl hδ.le hf
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo hδ.le hfi (hf.continuousOn_mul hW.continuousOn)
    (fun h hh ↦ mul_le_mul_of_nonneg_right (gaussianTimeWeight_le_envelope hy hh.1) (hf₀ h hh))
  exact hle.trans ((integral_mul_le_of_initial_integral_le hδ hf hW hWa hWδ hfbound).trans
    (mul_le_mul_of_nonneg_left hWI hε))

/-- A nonnegative integrand whose means on initial intervals vanish has a
vanishing integral against the concentrating Gaussian time weights. -/
theorem tendsto_integral_gaussianTimeWeight_of_initial_means {f : ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) (hf : IntervalIntegrable f volume 0 s) (hf₀ : ∀ h ∈ Ioo 0 s, 0 ≤ f h)
    (hmean : ∀ ε > 0, ∃ δ ∈ Ioc 0 s,
      ∀ t ∈ Icc 0 δ, (∫ h in (0 : ℝ)..t, f h) ≤ ε * t) :
    Tendsto (fun y : ℝ ↦ ∫ h in (0 : ℝ)..s, gaussianTimeWeight y h * f h)
      (𝓝[>] 0) (𝓝 0) := by
  have hM : 0 ≤ gaussianEnvelopeMass := by unfold gaussianEnvelopeMass; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε' := ε / (2 * (gaussianEnvelopeMass + 1))
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  have hεM : ε' * gaussianEnvelopeMass < ε / 2 := by
    calc
      _ < ε' * (gaussianEnvelopeMass + 1) := mul_lt_mul_of_pos_left (by linarith) hε'
      _ = _ := by dsimp [ε']; field_simp [show gaussianEnvelopeMass + 1 ≠ 0 by positivity]
  obtain ⟨δ, hδ, hmean'⟩ := hmean ε' hε'
  have hδmem : δ ∈ uIcc (0 : ℝ) s := by rw [uIcc_of_le hs.le]; exact ⟨hδ.1.le, hδ.2⟩
  have hI₁ := hf.mono_set (uIcc_subset_uIcc_left hδmem)
  have hI₂ := hf.mono_set (uIcc_subset_uIcc_right hδmem)
  let C := gaussianEnvelopeMass / (2 * (Real.sqrt δ) ^ 3)
  have hC0 : 0 ≤ C := by dsimp [C]; have := hδ.1; positivity
  have hFar : Tendsto (fun y : ℝ ↦ (y * C) * ∫ h in δ..s, f h) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ ↦ (y * C) * ∫ h in δ..s, f h) := by fun_prop
    simpa using (hc.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
  filter_upwards [self_mem_nhdsWithin, hFar (Iio_mem_nhds (show 0 < ε / 2 by positivity))]
    with y hy hyF
  have hN := integral_gaussianTimeWeight_mul_le hy hδ.1 hε'.le hI₁
    (fun h hh ↦ hf₀ h ⟨hh.1, hh.2.trans_le hδ.2⟩) hmean'
  have hY₂ := intervalIntegrable_gaussianTimeWeight_mul hy hδ.1.le hδ.2 hI₂
  have hR : (∫ h in δ..s, gaussianTimeWeight y h * f h) ≤ (y * C) * ∫ h in δ..s, f h := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hδ.2 hY₂ (hI₂.const_mul (y * C))
    intro h hh
    have hh' := hδ.1.trans hh.1
    apply mul_le_mul_of_nonneg_right _ (hf₀ h ⟨hh', hh.2⟩)
    refine (gaussianTimeWeight_le_envelope hy hh').trans ?_
    unfold gaussianTimeEnvelope C
    rw [show y * (gaussianEnvelopeMass / (2 * (Real.sqrt δ) ^ 3)) =
      gaussianEnvelopeMass * y / (2 * (Real.sqrt δ) ^ 3) by ring]
    apply div_le_div_of_nonneg_left (mul_nonneg hM hy.le) (by have := hδ.1; positivity)
    gcongr
    linarith [hh.1, sq_nonneg y]
  have hpos : 0 ≤ ∫ h in (0 : ℝ)..s, gaussianTimeWeight y h * f h := by
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_mono_on_of_le_Ioo hs.le intervalIntegrable_const
        (intervalIntegrable_gaussianTimeWeight_mul hy le_rfl hs.le hf)
        (fun h hh ↦ mul_nonneg (gaussianTimeWeight_nonneg hy.le hh.1.le) (hf₀ h hh))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_gaussianTimeWeight_mul hy le_rfl hδ.1.le hI₁) hY₂]
  change (y * C) * (∫ h in δ..s, f h) < ε / 2 at hyF
  linarith only [hN, hεM, hR, hyF]

/-- Gaussian time weights recover half the value of a function at a one-sided
Lebesgue point. The averaging premise only concerns the initial intervals. -/
theorem tendsto_integral_gaussianTimeWeight_at_lebesguePoint {g : ℝ → ℝ} {s L : ℝ}
    (hs : 0 < s) (hg : IntervalIntegrable g volume 0 s)
    (hmean : ∀ ε > 0, ∃ δ ∈ Ioc 0 s,
      ∀ t ∈ Icc 0 δ, (∫ h in (0 : ℝ)..t, |g h - L|) ≤ ε * t) :
    Tendsto (fun y : ℝ ↦ ∫ h in (0 : ℝ)..s, gaussianTimeWeight y h * g h)
      (𝓝[>] 0) (𝓝 (L / 2)) := by
  let f := fun h ↦ g h - L
  have hf : IntervalIntegrable f volume 0 s := hg.sub intervalIntegrable_const
  have hA := tendsto_integral_gaussianTimeWeight_of_initial_means hs hf.abs
    (fun _ _ ↦ abs_nonneg _) hmean
  have hT : Tendsto (fun y : ℝ ↦ ∫ h in (0 : ℝ)..s, gaussianTimeWeight y h * f h) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds] at hA ⊢
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, hA ε hε] with y hy hyA
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_integral_norm hs.le).trans_lt
    rw [intervalIntegral.integral_congr_Ioo_of_le hs.le (fun h hh ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianTimeWeight_nonneg hy.le hh.1.le)])]
    exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hyA)
  have hL := (tendsto_integral_gaussianTimeWeight hs).const_mul L
  have h := hT.add hL
  rw [zero_add, show L * (1 / 2) = L / 2 by ring] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (intervalIntegrable_gaussianTimeWeight_mul hy le_rfl hs.le hf)
      ((gaussianTimeWeight_integral_eq hy hs).1.const_mul L)]
  apply intervalIntegral.integral_congr
  intro h _
  unfold f
  ring

/-- Almost every point has the vanishing elapsed-time means of the
absolute difference needed for the Gaussian trace. -/
theorem ae_elapsed_initial_means {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) :
    ∀ᵐ s, ∀ T > 0, ∀ ε > 0, ∃ δ ∈ Ioc 0 T,
      ∀ t ∈ Icc 0 δ, (∫ h in (0 : ℝ)..t, |g (s - h) - g s|) ≤ ε * t := by
  filter_upwards [(vitaliFamily volume 1).ae_tendsto_average_norm_sub hg] with s hLeb
  intro T hT ε hε
  have hlim : Tendsto (fun q : ℝ ↦ average (volume.restrict (Icc q s)) (fun h ↦ ‖g h - g s‖))
      (𝓝[<] s) (𝓝 0) := hLeb.comp (Real.tendsto_Icc_vitaliFamily_left s)
  obtain ⟨u, hu, hsmall⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hlim (Iio_mem_nhds hε))
  change u < s at hu
  let δ := min T ((s - u) / 2)
  have hδ : 0 < δ := lt_min hT (by linarith)
  refine ⟨δ, ⟨hδ, min_le_left _ _⟩, ?_⟩
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht₀
  · simp
  have hq : s - t ∈ Ioo u s := by
    have ht' := ht.2.trans (min_le_right T ((s - u) / 2))
    exact ⟨by linarith, by linarith⟩
  have hlt : average (volume.restrict (Icc (s - t) s)) (fun h ↦ ‖g h - g s‖) < ε := hsmall hq
  have he : (∫ h in (0 : ℝ)..t, |g (s - h) - g s|) / t =
      average (volume.restrict (Icc (s - t) s)) (fun h ↦ ‖g h - g s‖) := by
    rw [intervalIntegral.integral_comp_sub_left (fun h ↦ |g h - g s|) s,
      sub_zero, intervalIntegral.integral_of_le hq.2.le]
    simp [average, integral_Icc_eq_integral_Ioc, Real.norm_eq_abs, Real.volume_Icc,
      sub_sub_cancel, ENNReal.toReal_ofReal ht₀.le, div_eq_mul_inv, mul_comm]
  exact ((div_lt_iff₀ ht₀).1 (he.trans_lt hlt)).le

end AmericanPut
