import AmericanPut.Analysis.ExponentialRemainder
import AmericanPut.Analysis.ImproperAnalytic
import AmericanPut.Analysis.Laplace

/-!
# Continuation of the finite Taylor remainder

The exponential remainder written as a segment integral removes the
apparent singularity at `ρ+z = 0`. Its extra decay in the gap gives the
domain `Re z² > -J`.
-/

namespace AmericanPut

open Set MeasureTheory

theorem analyticOnNhd_cexpRemainderFactor (J : ℕ) :
    AnalyticOnNhd ℂ (cexpRemainderFactor J) univ := by
  unfold cexpRemainderFactor
  exact analyticOnNhd_intervalIntegral isOpen_univ (by fun_prop)
    (fun _ _ _ _ ↦ by fun_prop)

/-- Integrand of the analytically continued remainder. -/
noncomputable def continuedRemainderIntegrand (u : ℝ → ℝ) (J : ℕ) (ρ z : ℂ) (t : ℝ) : ℂ :=
  laplaceWeight (z ^ 2) t * (-1 : ℂ) ^ (J + 1) * (ρ + z) ^ J * (u t : ℂ) ^ (J + 1) *
    cexpRemainderFactor J (-(ρ + z) * u t)

/-- Analytic representative of the remainder in (5). -/
noncomputable def continuedGapRemainder (u : ℝ → ℝ) (J : ℕ) (ρ z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), continuedRemainderIntegrand u J ρ z t

private theorem continuousOn_continuedRemainderIntegrand (u : ℝ → ℝ) (J : ℕ) (ρ : ℂ)
    (hu : ContinuousOn u (Ici 0)) :
    ContinuousOn (Function.uncurry (continuedRemainderIntegrand u J ρ))
      (univ ×ˢ Ici (0 : ℝ)) := by
  have hF := (analyticOnNhd_cexpRemainderFactor J).continuousOn
  have hF' : Continuous (cexpRemainderFactor J) := continuousOn_univ.mp hF
  have hU : ContinuousOn (fun p : ℂ × ℝ ↦ u p.2) (univ ×ˢ Ici (0 : ℝ)) :=
    hu.comp continuous_snd.continuousOn (fun _ h ↦ h.2)
  have hU' : ContinuousOn (fun p : ℂ × ℝ ↦ (u p.2 : ℂ)) (univ ×ˢ Ici (0 : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn hU
  have hW : ContinuousOn (fun p : ℂ × ℝ ↦ laplaceWeight (p.1 ^ 2) p.2)
      (univ ×ˢ Ici (0 : ℝ)) := by
    unfold laplaceWeight
    fun_prop
  have hA : ContinuousOn (fun p : ℂ × ℝ ↦ ρ + p.1) (univ ×ˢ Ici (0 : ℝ)) :=
    (continuous_const.add continuous_fst).continuousOn
  have hArg : ContinuousOn (fun p : ℂ × ℝ ↦ -(ρ + p.1) * (u p.2 : ℂ))
      (univ ×ˢ Ici (0 : ℝ)) := hA.neg.mul hU'
  have hSeg := hF'.comp_continuousOn hArg
  unfold continuedRemainderIntegrand Function.uncurry
  exact (((hW.mul continuousOn_const).mul (hA.pow J)).mul (hU'.pow (J + 1))).mul hSeg

private theorem analyticAt_continuedRemainderIntegrand (u : ℝ → ℝ) (J : ℕ) (ρ z : ℂ) (t : ℝ) :
    AnalyticAt ℂ (fun z ↦ continuedRemainderIntegrand u J ρ z t) z := by
  have hF : AnalyticAt ℂ (fun w ↦ cexpRemainderFactor J (-(ρ + w) * u t)) z :=
    ((analyticOnNhd_cexpRemainderFactor J) _ (mem_univ _)).comp (by fun_prop)
  unfold continuedRemainderIntegrand laplaceWeight
  fun_prop

private theorem norm_continuedRemainderIntegrand_le_of_factor {u : ℝ → ℝ} (J : ℕ)
    {ρ z : ℂ} {R M T t : ℝ}
    (hz : ‖ρ + z‖ ≤ R) (hu : |u t| ≤ M * Real.exp (-t))
    (hE : ‖cexpRemainderFactor J (-(ρ + z) * (u t : ℂ))‖ ≤ T) :
    ‖continuedRemainderIntegrand u J ρ z t‖ ≤
      R ^ J * M ^ (J + 1) * T * Real.exp (-((z ^ 2).re + J) * t) := by
  have hR₀ := (norm_nonneg (ρ + z)).trans hz
  have hMt := (abs_nonneg (u t)).trans hu
  have hpow : |u t| ^ (J + 1) ≤ (M * Real.exp (-t)) ^ (J + 1) :=
    pow_le_pow_left₀ (abs_nonneg _) hu _
  have hW : ‖laplaceWeight (z ^ 2) t‖ = Real.exp (-( (z ^ 2).re - 1) * t) := by
    simp [laplaceWeight, Complex.norm_exp, Complex.mul_re]
  unfold continuedRemainderIntegrand
  simp only [norm_mul, hW, norm_pow, norm_neg, norm_one, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ Real.exp (-((z ^ 2).re - 1) * t) * R ^ J *
          (M * Real.exp (-t)) ^ (J + 1) * T := by
      gcongr
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul,
        show -((z ^ 2).re + J) * t = -((z ^ 2).re - 1) * t + (J + 1 : ℕ) * -t by
          push_cast
          ring,
        Real.exp_add]
      ring

private theorem norm_continuedRemainderIntegrand_le {u : ℝ → ℝ} (J : ℕ)
    {ρ z : ℂ} {R M t : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (ht : 0 < t)
    (hz : ‖ρ + z‖ ≤ R) (hu : |u t| ≤ M * Real.exp (-t)) :
    ‖continuedRemainderIntegrand u J ρ z t‖ ≤
      R ^ J * M ^ (J + 1) * Real.exp (R * M) * Real.exp (-((z ^ 2).re + J) * t) := by
  let a := ρ + z
  have huM : |u t| ≤ M := hu.trans
    (mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr (by linarith)))
  have hc : (-(a) * (u t : ℂ)).re ≤ R * M := by
    calc
      _ ≤ ‖(-a) * (u t : ℂ)‖ := Complex.re_le_norm _
      _ = ‖a‖ * |u t| := by simp [Real.norm_eq_abs]
      _ ≤ R * M := mul_le_mul hz huM (abs_nonneg _) hR
  have hE := (norm_cexpRemainderFactor_le (-a * (u t : ℂ)) J).trans
    (Real.exp_le_exp.mpr (max_le (mul_nonneg hR hM) hc))
  exact norm_continuedRemainderIntegrand_le_of_factor J hz hu hE

/-- The normalized Taylor remainder of order `J` is holomorphic in
`Re(z²) > -J` whenever the gap is continuous with the required exponential bound. -/
theorem analyticOnNhd_continuedGapRemainder {u : ℝ → ℝ} (J : ℕ) (ρ : ℂ)
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    AnalyticOnNhd ℂ (continuedGapRemainder u J ρ) {z | -(J : ℝ) < (z ^ 2).re} := by
  let U := {z : ℂ | -(J : ℝ) < (z ^ 2).re}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  apply analyticOnNhd_integral_Ioi_of_local_bound hU
  · exact (continuousOn_continuedRemainderIntegrand u J ρ hu).mono (prod_mono_left (subset_univ _))
  · intro t _ z _
    exact analyticAt_continuedRemainderIntegrand u J ρ z t
  · intro K hKU hK
    by_cases hn : K.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hn
        (f := fun z : ℂ ↦ (z ^ 2).re + J) (by fun_prop)
      let δ := (z₀ ^ 2).re + J
      have hδ : 0 < δ := by
        have hc : -(J : ℝ) < (z₀ ^ 2).re := hKU hz₀
        dsimp [δ]; linarith
      obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
        (f := fun z : ℂ ↦ ρ + z) (by fun_prop)
      have hR₀ : 0 ≤ R := (norm_nonneg _).trans (hR z₀ hz₀)
      let C := R ^ J * M ^ (J + 1) * Real.exp (R * M)
      have hC : 0 ≤ C := by dsimp [C]; positivity
      refine ⟨fun t ↦ C * Real.exp (-δ * t),
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).const_mul C, ?_⟩
      intro z hz t ht
      have hδz : δ ≤ (z ^ 2).re + J := hmin hz
      exact (norm_continuedRemainderIntegrand_le J hR₀ hM ht (hR z hz) (hdecay t ht)).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hδz) ht.le)) hC)
    · exact ⟨0, integrable_zero _ _ _, fun z hz ↦ (hn ⟨z, hz⟩).elim⟩

private theorem cexp_partialSum_eq_gapTaylor (a : ℂ) (x : ℝ) {J : ℕ} (hJ : 1 ≤ J) :
    (∑ j ∈ Finset.range (J + 1), (-a * x) ^ j / (j.factorial : ℂ)) =
      1 - a * x + a * ∑ j ∈ Finset.Icc 2 J, gapTaylorWeight a j * (x : ℂ) ^ j := by
  classical
  have hs : Finset.range (J + 1) = insert 0 (insert 1 (Finset.Icc 2 J)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hs, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.mul_sum]
  simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one]
  simp only [sub_eq_add_neg, ← add_assoc, neg_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  unfold gapTaylorWeight
  rw [neg_pow, mul_pow]
  have hp : a ^ j = a ^ (j - 1) * a := by
    rw [← pow_succ, show j - 1 + 1 = j by omega]
  rw [hp]
  ring

private theorem continuedRemainderIntegrand_eq (u : ℝ → ℝ) {J : ℕ} (hJ : 1 ≤ J)
    {ρ z : ℂ} (ha : ρ + z ≠ 0) (t : ℝ) :
    continuedRemainderIntegrand u J ρ z t = laplaceWeight (z ^ 2) t *
      (Complex.exp (-(ρ + z) * u t) - 1 + (ρ + z) * u t -
        (ρ + z) * ∑ j ∈ Finset.Icc 2 J, gapTaylorWeight (ρ + z) j * (u t : ℂ) ^ j) / (ρ + z) := by
  let a := ρ + z
  have h := cexp_sub_partialSum (-a * u t) J
  rw [cexp_partialSum_eq_gapTaylor a (u t) hJ] at h
  have he : Complex.exp (-a * u t) - 1 + a * u t -
      a * ∑ j ∈ Finset.Icc 2 J, gapTaylorWeight a j * (u t : ℂ) ^ j =
      (-a * u t) ^ (J + 1) * cexpRemainderFactor J (-a * u t) := by
    rw [← h]
    ring
  change _ = laplaceWeight (z ^ 2) t * (Complex.exp (-a * u t) - 1 + a * u t -
      a * ∑ j ∈ Finset.Icc 2 J, gapTaylorWeight a j * (u t : ℂ) ^ j) / a
  rw [he, mul_pow, neg_pow, pow_succ a]
  unfold continuedRemainderIntegrand
  have ha' : a ≠ 0 := ha
  change laplaceWeight (z ^ 2) t * (-1 : ℂ) ^ (J + 1) * a ^ J * (u t : ℂ) ^ (J + 1) *
    cexpRemainderFactor J (-a * u t) = _
  field_simp [ha']

/-- Agreement with the original Taylor remainder wherever the original
denominator is nonzero. -/
theorem continuedGapRemainder_eq (u : ℝ → ℝ) {J : ℕ} (hJ : 1 ≤ J)
    {ρ z : ℂ} (ha : ρ + z ≠ 0) :
    continuedGapRemainder u J ρ z = gapTaylorRemainder u J (z ^ 2) (ρ + z) := by
  apply integral_congr_ae
  filter_upwards with t
  exact continuedRemainderIntegrand_eq u hJ ha t

private theorem integrableOn_continuedRemainderIntegrand {u : ℝ → ℝ} (J : ℕ) {ρ z : ℂ}
    (hu : Measurable u) {M : ℝ} (hM : 0 ≤ M) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hdepth : 0 < (z ^ 2).re + J) :
    IntegrableOn (continuedRemainderIntegrand u J ρ z) (Ioi 0) := by
  let a := ‖ρ + z‖
  let C := a ^ J * M ^ (J + 1) * Real.exp (a * M)
  have hI : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-((z ^ 2).re + J) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hdepth) 0).const_mul C
  have hcont : Continuous (cexpRemainderFactor J) :=
    continuousOn_univ.mp (analyticOnNhd_cexpRemainderFactor J).continuousOn
  refine hI.mono' (by unfold continuedRemainderIntegrand laplaceWeight; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_continuedRemainderIntegrand_le J (norm_nonneg _) hM ht le_rfl (hdecay t ht)

/-- The difference of successive Taylor remainders is the next transformed
power on the common domain of absolute convergence. -/
theorem continuedGapRemainder_sub_succ {u : ℝ → ℝ} {J : ℕ} (hJ : 1 ≤ J) {ρ z : ℂ}
    (hu : Measurable u) {M : ℝ} (hM : 0 ≤ M) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hdepth : 0 < (z ^ (2 : ℕ)).re + J) (ha : ρ + z ≠ 0) :
    continuedGapRemainder u J ρ z - continuedGapRemainder u (J + 1) ρ z =
      gapTaylorWeight (ρ + z) (J + 1) * gapTransform u (J + 1) (z ^ 2) := by
  have hi := integrableOn_continuedRemainderIntegrand J (ρ := ρ) hu hM hdecay hdepth
  have hdepth' : 0 < (z ^ (2 : ℕ)).re + (↑(J + 1) : ℝ) := by push_cast; linarith
  have hi' := integrableOn_continuedRemainderIntegrand (J + 1) (ρ := ρ) hu hM hdecay hdepth'
  have hs : Finset.Icc 2 (J + 1) = insert (J + 1) (Finset.Icc 2 J) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : J + 1 ∉ Finset.Icc 2 J := by simp
  unfold continuedGapRemainder gapTransform
  rw [← integral_sub hi hi', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [continuedRemainderIntegrand_eq u hJ ha, continuedRemainderIntegrand_eq u (by omega) ha,
    hs, Finset.sum_insert hnot]
  field_simp [ha]
  ring

/-- Polynomial growth of the continued remainder on the principal-root side.
On every smaller half-plane the last denominator has a positive lower bound. -/
theorem norm_continuedGapRemainder_le {u : ℝ → ℝ} (J : ℕ) {ρ z : ℂ}
    (hz : 0 ≤ z.re) (hdepth : 0 < (z ^ 2).re + J) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ t > 0, 0 ≤ u t ∧ u t ≤ M * Real.exp (-t)) :
    ‖continuedGapRemainder u J ρ z‖ ≤
      ‖ρ + z‖ ^ J * M ^ (J + 1) * Real.exp (|ρ.re| * M) / ((z ^ 2).re + J) := by
  let C := ‖ρ + z‖ ^ J * M ^ (J + 1) * Real.exp (|ρ.re| * M)
  let δ := (z ^ 2).re + J
  have hg : IntegrableOn (fun t ↦ C * Real.exp (-δ * t)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hdepth) 0).const_mul C
  have he : (∫ t in Ioi (0 : ℝ), C * Real.exp (-δ * t)) = C / δ := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hdepth)]
    simp only [mul_zero, Real.exp_zero, div_eq_mul_inv, inv_neg, neg_mul, mul_neg, neg_neg, one_mul]
    rfl
  rw [← show C / δ = _ from rfl, ← he, continuedGapRemainder]
  apply norm_integral_le_of_norm_le hg
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  obtain ⟨h₀, h₁⟩ := hu t ht
  have ht₀ : 0 < t := ht
  have hM' : u t ≤ M := h₁.trans
    (mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht₀.le)))
  have hr : (-(ρ + z) * (u t : ℂ)).re ≤ |ρ.re| * M := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.neg_re, Complex.add_re]
    have hc : -(ρ.re + z.re) ≤ |ρ.re| := by linarith [neg_le_abs ρ.re]
    exact mul_le_mul hc hM' h₀ (abs_nonneg _)
  apply norm_continuedRemainderIntegrand_le_of_factor J le_rfl
  · simpa [abs_of_nonneg h₀] using h₁
  · exact (norm_cexpRemainderFactor_le _ J).trans
      (Real.exp_le_exp.mpr (max_le (mul_nonneg (abs_nonneg _) hM) hr))

end AmericanPut
