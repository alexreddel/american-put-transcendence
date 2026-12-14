import AmericanPut.Analysis.InitialContinuation
import AmericanPut.Analysis.PowerContinuation
import Mathlib.Analysis.Convex.PathConnected

/-!
# Continuation from a finite-cut approximation

The shifted Cauchy representations of the higher powers in the finite Taylor
identity extend the slit half-plane by one further unit of real depth.
-/

namespace AmericanPut

open Complex Filter MeasureTheory Set
open scoped Interval Topology

/-- The exponentially normalized gap approximated by a finite cut. -/
noncomputable def scaledGap (u : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (t : ℂ) * (u t : ℂ)

theorem norm_scaledGap_le {u : ℝ → ℝ} {M : ℝ}
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) {t : ℝ} (ht : 0 < t) :
    ‖scaledGap u t‖ ≤ M := by
  unfold scaledGap
  rw [norm_mul, norm_exp, ofReal_re, norm_real, Real.norm_eq_abs]
  calc
    _ ≤ Real.exp t * (M * Real.exp (-t)) :=
      mul_le_mul_of_nonneg_left (hdecay t ht) (Real.exp_nonneg t)
    _ = M := by rw [mul_comm M, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- The right-hand side of the finite Taylor identity with the nonlinear
terms represented by shifted Cauchy transforms and holomorphic errors. -/
noncomputable def continuedGapStep (p : Parameters) (u : ℝ → ℝ) (D : ℝ → ℂ)
    (J : ℕ) (s : ℂ) : ℂ :=
  continuedElementaryTransform p (Complex.sqrt s) +
    (∑ j ∈ Finset.Icc 2 J, gapTaylorWeight ((rho p : ℂ) + Complex.sqrt s) j *
      continuedPowerTransform (scaledGap u) D (j - 1) s) +
    continuedGapRemainder u J (rho p) (Complex.sqrt s)

theorem analyticOnNhd_continuedGapStep (p : Parameters) {u : ℝ → ℝ} {D : ℝ → ℂ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M L B C l A : ℝ} (J : ℕ)
    (hM : 0 ≤ M) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hD : Continuous D) (hD0 : ∀ x ≤ 0, D x = 0) (hL : 0 ≤ L) (hDL : ∀ x ≥ L, D x = 0)
    (hB : 1 ≤ B) (hMB : M ≤ B) (hC : 0 ≤ C) (hDB : ∀ t > 0, ‖densityLaplace D t‖ ≤ B)
    (herr : ∀ t > 0, ‖scaledGap u t - densityLaplace D t‖ ≤ C * Real.exp (-l * t))
    (hAJ : A ≤ J) (hAl : A ≤ l + 1) :
    AnalyticOnNhd ℂ (continuedGapStep p u D J) (slitHalfPlane A) := by
  have hF : Measurable (scaledGap u) := by unfold scaledGap; fun_prop
  intro s hs
  have hsqrt : AnalyticAt ℂ Complex.sqrt s := analyticAt_complexSqrt hs.2
  have hne : Complex.sqrt s ≠ -1 := by
    intro he
    have hp := complexSqrt_re_pos hs.2
    rw [he] at hp
    norm_num at hp
  have hElem := (analyticOnNhd_continuedElementaryTransform p _ hne).comp hsqrt
  have hRem : AnalyticAt ℂ (continuedGapRemainder u J (rho p) ∘ Complex.sqrt) s := by
    apply AnalyticAt.comp _ hsqrt
    apply analyticOnNhd_continuedGapRemainder J (rho p) hu hM hdecay
    change -(J : ℝ) < (Complex.sqrt s ^ (2 : ℕ)).re
    rw [complexSqrt_sq]
    exact (neg_le_neg hAJ).trans_lt hs.1
  have hSum : AnalyticAt ℂ (fun s : ℂ ↦
      ∑ j ∈ Finset.Icc 2 J, gapTaylorWeight ((rho p : ℂ) + Complex.sqrt s) j *
        continuedPowerTransform (scaledGap u) D (j - 1) s) s := by
    apply Finset.analyticAt_fun_sum
    intro j hj
    have hj1 : 1 ≤ j - 1 := by have h := (Finset.mem_Icc.mp hj).1; omega
    have hj1' : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast hj1
    have hErr := analyticOnNhd_laplacePowerError_density hF hD hL hDL hB hC
      (fun t ht ↦ (norm_scaledGap_le hdecay ht).trans hMB) hDB herr (j - 1)
    have hPow := analyticOnNhd_continuedPowerTransform hD hD0 hL hDL (j - 1) hErr
    have hmem : s ∈ {s : ℂ | -l < (s + (↑(j - 1) : ℂ)).re ∧
        s + (↑(j - 1) : ℂ) ∈ slitPlane} := by
      constructor
      · have hre : -A < s.re := hs.1
        change -l < (s + (↑(j - 1) : ℂ)).re
        rw [add_re, natCast_re]
        linarith
      · have hslit := hs.2
        rw [mem_slitPlane_iff, add_re, natCast_re, add_im, natCast_im, add_zero]
        rcases hslit with hp | hi
        · exact Or.inl (by positivity)
        · exact Or.inr hi
    have hWeight : AnalyticAt ℂ (fun t : ℂ ↦ gapTaylorWeight ((rho p : ℂ) + Complex.sqrt t) j) s := by
      unfold gapTaylorWeight
      fun_prop
    exact hWeight.mul (hPow _ hmem)
  exact (hElem.add hSum).add hRem

theorem continuedGapStep_eq_real (p : Parameters) {u : ℝ → ℝ} {D : ℝ → ℂ}
    (hu : Measurable u) {M L : ℝ} (hM : 0 ≤ M) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hD : Continuous D) (hDi : MeasureTheory.Integrable D) (hD0 : ∀ x ≤ 0, D x = 0)
    (hL : 0 ≤ L) (hDL : ∀ x ≥ L, D x = 0) {J : ℕ} (hJ : 1 ≤ J)
    (hEq : SatisfiesGapEquation p u) {s : ℝ} (hs : 1 < s) :
    continuedGapStep p u D J s = gapTransform u 1 s := by
  let x := Real.sqrt s
  have hx : 1 < x := (Real.lt_sqrt (by norm_num)).2 (by simpa using hs)
  have hsx : (x : ℂ) ^ 2 = (s : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (show 0 ≤ s by linarith))
  have hxs : Complex.sqrt (s : ℂ) = (x : ℂ) := complexSqrt_ofReal_nonneg (zero_lt_one.trans hs).le
  have hρ : (1 - (rho p : ℂ)) ≠ 0 := by exact_mod_cast (one_sub_rho_pos p).ne'
  have ha : (rho p : ℂ) + (x : ℂ) ≠ 0 := by
    have hr : 0 < rho p + x := by linarith [(rho_mem_Ioo p).1]
    exact_mod_cast hr.ne'
  have hbound (t : ℝ) (ht : 0 < t) : |u t| ≤ M :=
    (hdecay t ht).trans (mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr (by linarith)))
  have htaylor := gapTransform_eq_finite_expansion hu M hbound
    (show 1 < ((x : ℂ) ^ 2).re by simpa only [hsx, ofReal_re]) ha hρ J (hEq x hx)
  rw [hsx] at htaylor
  have hx1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx.ne'
  have hF : Measurable (scaledGap u) := by unfold scaledGap; fun_prop
  have hp (j : ℕ) (hj : 2 ≤ j) :
      continuedPowerTransform (scaledGap u) D (j - 1) s = gapTransform u j s := by
    have hRe : 0 < ((s : ℂ) + (↑(j - 1) : ℂ)).re := by
      rw [add_re, ofReal_re, natCast_re]
      positivity
    rw [continuedPowerTransform_eq hF hD hDi hD0 hL hDL (fun t ht ↦ norm_scaledGap_le hdecay ht)
      (j - 1) hRe]
    have hgap := (gapTransform_eq_shiftedLaplacePower u (j - 1) s).symm
    rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at hgap
    rw [show j - 1 + 1 = j by omega]
    exact hgap
  unfold continuedGapStep
  rw [hxs, continuedElementaryTransform_eq p hx1, continuedGapRemainder_eq u hJ ha, hsx]
  rw [htaylor]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [hp j (Finset.mem_Icc.mp hj).1]

theorem slitHalfPlane_mono {A B : ℝ} (h : A ≤ B) : slitHalfPlane A ⊆ slitHalfPlane B :=
  fun _ hs ↦ ⟨(neg_le_neg h).trans_lt hs.1, hs.2⟩

theorem isOpen_slitHalfPlane (A : ℝ) : IsOpen (slitHalfPlane A) :=
  (isOpen_lt continuous_const continuous_re).inter isOpen_slitPlane

theorem isPreconnected_slitHalfPlane {A : ℝ} (hA : 0 ≤ A) : IsPreconnected (slitHalfPlane A) := by
  have hmem : (1 : ℂ) ∈ slitHalfPlane A :=
    ⟨by change -A < (1 : ℂ).re; simp; linarith, Or.inl (by simp)⟩
  have hstar : StarConvex ℝ (1 : ℂ) (slitHalfPlane A) := by
    intro z hz a b ha hb hab
    by_cases hb0 : b = 0
    · subst b
      simp at hab
      simpa [hab] using hmem
    have hb' := lt_of_le_of_ne hb (Ne.symm hb0)
    have hre : -A < z.re := hz.1
    have hcoord : (a • (1 : ℂ) + b • z).re = a + b * z.re := by simp
    constructor
    · change -A < (a • (1 : ℂ) + b • z).re
      rw [hcoord]
      nlinarith [mul_lt_mul_of_pos_left hre hb', mul_nonneg ha (show 0 ≤ 1 + A by linarith)]
    · rw [mem_slitPlane_iff, hcoord]
      rcases hz.2 with hpos | hnonreal
      · exact Or.inl (by positivity)
      · exact Or.inr (by simpa [RCLike.smul_im] using mul_ne_zero hb0 hnonreal)
  exact (IsPathConnected.isConnected (hstar.isPathConnected hmem)).isPreconnected

/-- The identity theorem on a slit half-plane can be checked on the
initial positive real ray. -/
theorem eqOn_slitHalfPlane_of_eq_real {A : ℝ} (hA : 0 ≤ A) {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (slitHalfPlane A)) (hG : AnalyticOnNhd ℂ G (slitHalfPlane A))
    (heq : ∀ s : ℝ, 1 < s → F s = G s) : EqOn F G (slitHalfPlane A) := by
  have h₂ : (2 : ℂ) ∈ slitHalfPlane A :=
    ⟨by change -A < (2 : ℂ).re; norm_num; linarith, Or.inl (by norm_num)⟩
  exact eqOn_of_analyticOnNhd_of_eq_real_tail hF hG (isPreconnected_slitHalfPlane hA)
    (a := 2) (by simpa using h₂) (fun t ht ↦ heq t ((by norm_num : (1 : ℝ) < 2).trans ht))

/-- Compatible holomorphic continuations on all smaller slit half-planes
give a single continuation on their union. -/
theorem exists_slitContinuation_of_smaller {A₀ : ℝ} (hA₀ : 0 < A₀) (G : ℂ → ℂ)
    (hlocal : ∀ A ∈ Ico (0 : ℝ) A₀, ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (slitHalfPlane A) ∧ ∀ s : ℝ, 1 < s → F s = G s) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (slitHalfPlane A₀) ∧ ∀ s : ℝ, 1 < s → F s = G s := by
  classical
  let A (s : ℂ) := (max 0 (-s.re) + A₀) / 2
  have hdepth (s : ℂ) (hs : s ∈ slitHalfPlane A₀) : A s ∈ Ico 0 A₀ := by
    have hre : -A₀ < s.re := hs.1
    exact ⟨by dsimp [A]; positivity, by
      have hm : max 0 (-s.re) < A₀ := max_lt hA₀ (by linarith)
      dsimp [A]; linarith⟩
  have hmem (s : ℂ) (hs : s ∈ slitHalfPlane A₀) : s ∈ slitHalfPlane (A s) := by
    refine ⟨?_, hs.2⟩
    have hm : max 0 (-s.re) < A₀ := max_lt hA₀ (by linarith [show -A₀ < s.re from hs.1])
    have ht : -s.re ≤ max 0 (-s.re) := le_max_right _ _
    change -A s < s.re
    dsimp [A]
    linarith
  let F (a : ℝ) (ha : a ∈ Ico 0 A₀) := (hlocal a ha).choose
  have hF (a : ℝ) (ha : a ∈ Ico 0 A₀) : AnalyticOnNhd ℂ (F a ha) (slitHalfPlane a) :=
    (hlocal a ha).choose_spec.1
  have heq (a : ℝ) (ha : a ∈ Ico 0 A₀) (s : ℝ) (hs : 1 < s) : F a ha s = G s :=
    (hlocal a ha).choose_spec.2 s hs
  let H (s : ℂ) := if hs : s ∈ slitHalfPlane A₀ then F (A s) (hdepth s hs) s else 0
  refine ⟨H, ?_, ?_⟩
  · intro s hs
    let a := A s
    have ha : a ∈ Ico 0 A₀ := hdepth s hs
    have hsa : s ∈ slitHalfPlane a := hmem s hs
    have hlocal_eq : F a ha =ᶠ[𝓝 s] H := by
      filter_upwards [(isOpen_slitHalfPlane a).mem_nhds hsa] with w hw
      have hw₀ : w ∈ slitHalfPlane A₀ := slitHalfPlane_mono ha.2.le hw
      have hw' : w ∈ slitHalfPlane (min a (A w)) := by
        rcases le_total a (A w) with h | h
        · rwa [min_eq_left h]
        · rw [min_eq_right h]
          exact hmem w hw₀
      have hcomp := eqOn_slitHalfPlane_of_eq_real (le_min ha.1 (hdepth w hw₀).1)
        ((hF a ha).mono (slitHalfPlane_mono (min_le_left _ _)))
        ((hF (A w) (hdepth w hw₀)).mono (slitHalfPlane_mono (min_le_right _ _)))
        (fun t ht ↦ (heq a ha t ht).trans (heq (A w) (hdepth w hw₀) t ht).symm)
      have heval : H w = F (A w) (hdepth w hw₀) w := by simp [H, hw₀]
      rw [heval]
      exact hcomp hw'
    exact (hF a ha s hsa).congr hlocal_eq
  · intro s hs
    have hpos : 0 < s := by linarith
    have hs₀ : (s : ℂ) ∈ slitHalfPlane A₀ :=
      ⟨by change -A₀ < (s : ℂ).re; rw [ofReal_re]; linarith, Or.inl (by simpa using hpos)⟩
    have heval : H s = F (A s) (hdepth s hs₀) s := by simp [H, hs₀]
    rw [heval]
    exact heq (A s) (hdepth s hs₀) s hs

/-- Agreement at any argument up to the onset of the taper persists under
every ray convolution power. -/
theorem rayConvolutionPower_taperedDensity_eq {D : ℝ → ℂ} {l L : ℝ} (hlL : l < L)
    (hL : 0 ≤ L) (hD0 : ∀ x ≤ 0, D x = 0) (k : ℕ) {x : ℝ} (hx : x ≤ l) :
    rayConvolutionPower (taperedDensity D l L hL) k x = rayConvolutionPower D k x := by
  apply rayConvolutionPower_congr_at _ k
  intro y hy
  by_cases hy0 : y ≤ 0
  · rw [taperedDensity_eq_zero_of_nonpos (hD0 0 le_rfl) hL hy0, hD0 y hy0]
  · exact taperedDensity_eq_on_Icc hlL hL ⟨le_of_not_ge hy0, hy.trans hx⟩

/-- A finite-cut inversion error at any rate at least `l` gives a compactly
supported tapered approximation at rate `l`. The estimate extends to all
positive times using boundedness of the normalized gap and the compact cut. -/
theorem exists_taperedGap_error {u : ℝ → ℝ} {D : ℝ → ℂ} {l L M a C₀ : ℝ}
    (hM : 0 ≤ M) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hl : 0 ≤ l) (hlL : l < L) (hL : 0 ≤ L) (hD : ContinuousOn D (Icc 0 L)) (hD0 : D 0 = 0)
    (hla : l ≤ a) (hC₀ : 0 ≤ C₀)
    (hcut : ∀ t ≥ 2, ‖scaledGap u t - ∫ x in (0 : ℝ)..L, Complex.exp (-(t : ℂ) * x) * D x‖ ≤
      C₀ * Real.exp (-a * t)) :
    ∃ B ≥ (1 : ℝ), M ≤ B ∧ (∀ t > 0, ‖densityLaplace (taperedDensity D l L hL) t‖ ≤ B) ∧
      ∃ C ≥ (0 : ℝ), ∀ t > 0,
        ‖scaledGap u t - densityLaplace (taperedDensity D l L hL) t‖ ≤ C * Real.exp (-l * t) := by
  let D' := taperedDensity D l L hL
  let N := ∫ x in Ioi (0 : ℝ), ‖D' x‖
  have hN : 0 ≤ N := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hDi : Integrable D' := integrable_taperedDensity hlL hL hD hD0
  have hB (t : ℝ) (ht : 0 < t) : ‖densityLaplace D' t‖ ≤ N := norm_densityLaplace_le hDi ht.le
  refine ⟨1 + M + N, by linarith, by linarith, fun t ht ↦ (hB t ht).trans (by linarith), ?_⟩
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, hL⟩)
  let C := C₀ + K * L + (M + N) * Real.exp (l * 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  by_cases ht₂ : 2 ≤ t
  · let F := ∫ x in (0 : ℝ)..L, Complex.exp (-(t : ℂ) * x) * D x
    have h_taper : ‖F - densityLaplace D' t‖ ≤ (K * Real.exp (-l * t)) * L :=
      norm_taperedLaplace_sub_le hlL hL ht.le hD hK
    have h_exp : Real.exp (-a * t) ≤ Real.exp (-l * t) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hla ht.le]
    calc
      _ ≤ ‖scaledGap u t - F‖ + ‖F - densityLaplace D' t‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ C₀ * Real.exp (-l * t) + (K * Real.exp (-l * t)) * L :=
        add_le_add ((hcut t ht₂).trans (mul_le_mul_of_nonneg_left h_exp hC₀)) h_taper
      _ = (C₀ + K * L) * Real.exp (-l * t) := by ring
      _ ≤ C * Real.exp (-l * t) := by
        have hinc : 0 ≤ (M + N) * Real.exp (l * 2) := by positivity
        gcongr
        exact le_add_of_nonneg_right hinc
  · have h_exp : 1 ≤ Real.exp (l * (2 - t)) := Real.one_le_exp_iff.mpr
        (mul_nonneg hl (by linarith))
    calc
      _ ≤ ‖scaledGap u t‖ + ‖densityLaplace D' t‖ := norm_sub_le _ _
      _ ≤ M + N := add_le_add (norm_scaledGap_le hdecay ht) (hB t ht)
      _ ≤ (M + N) * Real.exp (l * (2 - t)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h_exp (add_nonneg hM hN)
      _ = ((M + N) * Real.exp (l * 2)) * Real.exp (-l * t) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ C * Real.exp (-l * t) := by
        have hinc : 0 ≤ C₀ + K * L := by positivity
        gcongr
        exact le_add_of_nonneg_left hinc

/-- One finite-cut approximation from (6) extends the original gap transform
to any slit depth up to one more than the taper onset. -/
theorem continuedGapStep_of_finiteCut (p : Parameters) {u : ℝ → ℝ} {D : ℝ → ℂ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M l L a C₀ A : ℝ} {J : ℕ}
    (hM : 0 ≤ M) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hl : 0 ≤ l) (hlL : l < L) (hL : 0 ≤ L) (hD : ContinuousOn D (Icc 0 L)) (hD0 : D 0 = 0)
    (hla : l ≤ a) (hC₀ : 0 ≤ C₀)
    (hcut : ∀ t ≥ 2, ‖scaledGap u t - ∫ x in (0 : ℝ)..L, Complex.exp (-(t : ℂ) * x) * D x‖ ≤
      C₀ * Real.exp (-a * t)) (hEq : SatisfiesGapEquation p u)
    (hJ : 1 ≤ J) (hAJ : A ≤ J) (hAl : A ≤ l + 1) :
    AnalyticOnNhd ℂ (continuedGapStep p u (taperedDensity D l L hL) J) (slitHalfPlane A) ∧
      ∀ s : ℝ, 1 < s → continuedGapStep p u (taperedDensity D l L hL) J s = gapTransform u 1 s := by
  obtain ⟨B, hB, hMB, hDB, C, hC, hError⟩ :=
    exists_taperedGap_error hM hdecay hl hlL hL hD hD0 hla hC₀ hcut
  have hcont := continuous_taperedDensity (l := l) hL hD
  have hzero (x : ℝ) (hx : x ≤ 0) := taperedDensity_eq_zero_of_nonpos (l := l) hD0 hL hx
  have hlarge (x : ℝ) (hx : L ≤ x) := taperedDensity_eq_zero_of_ge (D := D) hlL hL hx
  exact ⟨analyticOnNhd_continuedGapStep p humeas hu J hM hdecay hcont hzero hL hlarge
      hB hMB hC hDB hError hAJ hAl,
    fun s hs ↦ continuedGapStep_eq_real p humeas hM hdecay hcont (integrable_taperedDensity hlL hL hD hD0)
      hzero hL hlarge hJ hEq hs⟩

/-- The finite-cut estimates at every cut below integer depth `N` give
one holomorphic slit continuation to depth `N + 1`. -/
theorem exists_gapContinuation_succ_of_finiteCut (p : Parameters) {u : ℝ → ℝ} {D : ℝ → ℂ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hM : 0 ≤ M) (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hD : ∀ L ∈ Ioo (0 : ℝ) N, ContinuousOn D (Icc 0 L)) (hD0 : D 0 = 0)
    (hcut : ∀ L ∈ Ioo (0 : ℝ) N, ∀ ε ∈ Ioo (0 : ℝ) L,
      ∃ C ≥ (0 : ℝ), ∀ t ≥ 2,
        ‖scaledGap u t - ∫ x in (0 : ℝ)..L, Complex.exp (-(t : ℂ) * x) * D x‖ ≤
          C * Real.exp (-(L - ε) * t)) (hEq : SatisfiesGapEquation p u) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (slitHalfPlane (N + 1)) ∧
      ∀ s : ℝ, 1 < s → F s = gapTransform u 1 s := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  apply exists_slitContinuation_of_smaller (by positivity) (gapTransform u 1)
  intro A hA
  let l := (max (A - 1) 0 + N) / 2
  let L := (l + N) / 2
  let ε := (L - l) / 2
  have hm₀ : max (A - 1) 0 < (N : ℝ) := max_lt (by linarith [hA.2]) (by positivity)
  have hl₀ : 0 ≤ l := by dsimp [l]; positivity [le_max_right (A - 1) 0]
  have hlN : l < (N : ℝ) := by dsimp [l]; linarith
  have hlL : l < L := by dsimp [L]; linarith
  have hL : L ∈ Ioo (0 : ℝ) N := ⟨hl₀.trans_lt hlL, by dsimp [L]; linarith⟩
  have hε : ε ∈ Ioo (0 : ℝ) L := ⟨by dsimp [ε]; linarith, by dsimp [ε]; linarith [hL.1]⟩
  obtain ⟨C, hC, hcut'⟩ := hcut L hL ε hε
  refine ⟨continuedGapStep p u (taperedDensity D l L hL.1.le) (N + 1), ?_⟩
  apply continuedGapStep_of_finiteCut p humeas hu hM hdecay hl₀ hlL hL.1.le (hD L hL) hD0
    (a := L - ε) (by dsimp [ε]; linarith) hC hcut' hEq (by omega)
  · simpa only [Nat.cast_add, Nat.cast_one] using hA.2.le
  · dsimp [l]
    linarith [le_max_left (A - 1) 0]

/-- Large-height growth of the same continuation, uniform on any closed
substrip strictly inside its depth. -/
theorem exists_pow_bound_continuedGapStep (p : Parameters) {u : ℝ → ℝ} {D : ℝ → ℂ}
    {M B C l A : ℝ} (J : ℕ) (hM : 0 ≤ M) (hB : 1 ≤ B) (hMB : M ≤ B) (hC : 0 ≤ C)
    (hdecay : ∀ t > 0, 0 ≤ u t ∧ u t ≤ M * Real.exp (-t))
    (hDi : Integrable D) (hD0 : ∀ x ≤ 0, D x = 0) (hDB : ∀ t > 0, ‖densityLaplace D t‖ ≤ B)
    (herr : ∀ t > 0, ‖scaledGap u t - densityLaplace D t‖ ≤ C * Real.exp (-l * t))
    (hAJ : A < J) (hAl : A < l + 1) :
    ∃ K ≥ (0 : ℝ), ∀ s : ℂ, -A ≤ s.re → 1 ≤ |s.im| →
      ‖continuedGapStep p u D J s‖ ≤ K * (1 + ‖s‖) ^ J := by
  have hF (t : ℝ) (ht : 0 < t) : ‖scaledGap u t‖ ≤ B := by
    apply (norm_scaledGap_le ?_ ht).trans hMB
    intro x hx
    rw [abs_of_nonneg (hdecay x hx).1]
    exact (hdecay x hx).2
  let δ := l + 1 - A
  have hδ : 0 < δ := sub_pos.mpr hAl
  choose K hK hPow using fun k ↦ exists_bound_continuedPowerTransform hDi hD0 k hB hC hδ hF hDB herr
  let E := (mu p + (1 - rho p)⁻¹) * Real.exp (|rho p| * mu p)
  let R := (M ^ (J + 1) * Real.exp (|rho p| * M)) / ((J : ℝ) - A)
  let S := ∑ j ∈ Finset.Icc 2 J, K (j - 1)
  let V := 2 + |rho p|
  have hE : 0 ≤ E := by dsimp [E]; positivity [(mu_pos p).le, (one_sub_rho_pos p).le]
  have hR : 0 ≤ R := by dsimp [R]; positivity [sub_pos.mpr hAJ]
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ ↦ hK (j - 1))
  have hV : 0 ≤ V := by dsimp [V]; positivity
  refine ⟨(E + S + R) * V ^ J, by positivity, fun s hs hi ↦ ?_⟩
  let z := Complex.sqrt s
  let W := V * (1 + ‖s‖)
  have hW : 1 ≤ W := by
    have hV1 : 1 ≤ V := by dsimp [V]; linarith [abs_nonneg (rho p)]
    exact one_le_mul_of_one_le_of_one_le hV1 (by linarith [norm_nonneg s])
  have hWJ : 1 ≤ W ^ J := one_le_pow₀ hW
  have hslit : s ∈ slitPlane := Or.inr (abs_pos.mp (zero_lt_one.trans_le hi))
  have hz : 0 ≤ z.re := (complexSqrt_re_pos hslit).le
  have hzsq : z ^ (2 : ℕ) = s := complexSqrt_sq s
  have hznorm : ‖z‖ ≤ 1 + ‖s‖ := by
    have hn := congrArg (fun w : ℂ ↦ ‖w‖) hzsq
    rw [norm_pow] at hn
    nlinarith [sq_nonneg (‖z‖ - 1)]
  have ha : ‖(rho p : ℂ) + z‖ ≤ W := by
    calc
      _ ≤ ‖(rho p : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ ≤ |rho p| + (1 + ‖s‖) := by rw [norm_real, Real.norm_eq_abs]; linarith
      _ ≤ W := by dsimp [W, V]; nlinarith [mul_nonneg (abs_nonneg (rho p)) (norm_nonneg s)]
  have hWeight (j : ℕ) (hj : j ≤ J) : ‖gapTaylorWeight ((rho p : ℂ) + z) j‖ ≤ W ^ J := by
    have hd : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
    rw [gapTaylorWeight, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, norm_natCast]
    exact (div_le_self (by positivity) hd).trans
      ((pow_le_pow_left₀ (norm_nonneg _) ha _).trans (pow_le_pow_right₀ hW (by omega)))
  have hTerms : ‖∑ j ∈ Finset.Icc 2 J,
      gapTaylorWeight ((rho p : ℂ) + z) j * continuedPowerTransform (scaledGap u) D (j - 1) s‖ ≤ S * W ^ J := by
    refine (norm_sum_le _ _).trans ?_
    rw [show S * W ^ J = ∑ j ∈ Finset.Icc 2 J, K (j - 1) * W ^ J from Finset.sum_mul ..]
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    have hj' : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - 1 by omega)
    have hgap : δ ≤ (s + (↑(j - 1) : ℂ)).re + l := by rw [add_re, natCast_re]; dsimp [δ]; linarith
    rw [norm_mul, mul_comm (K (j - 1))]
    exact mul_le_mul (hWeight j hj₂) (hPow (j - 1) s hgap hi) (norm_nonneg _) (by positivity)
  have hRem : ‖continuedGapRemainder u J (rho p) z‖ ≤ R * W ^ J := by
    have hdz : (J : ℝ) - A ≤ (z ^ (2 : ℕ)).re + J := by rw [hzsq]; linarith
    have hp : 0 < (z ^ (2 : ℕ)).re + J := (sub_pos.mpr hAJ).trans_le hdz
    refine (norm_continuedGapRemainder_le J hz hp hM hdecay).trans ?_
    rw [show ((rho p : ℂ)).re = rho p by rfl]
    dsimp [R]
    rw [mul_comm (_ / _) (W ^ J), ← mul_div_assoc]
    apply div_le_div₀ (by positivity) _ (sub_pos.mpr hAJ) hdz
    rw [← mul_assoc]
    gcongr
  have hElem : ‖continuedElementaryTransform p z‖ ≤ E * W ^ J := by
    apply (norm_continuedElementaryTransform_le p hz (by simpa only [hzsq] using hi)).trans
    exact le_mul_of_one_le_right hE hWJ
  calc
    ‖continuedGapStep p u D J s‖ ≤ E * W ^ J + S * W ^ J + R * W ^ J :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hElem hTerms)) hRem)
    _ = _ := by rw [← add_mul, ← add_mul]; dsimp [W]; rw [mul_pow, ← mul_assoc]

end AmericanPut
