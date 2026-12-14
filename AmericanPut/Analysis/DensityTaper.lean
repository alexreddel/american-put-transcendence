import AmericanPut.Analysis.LaplaceAnalytic
import AmericanPut.Analysis.ShiftSums
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tapered compact densities and convolution powers

A piecewise linear cutoff retains the density through a chosen interior point and
vanishes at the outer endpoint. Projection to the original interval makes the
extension globally Hölder. Convolution powers preserve the Hölder exponent.
-/

open Complex Function MeasureTheory Metric Set
open scoped Interval

namespace AmericanPut

/-- A linear taper equal to one up to `l` and to zero from `L` onward. -/
noncomputable def densityTaper (l L x : ℝ) : ℝ :=
  projIcc 0 1 zero_le_one ((L - x) / (L - l))

/-- Extend an interval density by projecting the argument and multiplying by the taper. -/
noncomputable def taperedDensity (D : ℝ → ℂ) (l L : ℝ) (hL : 0 ≤ L) (x : ℝ) : ℂ :=
  (densityTaper l L x : ℂ) * D (projIcc 0 L hL x)

theorem densityTaper_mem_Icc (l L x : ℝ) : densityTaper l L x ∈ Icc (0 : ℝ) 1 :=
  (projIcc 0 1 zero_le_one ((L - x) / (L - l))).property

@[simp] theorem densityTaper_eq_one {l L x : ℝ} (hlL : l < L) (hx : x ≤ l) :
    densityTaper l L x = 1 := by
  unfold densityTaper
  rw [projIcc_of_right_le]
  exact (le_div_iff₀ (sub_pos.mpr hlL)).mpr (by linarith)

@[simp] theorem densityTaper_eq_zero {l L x : ℝ} (hlL : l < L) (hx : L ≤ x) :
    densityTaper l L x = 0 := by
  unfold densityTaper
  rw [projIcc_of_le_left]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hlL.le)

theorem taperedDensity_eq_on_Icc {D : ℝ → ℂ} {l L : ℝ} (hlL : l < L) (hL : 0 ≤ L) :
    EqOn (taperedDensity D l L hL) D (Icc 0 l) := by
  intro x hx
  rw [taperedDensity, densityTaper_eq_one hlL hx.2, Complex.ofReal_one, one_mul,
    projIcc_of_mem hL ⟨hx.1, hx.2.trans hlL.le⟩]

theorem taperedDensity_eq_zero_of_nonpos {D : ℝ → ℂ} (hD0 : D 0 = 0) {l L : ℝ}
    (hL : 0 ≤ L) {x : ℝ} (hx : x ≤ 0) : taperedDensity D l L hL x = 0 := by
  rw [taperedDensity, projIcc_of_le_left hL hx]
  simp [hD0]

theorem taperedDensity_eq_zero_of_ge {D : ℝ → ℂ} {l L : ℝ} (hlL : l < L) (hL : 0 ≤ L)
    {x : ℝ} (hx : L ≤ x) : taperedDensity D l L hL x = 0 := by
  simp [taperedDensity, densityTaper_eq_zero hlL hx]

theorem taperedDensity_support {D : ℝ → ℂ} (hD0 : D 0 = 0) {l L : ℝ} (hlL : l < L)
    (hL : 0 ≤ L) : support (taperedDensity D l L hL) ⊆ Ioo 0 L := by
  intro x hx
  constructor
  · exact lt_of_not_ge (fun h ↦ hx (taperedDensity_eq_zero_of_nonpos hD0 hL h))
  · exact lt_of_not_ge (fun h ↦ hx (taperedDensity_eq_zero_of_ge hlL hL h))

private theorem abs_projIcc_sub_le {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    |(projIcc a b hab x : ℝ) - (projIcc a b hab y : ℝ)| ≤ |x - y| := by
  have h := (LipschitzWith.projIcc hab).dist_le_mul x y
  change dist (projIcc a b hab x : ℝ) (projIcc a b hab y : ℝ) ≤ (1 : ℝ) * dist x y at h
  simpa [Real.dist_eq] using h

private theorem abs_densityTaper_sub_le {l L : ℝ} (hlL : l < L) (x y : ℝ) :
    |densityTaper l L x - densityTaper l L y| ≤ (L - l)⁻¹ * |x - y| := by
  calc
    _ ≤ |(L - x) / (L - l) - (L - y) / (L - l)| := abs_projIcc_sub_le zero_le_one _ _
    _ = _ := by
      rw [← sub_div, show L - x - (L - y) = -(x - y) by ring, abs_div, abs_neg,
        abs_of_pos (sub_pos.mpr hlL), div_eq_inv_mul]

/-- The taper preserves continuity of an interval density. -/
theorem continuous_taperedDensity {D : ℝ → ℂ} {l L : ℝ} (hL : 0 ≤ L)
    (hD : ContinuousOn D (Icc 0 L)) : Continuous (taperedDensity D l L hL) := by
  have hπ := (LipschitzWith.projIcc hL).continuous.subtype_val
  have hχ : Continuous (densityTaper l L) := by
    have hcont : Continuous (fun x : ℝ ↦ (L - x) / (L - l)) := by fun_prop
    exact ((LipschitzWith.projIcc zero_le_one).continuous.comp hcont).subtype_val
  have hDc : Continuous (fun x : ℝ ↦ D (projIcc 0 L hL x)) := continuousOn_univ.mp
    (hD.comp hπ.continuousOn (fun x _ ↦ (projIcc 0 L hL x).property))
  exact (continuous_ofReal.comp hχ).mul hDc

/-- The absolute bound of a density is preserved by the taper. -/
theorem norm_taperedDensity_le {D : ℝ → ℂ} {l L M : ℝ} (hL : 0 ≤ L)
    (hM : ∀ x ∈ Icc 0 L, ‖D x‖ ≤ M) (x : ℝ) : ‖taperedDensity D l L hL x‖ ≤ M := by
  rw [taperedDensity, norm_mul, Complex.norm_real, Real.norm_of_nonneg (densityTaper_mem_Icc l L x).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (densityTaper_mem_Icc l L x).2).trans
    (hM _ (projIcc 0 L hL x).property)

/-- A bounded Hölder density on the original interval gives a globally Hölder tapered density. -/
theorem taperedDensity_holder {D : ℝ → ℂ} {l L M B α : ℝ} (hlL : l < L) (hL : 0 ≤ L)
    (hα : 0 < α) (hα1 : α ≤ 1) (hB : 0 ≤ B)
    (hM : ∀ x ∈ Icc 0 L, ‖D x‖ ≤ M)
    (hD : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, ‖D x - D y‖ ≤ B * |x - y| ^ α) :
    ∃ C ≥ (0 : ℝ), ∀ x y : ℝ, ‖taperedDensity D l L hL x - taperedDensity D l L hL y‖ ≤
      C * |x - y| ^ α := by
  let N := max 1 (L - l)⁻¹
  have hN : 1 ≤ N := le_max_left _ _
  have hM0 := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr hL))
  refine ⟨N * M + B, by positivity, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst y
    rw [sub_self, norm_zero]
    positivity
  have hdist : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hχ : |densityTaper l L x - densityTaper l L y| ≤ N * |x - y| ^ α := by
    by_cases hb : |x - y| ≤ 1
    · have hpow : |x - y| ≤ |x - y| ^ α := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hdist hb hα1
      calc
        _ ≤ (L - l)⁻¹ * |x - y| := abs_densityTaper_sub_le hlL x y
        _ ≤ _ := mul_le_mul (le_max_right _ _) hpow (abs_nonneg _) (by linarith)
    · have hpow : 1 ≤ |x - y| ^ α := Real.one_le_rpow (le_of_not_ge hb) hα.le
      have hb' : |densityTaper l L x - densityTaper l L y| ≤ 1 := by
        rw [abs_le]
        have hx := densityTaper_mem_Icc l L x
        have hy := densityTaper_mem_Icc l L y
        exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      exact hb'.trans (one_le_mul_of_one_le_of_one_le hN hpow)
  let p := fun x : ℝ ↦ (projIcc 0 L hL x : ℝ)
  let χ := fun x : ℝ ↦ (densityTaper l L x : ℂ)
  have hproj : ‖D (p x) - D (p y)‖ ≤ B * |x - y| ^ α :=
    (hD _ (projIcc 0 L hL x).property _ (projIcc 0 L hL y).property).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (abs_projIcc_sub_le hL x y) hα.le) hB)
  have hχ1 : ‖χ y‖ ≤ 1 := by
    dsimp only [χ]
    rw [Complex.norm_real, Real.norm_of_nonneg (densityTaper_mem_Icc l L y).1]
    exact (densityTaper_mem_Icc l L y).2
  change ‖χ x * D (p x) - χ y * D (p y)‖ ≤ _
  rw [show χ x * D (p x) - χ y * D (p y) =
    (χ x - χ y) * D (p x) + χ y * (D (p x) - D (p y)) by ring]
  calc
    _ ≤ ‖(χ x - χ y) * D (p x)‖ + ‖χ y * (D (p x) - D (p y))‖ := norm_add_le _ _
    _ ≤ (N * |x - y| ^ α) * M + 1 * (B * |x - y| ^ α) := by
      rw [norm_mul, norm_mul]
      apply add_le_add
      · exact mul_le_mul (by simpa only [χ, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          using hχ) (hM _ (projIcc 0 L hL x).property) (norm_nonneg _) (by positivity)
      · exact mul_le_mul hχ1 hproj (norm_nonneg _) zero_le_one
    _ = _ := by ring

private theorem rayConvolution_eq_convolution {f g : ℝ → ℂ}
    (hf0 : ∀ x ≤ 0, f x = 0) (hg0 : ∀ x ≤ 0, g x = 0) :
    rayConvolution f g = convolution f g (ContinuousLinearMap.mul ℝ ℂ) volume := by
  have hzero (F : ℝ → ℂ) (hF : ∀ x ≤ 0, F x = 0) : (Ioi (0 : ℝ)).indicator F = F := by
    ext x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hF x (le_of_not_gt hx)]
  rw [rayConvolution, posConvolution_eq_convolution_indicator f g _ volume, hzero f hf0, hzero g hg0]

private theorem integrable_rayConvolution_integrand {f g : ℝ → ℂ} (hf : Integrable f)
    (hg : Continuous g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (x : ℝ) :
    Integrable (fun v : ℝ ↦ f v * g (x - v)) := by
  exact hf.mul_bdd ((hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ hM (x - v))

private theorem norm_rayConvolution_le {f g : ℝ → ℂ}
    (hf0 : ∀ x ≤ 0, f x = 0) (hg0 : ∀ x ≤ 0, g x = 0)
    (hf : Integrable f) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (x : ℝ) :
    ‖rayConvolution f g x‖ ≤ (∫ v : ℝ, ‖f v‖) * M := by
  rw [rayConvolution_eq_convolution hf0 hg0, convolution_def, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hf.norm.mul_const M)
  exact Filter.Eventually.of_forall fun v ↦ by
    rw [ContinuousLinearMap.mul_apply', norm_mul]
    exact mul_le_mul_of_nonneg_left (hM (x - v)) (norm_nonneg _)

private theorem rayConvolution_holder_step {f g : ℝ → ℂ}
    (hf0 : ∀ x ≤ 0, f x = 0) (hg0 : ∀ x ≤ 0, g x = 0)
    (hf : Integrable f) (hg : Continuous g) {M B α : ℝ} (hM : ∀ x, ‖g x‖ ≤ M)
    (hG : ∀ x y : ℝ, ‖g x - g y‖ ≤ B * |x - y| ^ α) (x y : ℝ) :
    ‖rayConvolution f g x - rayConvolution f g y‖ ≤
      ((∫ v : ℝ, ‖f v‖) * B) * |x - y| ^ α := by
  rw [rayConvolution_eq_convolution hf0 hg0, convolution_def, convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  rw [← integral_sub (integrable_rayConvolution_integrand hf hg hM x)
    (integrable_rayConvolution_integrand hf hg hM y), mul_assoc, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hf.norm.mul_const _)
  filter_upwards with v
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [sub_sub_sub_cancel_right] using hG (x - v) (y - v))
    (norm_nonneg _)

/-- All convolution powers preserve the zero extension to nonpositive arguments. -/
theorem rayConvolutionPower_eq_zero_of_nonpos {D : ℝ → ℂ} (hD0 : ∀ x ≤ 0, D x = 0)
    (k : ℕ) {x : ℝ} (hx : x ≤ 0) : rayConvolutionPower D k x = 0 := by
  cases k with
  | zero => exact hD0 x hx
  | succ k => exact rayConvolution_apply_of_nonpos _ _ hx

/-- Integrability of powers of an integrable density supported on the positive ray. -/
theorem integrable_rayConvolutionPower {D : ℝ → ℂ} (hD : Integrable D)
    (hD0 : ∀ x ≤ 0, D x = 0) (k : ℕ) : Integrable (rayConvolutionPower D k) := by
  induction k with
  | zero => exact hD
  | succ k ih =>
    rw [rayConvolutionPower, rayConvolution_eq_convolution hD0
      (fun _ hx ↦ rayConvolutionPower_eq_zero_of_nonpos hD0 k hx)]
    exact hD.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) ih

/-- Continuity of powers of a continuous density on the positive ray. -/
theorem continuous_rayConvolutionPower {D : ℝ → ℂ} (hD : Continuous D) (k : ℕ) :
    Continuous (rayConvolutionPower D k) := by
  induction k with
  | zero => exact hD
  | succ k ih => exact continuous_rayConvolution hD ih

/-- Convolution powers of a bounded, integrable Hölder density remain integrable and Hölder.
The pointwise and Hölder constants each grow by at most the integral of the absolute density
at every convolution. -/
theorem rayConvolutionPower_holder_growth {D : ℝ → ℂ} (hD : Continuous D) (hDi : Integrable D)
    (hD0 : ∀ x ≤ 0, D x = 0) {M B α : ℝ}
    (hM : ∀ x, ‖D x‖ ≤ M) (hB : ∀ x y : ℝ, ‖D x - D y‖ ≤ B * |x - y| ^ α) (k : ℕ) :
    let L1 := ∫ v : ℝ, ‖D v‖
    Integrable (rayConvolutionPower D k) ∧
      (∀ x : ℝ, ‖rayConvolutionPower D k x‖ ≤ L1 ^ k * M) ∧
      ∀ x y : ℝ, ‖rayConvolutionPower D k x - rayConvolutionPower D k y‖ ≤
        (L1 ^ k * B) * |x - y| ^ α := by
  let L1 := ∫ v : ℝ, ‖D v‖
  change Integrable (rayConvolutionPower D k) ∧
    (∀ x : ℝ, ‖rayConvolutionPower D k x‖ ≤ L1 ^ k * M) ∧
    ∀ x y : ℝ, ‖rayConvolutionPower D k x - rayConvolutionPower D k y‖ ≤
      (L1 ^ k * B) * |x - y| ^ α
  induction k with
  | zero =>
    exact ⟨hDi, by simpa only [rayConvolutionPower, pow_zero, one_mul] using hM,
      by simpa only [rayConvolutionPower, pow_zero, one_mul] using hB⟩
  | succ k ih =>
    obtain ⟨hKi, hKm, hKh⟩ := ih
    have hK0 := fun x hx ↦ rayConvolutionPower_eq_zero_of_nonpos hD0 k (x := x) hx
    refine ⟨?_, ?_, ?_⟩
    · rw [rayConvolutionPower, rayConvolution_eq_convolution hD0 hK0]
      exact hDi.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hKi
    · intro x
      have h := norm_rayConvolution_le hD0 hK0 hDi hKm x
      simpa only [rayConvolutionPower, pow_succ', mul_assoc] using h
    · intro x y
      have h := rayConvolution_holder_step hD0 hK0 hDi (continuous_rayConvolutionPower hD k) hKm hKh x y
      simpa only [rayConvolutionPower, pow_succ', mul_assoc] using h

/-- The power consisting of `k + 1` copies of a density supported in `(0,L)` is
supported within the corresponding sum of support intervals. -/
theorem rayConvolutionPower_eq_zero_of_ge {D : ℝ → ℂ} {L : ℝ}
    (hD : ∀ x, L ≤ x → D x = 0) (k : ℕ) {x : ℝ} (hx : ((k + 1 : ℕ) : ℝ) * L ≤ x) :
    rayConvolutionPower D k x = 0 := by
  induction k generalizing x with
  | zero => exact hD x (by simpa using hx)
  | succ k ih =>
    by_cases hpos : 0 < x
    · rw [rayConvolutionPower]
      simp only [rayConvolution, posConvolution, indicator_of_mem (mem_Ioi.mpr hpos),
        ContinuousLinearMap.mul_apply']
      have hzero (v : ℝ) : D v * rayConvolutionPower D k (x - v) = 0 := by
        by_cases hv : L ≤ v
        · rw [hD v hv, zero_mul]
        · have hb : ((k + 1 : ℕ) : ℝ) * L ≤ x - v := by
            push_cast at hx ⊢
            nlinarith [le_of_not_ge hv]
          rw [ih hb, mul_zero]
      simp only [hzero, intervalIntegral.integral_zero]
    · exact rayConvolution_apply_of_nonpos _ _ (le_of_not_gt hpos)

/-- A continuous interval density that vanishes at zero becomes integrable under the taper. -/
theorem integrable_taperedDensity {D : ℝ → ℂ} {l L : ℝ} (hlL : l < L) (hL : 0 ≤ L)
    (hD : ContinuousOn D (Icc 0 L)) (hD0 : D 0 = 0) : Integrable (taperedDensity D l L hL) :=
  (continuous_taperedDensity hL hD).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((taperedDensity_support hD0 hlL hL).trans Ioo_subset_Icc_self))

/-- A taper on `[l,L]` changes the Laplace representation only by an exponentially
small error of scale `exp(-l*t)`. -/
theorem norm_taperedLaplace_sub_le {D : ℝ → ℂ} {l L M t : ℝ} (hlL : l < L)
    (hL : 0 ≤ L) (ht : 0 ≤ t) (hD : ContinuousOn D (Icc 0 L))
    (hM : ∀ x ∈ Icc 0 L, ‖D x‖ ≤ M) :
    ‖(∫ x : ℝ in 0..L, Complex.exp (-(t : ℂ) * x) * D x) -
      oneSidedLaplace (taperedDensity D l L hL) (t : ℂ)‖ ≤ (M * Real.exp (-l * t)) * L := by
  have hM0 := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr hL))
  have hLap : oneSidedLaplace (taperedDensity D l L hL) (t : ℂ) =
      ∫ x : ℝ in 0..L, Complex.exp (-(t : ℂ) * x) * taperedDensity D l L hL x := by
    rw [oneSidedLaplace, intervalIntegral.integral_of_le hL, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : 0 < x
    · rw [indicator_of_mem (mem_Ioi.mpr hx)]
      by_cases hXL : x ≤ L
      · rw [indicator_of_mem (show x ∈ Ioc (0 : ℝ) L from ⟨hx, hXL⟩)]
      · rw [indicator_of_notMem (fun h : x ∈ Ioc (0 : ℝ) L ↦ hXL h.2),
          taperedDensity_eq_zero_of_ge hlL hL (lt_of_not_ge hXL).le, mul_zero]
    · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
        indicator_of_notMem (fun h : x ∈ Ioc (0 : ℝ) L ↦ hx h.1)]
  have hH : Continuous (fun x : ℝ ↦ Complex.exp (-(t : ℂ) * (x : ℂ))) := by fun_prop
  have hi : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (-(t : ℂ) * x) * D x) volume 0 L :=
    (hH.continuousOn.mul hD).intervalIntegrable_of_Icc hL
  have hit : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (-(t : ℂ) * x) * taperedDensity D l L hL x)
      volume 0 L := (hH.mul (continuous_taperedDensity hL hD)).intervalIntegrable 0 L
  rw [hLap, ← intervalIntegral.integral_sub hi hit]
  convert intervalIntegral.norm_integral_le_of_norm_le_const (C := M * Real.exp (-l * t)) ?_ using 1
  · rw [sub_zero, abs_of_nonneg hL]
  · intro x hx
    have hx' : x ∈ Icc (0 : ℝ) L := by
      rw [uIoc_of_le hL] at hx
      exact Ioc_subset_Icc_self hx
    change ‖Complex.exp (-(t : ℂ) * x) * D x -
      Complex.exp (-(t : ℂ) * x) * taperedDensity D l L hL x‖ ≤ M * Real.exp (-l * t)
    by_cases hxl : x ≤ l
    · rw [taperedDensity_eq_on_Icc hlL hL (show x ∈ Icc 0 l from ⟨hx'.1, hxl⟩), sub_self, norm_zero]
      positivity
    · rw [← mul_sub, norm_mul, norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      rw [mul_comm M]
      apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_nonneg _)
      · apply Real.exp_le_exp.mpr
        simp only [ofReal_re]
        nlinarith [mul_le_mul_of_nonneg_right (lt_of_not_ge hxl).le ht]
      · rw [taperedDensity, projIcc_of_mem hL hx']
        change ‖D x - (densityTaper l L x : ℂ) * D x‖ ≤ M
        rw [show D x - (densityTaper l L x : ℂ) * D x = (1 - (densityTaper l L x : ℂ)) * D x by ring,
          norm_mul, ← ofReal_one, ← ofReal_sub, Complex.norm_real]
        have hχ := densityTaper_mem_Icc l L x
        rw [Real.norm_of_nonneg (sub_nonneg.mpr hχ.2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 hχ.1)).trans (hM x hx')

end AmericanPut
