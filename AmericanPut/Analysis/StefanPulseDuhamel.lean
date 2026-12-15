import AmericanPut.Analysis.HeatGaussianSemigroup
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Duhamel identity for a Gaussian source pulse

The heat convolution fixes the total elapsed time of each Gaussian
pulse. The intermediate time derivative acts only on the moving
coordinate and the killing factor.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Interval

set_option maxHeartbeats 800000 in
/-- A single moving Gaussian pulse satisfies the pure-heat Duhamel
identity with the time-dependent log-stock drift and killing term.
The first source time `r` may precede the initial Duhamel time `c`. -/
theorem stefanGaussian_pulse_eq_heatDuhamel {a g : ℝ → ℝ} {r c t : ℝ}
    (hrc : r ≤ c) (hct : c < t) (ha : ContinuousOn a (Icc c t))
    (hDiff : ∀ u ∈ Ioo c t, HasDerivAt a (g u) u)
    (hg : IntervalIntegrable g volume c t) (k y : ℝ) :
    stefanGaussian k (t - r) (y + a t - a r) =
      Real.exp (-k * (c - r)) * heatGaussian (t - r) (y + a c - a r + (k - 1) * (c - r)) +
        ∫ u in c..t,
          ((k - 1 + g u) * (∫ x : ℝ, deriv (heatGaussian (t - u)) (y - x) *
            stefanGaussian k (u - r) (x + a u - a r)) -
          k * (∫ x : ℝ, heatGaussian (t - u) (y - x) *
            stefanGaussian k (u - r) (x + a u - a r))) := by
  let H := t - r
  let Z (u : ℝ) := y + a u - a r + (k - 1) * (u - r)
  let E (u : ℝ) := Real.exp (-k * (u - r))
  let F (u : ℝ) := E u * heatGaussian H (Z u)
  let D (u : ℝ) := (E u * deriv (heatGaussian H) (Z u)) * (k - 1 + g u) -
    k * (E u * heatGaussian H (Z u))
  have hZ : ContinuousOn Z (Icc c t) := by
    unfold Z
    fun_prop
  have hE : Continuous E := by unfold E; fun_prop
  have hK : Continuous (heatGaussian H) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_heatGaussian_space H x).continuousAt
  have hKx : Continuous (deriv (heatGaussian H)) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_heatGaussian_space₂ H x).continuousAt
  have hF : ContinuousOn F (Icc c t) := hE.continuousOn.mul (hK.comp_continuousOn hZ)
  have hL : ContinuousOn (fun u ↦ E u * deriv (heatGaussian H) (Z u)) (Icc c t) :=
    hE.continuousOn.mul (hKx.comp_continuousOn hZ)
  have hDF (u : ℝ) (hu : u ∈ Ioo c t) : HasDerivAt F (D u) u := by
    have hZ' : HasDerivAt Z (g u + (k - 1)) u := by
      have hz := (((hDiff u hu).const_add y).sub_const (a r)).add
        (((hasDerivAt_id u).sub_const r).const_mul (k - 1))
      change HasDerivAt ((fun x ↦ y + a x - a r) + (fun x ↦ (k - 1) * (x - r))) _ u
      simpa only [id_eq, mul_one] using hz
    have hE' : HasDerivAt E (E u * (-k)) u := by
      simpa only [E, id_eq, mul_one] using (((hasDerivAt_id u).sub_const r).const_mul (-k)).exp
    have h := (hasDerivAt_heatGaussian_space H (Z u)).congr_deriv
      (hasDerivAt_heatGaussian_space H (Z u)).deriv.symm
    refine (hE'.mul (h.comp u hZ')).congr_deriv ?_
    simp only [Function.comp_apply, D]
    ring
  have hI : IntervalIntegrable D volume c t := by
    have hC : IntervalIntegrable (fun _ : ℝ ↦ k - 1) volume c t := intervalIntegrable_const
    have h₁ := (hC.add hg).continuousOn_mul (by simpa only [uIcc_of_le hct.le] using hL)
    have h₂ : IntervalIntegrable (fun u ↦ k * F u) volume c t :=
      (hF.intervalIntegrable_of_Icc hct.le).const_mul k
    exact h₁.sub h₂
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hct.le hF hDF hI
  have he : (∫ u in c..t, D u) = ∫ u in c..t,
      ((k - 1 + g u) * (∫ x : ℝ, deriv (heatGaussian (t - u)) (y - x) *
          stefanGaussian k (u - r) (x + a u - a r)) -
        k * (∫ x : ℝ, heatGaussian (t - u) (y - x) *
          stefanGaussian k (u - r) (x + a u - a r))) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hct.le
    intro u hu
    have hl : 0 < u - r := sub_pos.mpr (hrc.trans_lt hu.1)
    have hh : 0 < t - u := sub_pos.mpr hu.2
    have hz (x : ℝ) : x + a u - a r = x + (a u - a r) := by ring
    simp_rw [hz, integral_heatGaussian_stefanGaussian hh hl,
      integral_deriv_heatGaussian_stefanGaussian hh hl]
    have hlag : t - u + (u - r) = H := by dsimp [H]; ring
    have harg : y + (a u - a r + (k - 1) * (u - r)) = Z u := by dsimp [Z]; ring
    simp only [hlag, harg, D, E]
    ring
  rw [← he]
  change F t = F c + ∫ u in c..t, D u
  linarith only [hFTC]

set_option maxHeartbeats 800000 in
/-- A potential whose time singularity is proportional to the inverse
remaining time is integrable on the triangle, provided the source is
integrable and bounded near the final time. -/
theorem integrable_triangle_of_layer_bound {t C M : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (hM : 0 ≤ M) {g : ℝ → ℝ} (hg : IntegrableOn (fun r ↦ |g r|) (Ioc 0 t))
    (hlocal : ∀ r ∈ Ioc (t / 2) t, |g r| ≤ M) {F : ℝ → ℝ → ℝ}
    (hF : Measurable (fun q : ℝ × ℝ ↦ F q.1 q.2))
    (hbound : ∀ r ∈ Ioo 0 t, ∀ u ∈ Ioc r t,
      ‖F r u‖ ≤ (C / (t - r)) * |g r| * (1 + |g u|)) :
    Integrable (fun q : ℝ × ℝ ↦ if q.1 < q.2 then F q.1 q.2 else 0)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
  let G (q : ℝ × ℝ) := if q.1 < q.2 then F q.1 q.2 else 0
  let U (u : ℝ) := 1 + |g u|
  let J := ∫ u in Ioc 0 t, U u
  let B (r : ℝ) := (C / (t - r)) * |g r|
  let N := (C / (t / 2)) * J + C * (1 + M)
  have ht₂ : 0 < t / 2 := div_pos ht two_pos
  have hU : IntegrableOn U (Ioc 0 t) :=
    (integrableOn_const measure_Ioc_lt_top.ne : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) _).add hg
  have hU₀ (u : ℝ) : 0 ≤ U u := add_nonneg zero_le_one (abs_nonneg _)
  have hJ : 0 ≤ J := setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hU₀ u
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hGM : Measurable G := hF.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
  have hBM (r : ℝ) (hr : r ∈ Ioo 0 t) : 0 ≤ B r :=
    mul_nonneg (div_nonneg hC (sub_nonneg.mpr hr.2.le)) (abs_nonneg _)
  have hFM (r : ℝ) : Measurable (F r) := hF.comp measurable_prodMk_left
  have hFI (r : ℝ) (hr : r ∈ Ioo 0 t) : IntegrableOn (F r) (Ioc r t) := by
    refine ((hU.mono_set (Ioc_subset_Ioc_left hr.1.le)).const_mul (B r)).mono'
      (hFM r).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    exact hbound r hr u hu
  have hRow (r : ℝ) (hr : r ∈ Ioo 0 t) : IntegrableOn (fun u ↦ G (r, u)) (Ioc 0 t) := by
    refine (hU.const_mul (B r)).mono' (hGM.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    by_cases hru : r < u
    · simpa only [G, ite_eq_left hru] using hbound r hr u ⟨hru, hu.2⟩
    · simpa only [G, ite_eq_right hru, norm_zero] using mul_nonneg (hBM r hr) (hU₀ u)
  have hAE : ∀ᵐ r ∂volume.restrict (Ioc 0 t), r ∈ Ioo 0 t := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t)),
      (volume.restrict (Ioc 0 t)).ae_ne t] with r hr hne
    exact ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
  refine (integrable_prod_iff hGM.aestronglyMeasurable).2 ⟨hAE.mono hRow, ?_⟩
  refine (hg.const_mul N).mono' hGM.aestronglyMeasurable.norm.integral_prod_right' ?_
  filter_upwards [hAE] with r hr
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  by_cases hearly : r ≤ t / 2
  · have hden : t / 2 ≤ t - r := by linarith
    have hB : B r ≤ (C / (t / 2)) * |g r| :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC ht₂ hden) (abs_nonneg _)
    calc
      _ ≤ ∫ u in Ioc 0 t, ((C / (t / 2)) * |g r|) * U u := by
        refine setIntegral_mono_on (hRow r hr).norm (hU.const_mul _) measurableSet_Ioc fun u hu ↦ ?_
        calc
          ‖G (r, u)‖ ≤ B r * U u := by
            by_cases hru : r < u
            · simpa only [G, ite_eq_left hru] using hbound r hr u ⟨hru, hu.2⟩
            · simpa only [G, ite_eq_right hru, norm_zero] using mul_nonneg (hBM r hr) (hU₀ u)
          _ ≤ _ := mul_le_mul_of_nonneg_right hB (hU₀ u)
      _ = ((C / (t / 2)) * J) * |g r| := by rw [integral_const_mul]; dsimp [J]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hC (by linarith only [hM]))) (abs_nonneg _)
  · have hNorm : (fun u ↦ ‖G (r, u)‖) = (Ioi r).indicator (fun u ↦ ‖F r u‖) := by
      funext u
      simp [G, indicator_apply]
      split <;> simp_all
    have hi : Ioc 0 t ∩ Ioi r = Ioc r t := by
      ext u
      exact ⟨fun hu ↦ ⟨hu.2, hu.1.2⟩, fun hu ↦ ⟨⟨hr.1.trans hu.1, hu.2⟩, hu.1⟩⟩
    rw [hNorm, setIntegral_indicator measurableSet_Ioi, hi]
    calc
      _ ≤ ∫ _ in Ioc r t, B r * (1 + M) := by
        refine setIntegral_mono_on (hFI r hr).norm
          (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun u hu ↦ ?_
        exact (hbound r hr u hu).trans (mul_le_mul_of_nonneg_left
          (add_le_add_right (hlocal u ⟨(lt_of_not_ge hearly).trans hu.1, hu.2⟩) 1) (hBM r hr))
      _ = (C * (1 + M)) * |g r| := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hr.2.le, smul_eq_mul]
        dsimp [B]
        field_simp [(sub_pos.mpr hr.2).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg (div_nonneg hC ht₂.le) hJ)) (abs_nonneg _)

/-- The intermediate-time drift and killing contribution of a Gaussian
pulse, after convolution by the remaining pure heat kernel. -/
noncomputable def stefanPulseForcing (a g : ℝ → ℝ) (k t y r u : ℝ) : ℝ :=
  let z := y + a u - a r + (k - 1) * (u - r)
  Real.exp (-k * (u - r)) * ((k - 1 + g u) * deriv (heatGaussian (t - r)) z -
    k * heatGaussian (t - r) z)

theorem stefanPulseForcing_eq_convolution {a g : ℝ → ℝ} {k t y r u : ℝ}
    (hru : r < u) (hut : u < t) :
    stefanPulseForcing a g k t y r u =
      (k - 1 + g u) * (∫ x : ℝ, deriv (heatGaussian (t - u)) (y - x) *
          stefanGaussian k (u - r) (x + a u - a r)) -
        k * (∫ x : ℝ, heatGaussian (t - u) (y - x) *
          stefanGaussian k (u - r) (x + a u - a r)) := by
  have hz (x : ℝ) : x + a u - a r = x + (a u - a r) := by ring
  have hl := sub_pos.mpr hru
  have hh := sub_pos.mpr hut
  simp_rw [hz, integral_heatGaussian_stefanGaussian hh hl,
    integral_deriv_heatGaussian_stefanGaussian hh hl]
  have hlag : t - u + (u - r) = t - r := by ring
  have harg : y + (a u - a r + (k - 1) * (u - r)) = y + a u - a r + (k - 1) * (u - r) := by ring
  simp only [hlag, harg, stefanPulseForcing]
  ring

set_option maxHeartbeats 800000 in
/-- Integrability of the Gaussian pulse contributions on the triangle,
including the singular corner where both time variables approach maturity. -/
theorem integrable_stefanPulseForcing_layer_of_weight {a g f : ℝ → ℝ}
    (ha : Measurable a) (hgM : Measurable g) (hfM : Measurable f)
    {k t M : ℝ} (ht : 0 < t) (hk : 0 ≤ k) (hM : 0 ≤ M) (y : ℝ)
    (hg : IntegrableOn (fun r ↦ |g r|) (Ioc 0 t))
    (hf : IntegrableOn (fun r ↦ |f r|) (Ioc 0 t))
    (hlocal : ∀ r ∈ Ioc (t / 2) t, |g r| + |f r| ≤ M) :
    Integrable (fun q : ℝ × ℝ ↦ if q.1 < q.2 then stefanPulseForcing a g k t y q.1 q.2 * f q.1 else 0)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
  let C₀ := (Real.sqrt (4 * Real.pi))⁻¹
  let C := C₀ * (|k - 1| + 1 + k * Real.sqrt t)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have habs r : |(|g r| + |f r|)| = |g r| + |f r| :=
    abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsum : IntegrableOn (fun r ↦ |(|g r| + |f r|)|) (Ioc 0 t) := by
    rw [show (fun r ↦ |(|g r| + |f r|)|) = (fun r ↦ |g r|) + (fun r ↦ |f r|) by
      funext r
      exact habs r]
    exact hg.add hf
  refine integrable_triangle_of_layer_bound ht hC hM hsum (fun r hr ↦ ?_) (F := fun r u ↦
    stefanPulseForcing a g k t y r u * f r) ?_ ?_
  · simpa only [habs] using hlocal r hr
  · simp_rw [stefanPulseForcing, (hasDerivAt_heatGaussian_space _ _).deriv]
    unfold heatGaussian
    fun_prop
  · intro r hr u hu
    let h := t - r
    let z := y + a u - a r + (k - 1) * (u - r)
    have hh : 0 < h := sub_pos.mpr hr.2
    have hhT : h ≤ t := sub_le_self _ hr.1.le
    have hDr : ‖deriv (heatGaussian h) z‖ ≤ C₀ / h :=
      (Real.norm_eq_abs _).trans_le (abs_deriv_heatGaussian_le hh _)
    have hKr : ‖heatGaussian h z‖ ≤ C₀ * (Real.sqrt t / h) := by
      have h₀ := stefanGaussian_le_of_time_le (k := 0) (h := h) (z + h) le_rfl hh le_rfl
      have h₁ : (Real.sqrt h)⁻¹ ≤ Real.sqrt t / h := by
        apply (le_div_iff₀ hh).mpr
        have hs := (Real.sqrt_pos.mpr hh).ne'
        calc
          _ = (Real.sqrt h)⁻¹ * (Real.sqrt h) ^ 2 :=
            congrArg ((Real.sqrt h)⁻¹ * ·) (Real.sq_sqrt hh.le).symm
          _ = Real.sqrt h := by field_simp [hs]
          _ ≤ _ := Real.sqrt_le_sqrt hhT
      rw [Real.norm_of_nonneg (heatGaussian_nonneg _ _)]
      apply le_trans _ (mul_le_mul_of_nonneg_left h₁ hC₀)
      simpa [stefanGaussian, C₀] using h₀
    have hExp : ‖Real.exp (-k * (u - r))‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hk (sub_nonneg.mpr hu.1.le))
    have hCoeff : ‖k - 1 + g u‖ ≤ (|k - 1| + 1) * (1 + |g u|) := by
      rw [Real.norm_eq_abs]
      apply (abs_add_le _ _).trans
      nlinarith only [mul_nonneg (abs_nonneg (k - 1)) (abs_nonneg (g u))]
    have h₁ : ‖(k - 1 + g u) * deriv (heatGaussian h) z‖ ≤
        ((|k - 1| + 1) * (1 + |g u|)) * (C₀ / h) := by
      rw [norm_mul]
      exact mul_le_mul hCoeff hDr (norm_nonneg _) (by positivity)
    have h₂ : ‖k * heatGaussian h z‖ ≤ k * (C₀ * (Real.sqrt t / h)) * (1 + |g u|) := by
      rw [norm_mul, Real.norm_of_nonneg hk]
      exact (mul_le_mul_of_nonneg_left hKr hk).trans
        (le_mul_of_one_le_right (by positivity) (by linarith only [abs_nonneg (g u)]))
    have hLocal : ‖stefanPulseForcing a g k t y r u‖ ≤ C / h * (1 + |g u|) := by
      unfold stefanPulseForcing
      change ‖Real.exp (-k * (u - r)) * ((k - 1 + g u) * deriv (heatGaussian h) z -
        k * heatGaussian h z)‖ ≤ _
      rw [norm_mul]
      calc
        _ ≤ ‖(k - 1 + g u) * deriv (heatGaussian h) z - k * heatGaussian h z‖ :=
          mul_le_of_le_one_left (norm_nonneg _) hExp
        _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by dsimp [C]; ring))
    rw [norm_mul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right hLocal (abs_nonneg _)).trans ?_
    rw [abs_of_nonneg (add_nonneg (abs_nonneg (g r)) (abs_nonneg (f r))),
      abs_of_nonneg (add_nonneg (abs_nonneg (g u)) (abs_nonneg (f u)))]
    calc
      _ = C / (t - r) * |f r| * (1 + |g u|) := by dsimp [h]; ring
      _ ≤ C / (t - r) * (|g r| + |f r|) * (1 + (|g u| + |f u|)) := by
        gcongr
        · exact le_add_of_nonneg_left (abs_nonneg _)
        · exact le_add_of_nonneg_right (abs_nonneg _)

/-- Pulse weights equal to the wall velocity give the unweighted layer estimate. -/
theorem integrable_stefanPulseForcing_layer {a g : ℝ → ℝ} (ha : Measurable a) (hgM : Measurable g)
    {k t M : ℝ} (ht : 0 < t) (hk : 0 ≤ k) (hM : 0 ≤ M) (y : ℝ)
    (hg : IntegrableOn (fun r ↦ |g r|) (Ioc 0 t))
    (hlocal : ∀ r ∈ Ioc (t / 2) t, |g r| ≤ M) :
    Integrable (fun q : ℝ × ℝ ↦ if q.1 < q.2 then stefanPulseForcing a g k t y q.1 q.2 * g q.1 else 0)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) :=
  integrable_stefanPulseForcing_layer_of_weight ha hgM hgM ht hk (M := M + M)
    (add_nonneg hM hM) y hg hg (fun r hr ↦ add_le_add (hlocal r hr) (hlocal r hr))

/-- Fubini on the triangular time region occupied by source pulses. -/
theorem intervalIntegral_triangle_swap {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hI : Integrable (fun q : ℝ × ℝ ↦ if q.1 < q.2 then F q.1 q.2 else 0)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b)))) :
    (∫ r in a..b, ∫ u in r..b, F r u) = ∫ u in a..b, ∫ r in a..u, F r u := by
  let G (q : ℝ × ℝ) := if q.1 < q.2 then F q.1 q.2 else 0
  have hswap := integral_integral_swap (f := fun r u ↦ G (r, u)) hI
  simp only [intervalIntegral.integral_of_le hab]
  calc
    _ = ∫ r in Ioc a b, ∫ u in Ioc a b, G (r, u) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      change (∫ u in r..b, F r u) = ∫ u in Ioc a b, G (r, u)
      have hG : (fun u ↦ G (r, u)) = (Ioi r).indicator (F r) := by
        funext u
        rfl
      rw [intervalIntegral.integral_of_le hr.2, hG, setIntegral_indicator measurableSet_Ioi]
      have hi : Ioc a b ∩ Ioi r = Ioc r b := by
        ext u
        exact ⟨fun hu ↦ ⟨hu.2, hu.1.2⟩, fun hu ↦ ⟨⟨hr.1.trans hu.1, hu.2⟩, hu.1⟩⟩
      rw [hi]
    _ = ∫ u in Ioc a b, ∫ r in Ioc a b, G (r, u) := hswap
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      change (∫ r in Ioc a b, G (r, u)) = ∫ r in a..u, F r u
      have hG : (fun r ↦ G (r, u)) = (Iio u).indicator (fun r ↦ F r u) := by
        funext r
        rfl
      rw [hG, setIntegral_indicator measurableSet_Iio, intervalIntegral.integral_of_le hu.1.le,
        integral_Ioc_eq_integral_Ioo]
      have hi : Ioc a b ∩ Iio u = Ioo a u := by
        ext r
        exact ⟨fun hr ↦ ⟨hr.1.1, hr.2⟩, fun hr ↦ ⟨⟨hr.1, hr.2.le.trans hu.2⟩, hr.2⟩⟩
      rw [hi]

end AmericanPut
