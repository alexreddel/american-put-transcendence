import AmericanPut.Analysis.PremiumStieltjesVelocity
import AmericanPut.Analysis.HeatGaussianSemigroup

/-!
# The stopping-side Stieltjes equation and the boundary modulus

Comparing two stopping prices bounds the Stieltjes variation on a dyadic
time interval. The resulting bounds can be summed toward the present time.
-/

namespace AmericanPut

open Analysis Filter MeasureTheory Set
open scoped Topology

private theorem heatGaussian_anti_of_nonneg {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hxy : x ≤ y) :
    heatGaussian t y ≤ heatGaussian t x := by
  unfold heatGaussian
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hx hxy 2)) (by positivity)

private noncomputable def dyadicGaussianConstant (H : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-((H + 1) ^ 2 / 2)) * (1 - Real.exp (-(3 / 4)))

private theorem dyadicGaussianConstant_pos (H : ℝ) : 0 < dyadicGaussianConstant H := by
  unfold dyadicGaussianConstant
  have h : Real.exp (-(3 / 4 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact mul_pos (by positivity) (sub_pos.mpr h)

private theorem heatGaussian_dyadic_diff_lower {H h u d : ℝ} (hh : 0 < h)
    (hu₁ : h / 2 ≤ u) (hu₂ : u ≤ h) (hd₁ : Real.sqrt h ≤ d)
    (hd₂ : d ≤ (H + 1) * Real.sqrt h) :
    dyadicGaussianConstant H / Real.sqrt h ≤
      heatGaussian u d - heatGaussian u (d + Real.sqrt h) := by
  let q := Real.sqrt h
  let A := ((d + q) ^ 2 - d ^ 2) / (4 * u)
  have hq : 0 < q := Real.sqrt_pos.mpr hh
  have hq₂ : q ^ 2 = h := Real.sq_sqrt hh.le
  have hu : 0 < u := (half_pos hh).trans_le hu₁
  have hd : 0 ≤ d := hq.le.trans hd₁
  have hA : (3 / 4 : ℝ) ≤ A := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * u)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (show q ≤ d from hd₁) hq.le, hq₂, hu₂]
  have hE : Real.exp (-((H + 1) ^ 2 / 2)) ≤ Real.exp (-(d ^ 2) / (4 * u)) := by
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (by positivity : 0 < 4 * u)]
    have hsq : d ^ 2 ≤ ((H + 1) * q) ^ 2 := pow_le_pow_left₀ hd hd₂ 2
    rw [mul_pow, hq₂] at hsq
    nlinarith only [hsq, mul_le_mul_of_nonneg_left hu₁ (sq_nonneg (H + 1))]
  have hS : ((Real.sqrt (4 * Real.pi)) * q)⁻¹ ≤ (Real.sqrt (4 * Real.pi * u))⁻¹ := by
    dsimp only [q]
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi)]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by gcongr))
  have hG : heatGaussian u (d + q) = heatGaussian u d * Real.exp (-A) := by
    unfold heatGaussian
    rw [mul_assoc (Real.sqrt (4 * Real.pi * u))⁻¹, ← Real.exp_add]
    congr 2
    unfold A
    ring
  change dyadicGaussianConstant H / q ≤ heatGaussian u d - heatGaussian u (d + q)
  rw [hG, ← mul_one_sub]
  calc
    _ = ((Real.sqrt (4 * Real.pi) * q)⁻¹ * Real.exp (-((H + 1) ^ 2 / 2))) *
        (1 - Real.exp (-(3 / 4))) := by
      unfold dyadicGaussianConstant
      rw [mul_inv_rev]
      ring
    _ ≤ _ := by
      have hLeft : (Real.sqrt (4 * Real.pi) * q)⁻¹ * Real.exp (-((H + 1) ^ 2 / 2)) ≤
          heatGaussian u d := mul_le_mul hS hE (Real.exp_nonneg _) (by positivity)
      have hRight := sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hA)) (1 : ℝ)
      exact mul_le_mul hLeft hRight (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
        (heatGaussian_nonneg _ _)

private theorem heatGaussian_diff_upper {ε t x y : ℝ} (hε : 0 < ε) (ht : ε ≤ t) (hxy : x ≤ y) :
    heatGaussian t x - heatGaussian t y ≤
      ((Real.sqrt (4 * Real.pi))⁻¹ / ε) * (y - x) := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := heatGaussian t) (fun z _ ↦ (hasDerivAt_heatGaussian_space t z).differentiableAt)
    (fun z _ ↦ (Real.norm_eq_abs _).trans_le ((abs_deriv_heatGaussian_le (hε.trans_le ht) z).trans
      (div_le_div_of_nonneg_left (by positivity) hε ht))) (mem_univ y) (mem_univ x)
  simp only [Real.norm_eq_abs, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)] at h
  exact (le_abs_self _).trans h

set_option maxHeartbeats 700000 in
private theorem cutoff_dyadic_shell_le {c w : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hmono : Monotone c) (hc : Continuous c) {ε H W L : ℝ}
    (hε : 0 < ε) (hH : 0 ≤ H) (hW : 0 < W) (hL : 0 ≤ L)
    (hHolder : ∀ s ≥ ε, ∀ t ≥ s, c t - c s ≤ H * Real.sqrt (t - s))
    (hweightNonneg : ∀ r > 0, 0 ≤ w r) (hweight : ∀ r ≥ ε, W ≤ w r)
    (hG : ∀ t ≥ ε, ∀ x > c t, ∀ y ≥ x, G t x - G t y ≤ L * (y - x))
    (hIdentity : ∀ t ≥ ε, ∀ x > c t,
      IntegrableOn (fun r ↦ w r * heatGaussian (t - r) (x - c r)) (Ioc 0 t)
        (continuousStieltjes c hmono hc).measure ∧
      (∫ r in Ioc 0 t, w r * heatGaussian (t - r) (x - c r)
        ∂(continuousStieltjes c hmono hc).measure) = G t x) :
    ∃ D ≥ (0 : ℝ), ∀ t h : ℝ, 0 < h → ε ≤ t - h →
      c (t - h / 2) - c (t - h) ≤ D * h := by
  let μ := (continuousStieltjes c hmono hc).measure
  let A := W * dyadicGaussianConstant H
  have hA : 0 < A := mul_pos hW (dyadicGaussianConstant_pos H)
  refine ⟨L / A, div_nonneg hL hA.le, fun t h hh ht ↦ ?_⟩
  let q := Real.sqrt h
  let x := c t + q
  let y := c t + 2 * q
  let I := Ioc (t - h) (t - h / 2)
  let F := fun z r ↦ w r * heatGaussian (t - r) (z - c r)
  let D := fun r ↦ F x r - F y r
  have hq : 0 < q := Real.sqrt_pos.mpr hh
  have hte : ε ≤ t := by linarith
  have hx : c t < x := by dsimp [x]; linarith
  have hy : c t < y := by dsimp [y]; linarith
  have hxy : y - x = q := by dsimp [x, y]; ring
  have hI : I ⊆ Ioc 0 t := fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨hFx, hFxEq⟩ := hIdentity t hte x hx
  obtain ⟨hFy, hFyEq⟩ := hIdentity t hte y hy
  have hD : IntegrableOn D (Ioc 0 t) μ := hFx.sub hFy
  have hD₀ (r : ℝ) (hr : r ∈ Ioc 0 t) : 0 ≤ D r := by
    dsimp [D, F]
    apply sub_nonneg.mpr
    apply mul_le_mul_of_nonneg_left _ (hweightNonneg r hr.1)
    apply heatGaussian_anti_of_nonneg (sub_nonneg.mpr hr.2)
    · exact sub_nonneg.mpr ((hmono hr.2).trans hx.le)
    · linarith
  have hDlow (r : ℝ) (hr : r ∈ I) : A / q ≤ D r := by
    have hr₀ := hI hr
    have hHalf : h / 2 ≤ t - r := by linarith [hr.2]
    have hFull : t - r ≤ h := by linarith [hr.1]
    have hLow : q ≤ x - c r := by dsimp [x]; linarith [hmono hr₀.2]
    have hHigh : x - c r ≤ (H + 1) * q := by
      have hholder := hHolder r (ht.trans hr.1.le) t hr₀.2
      have hS := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hFull) hH
      dsimp [x, q]
      linarith only [hholder, hS]
    have hK := heatGaussian_dyadic_diff_lower hh hHalf hFull hLow hHigh
    have hShift : y - c r = (x - c r) + q := by linarith
    dsimp [D, F]
    rw [← mul_sub, hShift]
    calc
      _ = W * (dyadicGaussianConstant H / q) := by unfold A; ring
      _ ≤ _ := mul_le_mul (hweight r (ht.trans hr.1.le)) hK
        (div_nonneg (dyadicGaussianConstant_pos H).le hq.le) (hweightNonneg r hr₀.1)
  have hMass : (A / q) * (c (t - h / 2) - c (t - h)) ≤ ∫ r in I, D r ∂μ := by
    have hi : IntegrableOn (fun _ : ℝ ↦ A / q) I μ := integrableOn_const (measure_Ioc_lt_top.ne)
    have hBound := setIntegral_mono_on hi (hD.mono_set hI) measurableSet_Ioc hDlow
    have hMeas : μ.real I = c (t - h / 2) - c (t - h) := by
      rw [measureReal_def]
      change ((continuousStieltjes c hmono hc).measure (Ioc (t - h) (t - h / 2))).toReal = _
      rw [StieltjesFunction.measure_Ioc, continuousStieltjes_apply, continuousStieltjes_apply,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hmono (by linarith)))]
    rw [setIntegral_const, smul_eq_mul, hMeas, mul_comm] at hBound
    exact hBound
  have hTot : (∫ r in I, D r ∂μ) ≤ ∫ r in Ioc 0 t, D r ∂μ :=
    setIntegral_mono_set hD (ae_restrict_of_forall_mem measurableSet_Ioc hD₀) (Eventually.of_forall hI)
  have hEq : (∫ r in Ioc 0 t, D r ∂μ) = G t x - G t y := by
    rw [show (∫ r in Ioc 0 t, D r ∂μ) = (∫ r in Ioc 0 t, F x r ∂μ) - ∫ r in Ioc 0 t, F y r ∂μ from
      integral_sub hFx hFy, hFxEq, hFyEq]
  have hBound := (hMass.trans hTot).trans_eq hEq
  have hUp := hG t hte x hx y (by linarith)
  rw [hxy] at hUp
  have hAlg : A * (c (t - h / 2) - c (t - h)) ≤ L * h := by
    have hh'' : A / q * (c (t - h / 2) - c (t - h)) ≤ L * q := by
      exact hBound.trans hUp
    rw [div_mul_eq_mul_div, div_le_iff₀ hq] at hh''
    exact hh''.trans_eq (by rw [mul_assoc, ← pow_two, show q ^ 2 = h from Real.sq_sqrt hh.le])
  rw [div_mul_eq_mul_div, le_div_iff₀ hA]
  linarith only [hAlg]

/-- An exercise-side Stieltjes equation upgrades a half-Hölder cutoff to a
Lipschitz cutoff on a positive time tail. -/
theorem stieltjesCutoff_sub_le_of_halfHolder {c w : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hmono : Monotone c) (hc : Continuous c) {ε H W L : ℝ}
    (hε : 0 < ε) (hH : 0 ≤ H) (hW : 0 < W) (hL : 0 ≤ L)
    (hHolder : ∀ s ≥ ε, ∀ t ≥ s, c t - c s ≤ H * Real.sqrt (t - s))
    (hweightNonneg : ∀ r > 0, 0 ≤ w r) (hweight : ∀ r ≥ ε, W ≤ w r)
    (hG : ∀ t ≥ ε, ∀ x > c t, ∀ y ≥ x, G t x - G t y ≤ L * (y - x))
    (hIdentity : ∀ t ≥ ε, ∀ x > c t,
      IntegrableOn (fun r ↦ w r * heatGaussian (t - r) (x - c r)) (Ioc 0 t)
        (continuousStieltjes c hmono hc).measure ∧
      (∫ r in Ioc 0 t, w r * heatGaussian (t - r) (x - c r)
        ∂(continuousStieltjes c hmono hc).measure) = G t x) :
    ∃ C ≥ (0 : ℝ), ∀ s ≥ ε, ∀ t ≥ s, c t - c s ≤ C * (t - s) := by
  obtain ⟨D, hD, hShell⟩ := cutoff_dyadic_shell_le hmono hc hε hH hW hL hHolder
    hweightNonneg hweight hG hIdentity
  refine ⟨2 * D, by positivity, fun s hs t hst ↦ ?_⟩
  rcases hst.eq_or_lt with hst | hst
  · simp [hst]
  let h := t - s
  let d := fun n : ℕ ↦ h * (1 / 2 : ℝ) ^ n
  have hh : 0 < h := sub_pos.mpr hst
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hd' (n : ℕ) : d n ≤ h := by
    unfold d
    exact mul_le_of_le_one_right hh.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hStep (n : ℕ) : d (n + 1) = d n / 2 := by unfold d; rw [pow_succ]; ring
  have hPartial (n : ℕ) : c (t - d n) - c s ≤ 2 * D * (h - d n) := by
    induction n with
    | zero => simp [d, h]
    | succ n ih =>
      have hεn : ε ≤ t - d n := by linarith [show h = t - s from rfl, hd' n]
      have h := hShell t (d n) (hd n) hεn
      change c (t - d n / 2) - c (t - d n) ≤ D * d n at h
      rw [hStep]
      linarith only [h, ih]
  have hd₀ : Tendsto d atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := h)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
  have hArg : Tendsto (fun n ↦ t - d n) atTop (𝓝 t) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hd₀
  have hLeft : Tendsto (fun n ↦ c (t - d n) - c s) atTop (𝓝 (c t - c s)) :=
    (hc.continuousAt.tendsto.comp hArg).sub_const _
  have hRight : Tendsto (fun n ↦ 2 * D * (h - d n)) atTop (𝓝 (2 * D * h)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := h)).sub hd₀).const_mul (2 * D)
  exact le_of_tendsto_of_tendsto' hLeft hRight hPartial

/-- A half-Hölder modulus on a positive time tail improves to a Lipschitz
bound there by the stopping-side Stieltjes equation. -/
theorem extendedLogBoundary_sub_le_of_halfHolder {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {ε H : ℝ} (hε : 0 < ε) (hH : 0 ≤ H)
    (hHolder : ∀ s ≥ ε, ∀ t ≥ s,
      extendedLogBoundary p b t - extendedLogBoundary p b s ≤ H * Real.sqrt (t - s)) :
    ∃ C ≥ (0 : ℝ), ∀ s ≥ ε, ∀ t ≥ s,
      extendedLogBoundary p b t - extendedLogBoundary p b s ≤ C * (t - s) := by
  let c := extendedLogBoundary p b
  let w := fun r ↦ Real.exp (r + rho p * c r)
  let G := fun t x ↦ heatGaussian t x / (1 - rho p)
  let W := Real.exp (-|rho p| * mu p)
  let L := ((Real.sqrt (4 * Real.pi))⁻¹ / ε) / (1 - rho p)
  have hL : 0 ≤ L := div_nonneg (div_nonneg (by positivity) hε.le) (one_sub_rho_pos p).le
  apply stieltjesCutoff_sub_le_of_halfHolder (c := c) (w := w) (G := G) (W := W) (L := L)
    (monotone_extendedLogBoundary hb) (continuous_extendedLogBoundary hb) hε hH
    (Real.exp_pos _) hL hHolder (fun _ _ ↦ Real.exp_nonneg _) ?_ ?_ ?_
  · intro r hr
    have hr₀ := hε.le.trans hr
    have hcr : 0 ≤ c r := sub_nonneg.mpr (extendedBoundaryGap_mem_Icc hb r).2
    have hcrμ : c r ≤ mu p := sub_le_self _ (extendedBoundaryGap_mem_Icc hb r).1
    have h₁ := mul_le_mul_of_nonpos_left hcrμ (neg_nonpos.mpr (abs_nonneg (rho p)))
    have h₂ := mul_le_mul_of_nonneg_right (neg_abs_le (rho p)) hcr
    exact Real.exp_le_exp.mpr (by linarith only [hr₀, h₁, h₂])
  · intro t ht x _ y hxy
    change heatGaussian t x / (1 - rho p) - heatGaussian t y / (1 - rho p) ≤ L * (y - x)
    rw [← sub_div]
    simpa only [L, div_mul_eq_mul_div] using
      div_le_div_of_nonneg_right (heatGaussian_diff_upper hε ht hxy) (one_sub_rho_pos p).le
  · intro t ht x hx
    have ht₀ := hε.trans_le ht
    refine ⟨integrableOn_premiumCutoffKernel_of_stopping hb hx, ?_⟩
    change premiumBoundaryStieltjesVelocity hb t x = _
    exact premiumBoundaryStieltjesVelocity_eq_gaussian_of_stopping hb ht₀
      (by simpa only [c, extendedLogBoundary_eq p b ht₀.le] using hx)

end AmericanPut
