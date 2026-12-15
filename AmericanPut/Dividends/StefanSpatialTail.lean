import AmericanPut.Dividends.StefanInterior
import AmericanPut.Dividends.StefanProfileBounds

/-!
# Uniform tails of the dividend velocity and its spatial derivative
-/

namespace AmericanPut.Dividends

open MeasureTheory Set Filter
open scoped Interval

private noncomputable def weightedVelocityIntegral (p : Parameters) (b : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  let a := normalizedBoundaryGap p b
  let c := heatSpot p p.strike
  expiryPayoffJump p * K t (a t + y - c) -
    (∫ z in Ioc (a 0) c, heatSourceWeight p z * K t (a t + y - z)) +
    ∫ r in Ioo 0 t, K (t - r) (y + a t - a r) * dividendStefanDensity p b r

set_option maxHeartbeats 1100000 in
/-- On bounded positive maturity windows the velocity and its spatial
derivative tend uniformly to zero in the continuation region. -/
theorem uniform_dividendStefanProfile_spatial_tail (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ (normalizedBoundaryGap p b) s)
    {T η : ℝ} (hT : 0 < T) (hη : 0 < η) :
    ∃ R > 0, ∀ t > 0, t ≤ T → ∀ y ≥ R,
      ‖dividendStefanProfile p b t y‖ < η ∧ ‖deriv (dividendStefanProfile p b t) y‖ < η := by
  let a := normalizedBoundaryGap p b
  let c := heatSpot p p.strike
  let C₀ := (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt T
  let C := 256 * C₀
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ha₀ : a 0 ≤ c := normalizedBoundaryGap_zero_le_heatSpot_strike p b
  have hc : 0 ≤ c := (normalizedBoundaryGap_nonneg p hb 0).trans ha₀
  have ha v (hv : 0 ≤ v) : a v ∈ Icc 0 c :=
    ⟨normalizedBoundaryGap_nonneg p hb v, ((normalizedBoundaryGap_antitone p hb) hv).trans ha₀⟩
  have hshift v (hv : 0 ≤ v) z (hz : z ∈ Icc 0 c) : |a v - z| ≤ c := by
    exact abs_le.mpr ⟨by linarith [(ha v hv).1, hz.2], by linarith [(ha v hv).2, hz.1]⟩
  obtain ⟨M, hM, hexpiry⟩ := exists_dividendStefanExpiryMass_bound p b
  obtain ⟨N, hN, hNbound⟩ := integral_abs_dividendStefanDensity_bound p hb hDiff
  let R := max (2 * c + 1) ((M + N) * C / η + 1)
  have hR : 0 < R := (by dsimp [c]; linarith only [hc] : 0 < 2 * c + 1).trans_le (le_max_left _ _)
  refine ⟨R, hR, fun t ht htT y hy ↦ ?_⟩
  have hy₀ : 0 < y := hR.trans_le hy
  have hyC : 2 * c + 1 ≤ y := (le_max_left _ _).trans hy
  have hy₁ : 1 ≤ y := by linarith only [hyC, hc]
  have hy_div : ((M + N) * C / η) < y :=
    (lt_add_of_pos_right _ zero_lt_one).trans_le ((le_max_right _ _).trans hy)
  have hsmall : (M + N) * C / y ^ 2 < η := by
    refine (div_lt_iff₀ (sq_pos_of_pos hy₀)).mpr ?_
    have he := (div_lt_iff₀ hη).mp hy_div
    have hy2 : y ≤ y ^ 2 := by nlinarith only [mul_nonneg hy₀.le (sub_nonneg.mpr hy₁)]
    exact he.trans_le (by rw [mul_comm y η]; exact mul_le_mul_of_nonneg_left hy2 hη.le)
  have hK_value h (hh : 0 < h) (hhT : h ≤ T) d (hd : |d| ≤ c) :
      |stefanGaussian 1 h (y + d)| ≤ C / y ^ 2 := by
    rw [abs_of_nonneg (stefanGaussian_nonneg _ _ _)]
    have hhD : |d + (1 - 1) * h| ≤ c := by simpa only [sub_self, zero_mul, add_zero] using hd
    have h := stefanGaussian_shift_le_inv_sq zero_le_one hh hhT hhD
      (abs_pos.mpr hy₀.ne') (show 2 * c ≤ |y| by rw [abs_of_pos hy₀]; linarith only [hyC])
    rw [abs_of_pos hy₀] at h
    refine h.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    dsimp only [C, C₀] at *
    nlinarith only [hC₀]
  have hK_deriv h (hh : 0 < h) (hhT : h ≤ T) d (hd : |d| ≤ c) :
      |deriv (stefanGaussian 1 h) (y + d)| ≤ C / y ^ 2 := by
    have hdist : y / 2 ≤ |y + d + (1 - 1) * h| := by
      simp only [sub_self, zero_mul, add_zero]
      refine le_trans ?_ (le_abs_self _)
      linarith only [hyC, (abs_le.mp hd).1]
    have h := abs_deriv_stefanGaussian_le_inv_cube zero_le_one hh hhT (half_pos hy₀) hdist
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    have he : 32 * (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt T / (y / 2) ^ 3 = C / y ^ 3 := by
      dsimp only [C, C₀]
      ring
    rw [he]
    apply div_le_div_of_nonneg_left hC (sq_pos_of_pos hy₀)
    nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy₁)]
  have hLayer (K : ℝ → ℝ → ℝ) (hK : ∀ h > 0, h ≤ T → ∀ d, |d| ≤ c →
      |K h (y + d)| ≤ C / y ^ 2) :
      ‖weightedVelocityIntegral p b K t y‖ ≤ (M + N) * C / y ^ 2 := by
    have hC' : 0 ≤ C / y ^ 2 := div_nonneg hC (sq_nonneg _)
    have hA := hexpiry (a t + y) (K t) (C / y ^ 2) hC' (fun z hz ↦ by
      change z ∈ Icc (a 0) c at hz
      rw [show a t + y - z = y + (a t - z) by ring]
      exact hK t ht htT _ (hshift t ht.le z ⟨(normalizedBoundaryGap_nonneg p hb 0).trans hz.1, hz.2⟩))
    let F (r : ℝ) := K (t - r) (y + a t - a r) * dividendStefanDensity p b r
    have hI : ‖∫ r in Ioo (0 : ℝ) t, F r‖ ≤ (C / y ^ 2) * N := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
      calc
        _ ≤ ∫ r in (0 : ℝ)..t, (C / y ^ 2) * |dividendStefanDensity p b r| := by
          apply intervalIntegral.norm_integral_le_of_norm_le ht.le _
            ((intervalIntegrable_dividendStefanDensity p hb 0 t).abs.const_mul _)
          filter_upwards [volume.ae_ne t] with r hr hr'
          have hh := sub_pos.mpr (lt_of_le_of_ne hr'.2 hr)
          simp only [F, norm_mul, Real.norm_eq_abs]
          rw [show y + a t - a r = y + (a t - a r) by ring]
          exact mul_le_mul_of_nonneg_right
            (hK (t-r) hh ((sub_le_self _ hr'.1.le).trans htT) _ (hshift t ht.le (a r) (ha r hr'.1.le)))
              (abs_nonneg _)
        _ ≤ _ := by rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left (hNbound t ht.le) hC'
    unfold weightedVelocityIntegral
    exact (norm_add_le _ _).trans ((add_le_add ((Real.norm_eq_abs _).trans_le hA) hI).trans_eq (by ring))
  have hrep : dividendStefanProfile p b t y = weightedVelocityIntegral p b (stefanGaussian 1) t y := by
    rw [dividendStefanProfile_eq_calendar, dividendStefanFree_eq_stefanGaussian p b ht]
    simp only [weightedVelocityIntegral]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
    apply congrArg (fun v : ℝ ↦
      (expiryPayoffJump p * stefanGaussian 1 t (a t + y - c) -
        ∫ z in Ioc (a 0) c, heatSourceWeight p z * stefanGaussian 1 t (a t + y - z)) + v)
    apply intervalIntegral.integral_congr
    intro r _
    simp only [stefanGaussian, sub_self, zero_mul, add_zero, neg_one_mul]
    rw [add_comm (a t) y]
  have hrepD : deriv (dividendStefanProfile p b t) y =
      weightedVelocityIntegral p b (fun h ↦ deriv (stefanGaussian 1 h)) t y := by
    rw [(hasDerivAt_dividendStefanProfile_interior p hb ht hy₀).deriv,
      dividendStefanFreeDx_eq_stefanGaussian p b ht]
    rfl
  rw [hrep, hrepD]
  exact ⟨(hLayer (stefanGaussian 1) hK_value).trans_lt hsmall,
    (hLayer (fun h ↦ deriv (stefanGaussian 1 h)) hK_deriv).trans_lt hsmall⟩

end AmericanPut.Dividends
