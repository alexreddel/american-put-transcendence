import AmericanPut.Analysis.HeatGaussianTail
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Zero-time extension of a separated heat tail

A tilted Gaussian tail and its heat derivatives vanish at zero time on
the side separated from its spatial support.
-/

namespace AmericanPut

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

set_option maxHeartbeats 800000

private theorem exp_neg_div_le_pow {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (n : ℕ) :
    Real.exp (-(a / t)) ≤ (n.factorial : ℝ) / a ^ n * t ^ n := by
  have hc : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := Real.pow_div_factorial_le_exp (a / t) (div_nonneg ha.le ht.le) n
  have hh := inv_anti₀ (div_pos (pow_pos (div_pos ha ht) n) hc) h
  rw [Real.exp_neg]
  convert hh using 1
  rw [div_pow]
  field_simp

private theorem heatGaussian_double_time {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatGaussian t x = Real.sqrt 2 * Real.exp (-(x ^ 2) / (8 * t)) * heatGaussian (2 * t) x := by
  unfold heatGaussian
  rw [show 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) by ring,
    Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  rw [show -(x ^ 2) / (4 * (2 * t)) = -(x ^ 2) / (8 * t) by ring]
  have hExp : Real.exp (-(x ^ 2) / (4 * t)) = Real.exp (-(x ^ 2) / (8 * t)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hExp]
  field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 4 * Real.pi * t),
    Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (2 : ℝ))]

private theorem heatGaussianTail_nonneg (z c t x : ℝ) : 0 ≤ heatGaussianTail z c t x :=
  mul_nonneg (Real.exp_pos _).le (cdf_nonneg _ _)

private theorem heatGaussianTail_away_bound {t d c x : ℝ} (z : ℝ) (ht : 0 < t)
    (hd : 0 < d) (hcx : d ≤ c - x) :
    heatGaussianTail z c t x ≤
      Real.sqrt 2 * Real.exp (-(d ^ 2) / (8 * t)) * Real.exp (z * x + z ^ 2 * (2 * t)) := by
  let F (τ y : ℝ) := Real.exp (z * y) * heatGaussian τ (y - x)
  let K := Real.sqrt 2 * Real.exp (-(d ^ 2) / (8 * t))
  have ht' : 0 < 2 * t := by positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hF (τ : ℝ) (hτ : 0 < τ) : Integrable (F τ) := integrable_exp_mul_heatGaussian hτ z x
  rw [heatGaussianTail_eq_integral ht]
  simp_rw [show ∀ y : ℝ, heatGaussian t (x - y) = heatGaussian t (y - x) by
    intro y; rw [← neg_sub, heatGaussian_neg]]
  change (∫ y in Ici c, F t y) ≤ K * Real.exp (z * x + z ^ 2 * (2 * t))
  rw [← integral_exp_mul_heatGaussian ht' z x]
  change _ ≤ K * (∫ y, F (2 * t) y)
  calc
    _ ≤ ∫ y in Ici c, K * F (2 * t) y := by
      apply setIntegral_mono_on ((hF t ht).integrableOn) ((hF (2 * t) ht').const_mul K).integrableOn
        measurableSet_Ici
      intro y hy
      have hdist : d ≤ y - x := by linarith [show c ≤ y from hy]
      have hE : Real.exp (-((y - x) ^ 2) / (8 * t)) ≤ Real.exp (-(d ^ 2) / (8 * t)) := by
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right
          (neg_le_neg (pow_le_pow_left₀ hd.le hdist 2)) (by positivity)
      dsimp [F, K]
      rw [heatGaussian_double_time ht (y - x)]
      calc
        _ ≤ Real.exp (z * y) * (Real.sqrt 2 * Real.exp (-(d ^ 2) / (8 * t)) *
            heatGaussian (2 * t) (y - x)) := by gcongr; exact heatGaussian_nonneg _ _
        _ = _ := by ring
    _ = K * (∫ y in Ici c, F (2 * t) y) := integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK
      exact setIntegral_le_integral (hF (2 * t) ht') (Eventually.of_forall fun y ↦
        mul_nonneg (Real.exp_pos _).le (heatGaussian_nonneg _ _))

private theorem heatGaussian_away_bound {t d x : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hd : 0 < d) (hx : d ≤ |x|) :
    heatGaussian t x ≤ ((4 : ℕ).factorial : ℝ) / (d ^ 2 / 4) ^ 4 * t ^ 3 := by
  have hπ : 1 ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
  have hsq : t ^ 2 ≤ 4 * Real.pi * t := by
    nlinarith [mul_le_mul_of_nonneg_right (ht₁.trans hπ) ht.le]
  have htS : t ≤ Real.sqrt (4 * Real.pi * t) := by
    have hS : (Real.sqrt (4 * Real.pi * t)) ^ 2 = 4 * Real.pi * t := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (4 * Real.pi * t)]
  have hdist : d ^ 2 ≤ x ^ 2 := (pow_le_pow_left₀ hd.le hx 2).trans_eq (sq_abs x)
  have he : Real.exp (-(x ^ 2) / (4 * t)) ≤ Real.exp (-(d ^ 2 / 4 / t)) := by
    apply Real.exp_le_exp.mpr
    rw [div_div, ← neg_div]
    exact div_le_div_of_nonneg_right (neg_le_neg hdist) (by positivity)
  rw [heatGaussian]
  calc
    _ ≤ t⁻¹ * Real.exp (-(d ^ 2 / 4 / t)) :=
      mul_le_mul (inv_anti₀ ht htS) he (Real.exp_pos _).le (inv_nonneg.mpr ht.le)
    _ ≤ t⁻¹ * (((4 : ℕ).factorial : ℝ) / (d ^ 2 / 4) ^ 4 * t ^ 4) :=
      mul_le_mul_of_nonneg_left (exp_neg_div_le_pow (by positivity) ht 4) (inv_nonneg.mpr ht.le)
    _ = _ := by field_simp

private noncomputable def heatTailDx (z c t x : ℝ) : ℝ :=
  z * heatGaussianTail z c t x + Real.exp (z * c) * heatGaussian t (x - c)

private noncomputable def heatTailDxx (z c t x : ℝ) : ℝ :=
  z ^ 2 * heatGaussianTail z c t x +
    (z - (x - c) / (2 * t)) * (Real.exp (z * c) * heatGaussian t (x - c))

private theorem heatTailJets_small_time (z : ℝ) {d R : ℝ} (hd : 0 < d) (hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ t c x : ℝ, 0 < t → t ≤ 1 → d ≤ c - x → |c| ≤ R → |x| ≤ R →
      |heatGaussianTail z c t x| ≤ C * t ^ 2 ∧ |heatTailDx z c t x| ≤ C * t ^ 2 ∧
        |heatTailDxx z c t x| ≤ C * t ^ 2 := by
  let N := ((4 : ℕ).factorial : ℝ)
  let E := Real.exp (|z| * R)
  let K := N / (d ^ 2 / 4) ^ 4
  let J := Real.sqrt 2 * (N / (d ^ 2 / 8) ^ 4) * Real.exp (|z| * R + 2 * z ^ 2)
  let A := |z| * J + E * K
  let B := z ^ 2 * J + (|z| + R) * E * K
  have hK : 0 ≤ K := by dsimp [K, N]; positivity
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hJ : 0 ≤ J := by dsimp [J, N]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨J + A + B, by positivity, fun t c x ht ht₁ hdxc hc hx ↦ ?_⟩
  have ht32 : t ^ 3 ≤ t ^ 2 := by simpa only [pow_succ _ 2] using mul_le_of_le_one_right (sq_nonneg t) ht₁
  have ht42 : t ^ 4 ≤ t ^ 2 := by
    rw [show t ^ 4 = t ^ 2 * t ^ 2 by ring]
    exact mul_le_of_le_one_right (sq_nonneg t) (pow_le_one₀ ht.le ht₁)
  have hG : heatGaussian t (x - c) ≤ K * t ^ 3 := by
    apply heatGaussian_away_bound ht ht₁ hd
    apply hdxc.trans
    rw [← neg_sub x c]
    exact neg_le_abs _
  have hGc : Real.exp (z * c) * heatGaussian t (x - c) ≤ E * (K * t ^ 3) := by
    apply mul_le_mul _ hG (heatGaussian_nonneg _ _) hE
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have hH : |heatGaussianTail z c t x| ≤ J * t ^ 2 := by
    rw [abs_of_nonneg (heatGaussianTail_nonneg _ _ _ _)]
    refine (heatGaussianTail_away_bound z ht hd hdxc).trans ?_
    have heq : -(d ^ 2) / (8 * t) = -(d ^ 2 / 8 / t) := by ring
    rw [heq]
    have hExp : Real.exp (z * x + z ^ 2 * (2 * t)) ≤ Real.exp (|z| * R + 2 * z ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hzx : z * x ≤ |z| * R := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      nlinarith [mul_le_mul_of_nonneg_left ht₁ (sq_nonneg z)]
    calc
      _ ≤ Real.sqrt 2 * ((N / (d ^ 2 / 8) ^ 4) * t ^ 4) *
          Real.exp (|z| * R + 2 * z ^ 2) := by
        gcongr
        exact exp_neg_div_le_pow (by positivity) ht 4
      _ = J * t ^ 4 := by dsimp [J]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht42 hJ
  have hD : |heatTailDx z c t x| ≤ A * t ^ 2 := by
    unfold heatTailDx
    calc
      _ ≤ |z| * |heatGaussianTail z c t x| + Real.exp (z * c) * heatGaussian t (x - c) := by
        simpa only [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (heatGaussian_nonneg _ _)]
          using abs_add_le (z * heatGaussianTail z c t x)
            (Real.exp (z * c) * heatGaussian t (x - c))
      _ ≤ |z| * (J * t ^ 2) + E * (K * t ^ 3) := by gcongr
      _ ≤ |z| * (J * t ^ 2) + E * (K * t ^ 2) := by gcongr
      _ = _ := by dsimp [A]; ring
  have hR' : |(x - c) / (2 * t)| ≤ R / t := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * t), div_le_div_iff₀ (by positivity) ht]
    have hdif := (abs_sub x c).trans (add_le_add hx hc)
    nlinarith [mul_le_mul_of_nonneg_right hdif ht.le]
  have hDD : |heatTailDxx z c t x| ≤ B * t ^ 2 := by
    unfold heatTailDxx
    calc
      _ ≤ z ^ 2 * |heatGaussianTail z c t x| +
          (|z| + |(x - c) / (2 * t)|) * (Real.exp (z * c) * heatGaussian t (x - c)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (z ^ 2), abs_of_nonneg (sq_nonneg z), abs_mul, abs_of_nonneg
          (mul_nonneg (Real.exp_pos _).le (heatGaussian_nonneg _ _))]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (abs_sub z ((x - c) / (2 * t)))
          (mul_nonneg (Real.exp_pos (z * c)).le (heatGaussian_nonneg t (x - c)))) _
      _ ≤ z ^ 2 * (J * t ^ 2) + (|z| + R / t) * (E * (K * t ^ 3)) := by
        gcongr
        exact mul_nonneg (Real.exp_pos (z * c)).le (heatGaussian_nonneg t (x - c))
      _ = z ^ 2 * (J * t ^ 2) + |z| * (E * (K * t ^ 3)) + R * (E * (K * t ^ 2)) := by
        field_simp
        ring
      _ ≤ z ^ 2 * (J * t ^ 2) + |z| * (E * (K * t ^ 2)) + R * (E * (K * t ^ 2)) := by gcongr
      _ = _ := by dsimp [B]; ring
  exact ⟨hH.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)),
    hD.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)),
    hDD.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t))⟩

private noncomputable def zeroTimeExtension (f : ℝ → ℝ → ℝ → ℝ) (t c x : ℝ) : ℝ :=
  if 0 < t then f t c x else 0

/-- The tilted tail, extended by zero at nonpositive time. -/
noncomputable def heatTailExtension (z c t x : ℝ) : ℝ :=
  zeroTimeExtension (fun s a y ↦ heatGaussianTail z a s y) t c x

theorem heatTailExtension_of_pos (z c x : ℝ) {t : ℝ} (ht : 0 < t) :
    heatTailExtension z c t x = heatGaussianTail z c t x := by
  simp [heatTailExtension, zeroTimeExtension, ht]

theorem heatTailExtension_of_nonpos (z c x : ℝ) {t : ℝ} (ht : t ≤ 0) :
    heatTailExtension z c t x = 0 := by
  simp [heatTailExtension, zeroTimeExtension, not_lt_of_ge ht]

/-- Its first spatial derivative at positive time, with the same zero extension. -/
noncomputable def heatTailExtensionDx (z c t x : ℝ) : ℝ :=
  zeroTimeExtension (fun s a y ↦ heatTailDx z a s y) t c x

/-- Its second spatial derivative and time derivative at positive time. -/
noncomputable def heatTailExtensionDxx (z c t x : ℝ) : ℝ :=
  zeroTimeExtension (fun s a y ↦ heatTailDxx z a s y) t c x

theorem heatTailExtensionDxx_of_nonpos (z c x : ℝ) {t : ℝ} (ht : t ≤ 0) :
    heatTailExtensionDxx z c t x = 0 := by
  simp [heatTailExtensionDxx, zeroTimeExtension, not_lt_of_ge ht]

private theorem continuousAt_zeroTimeExtension {f : ℝ → ℝ → ℝ → ℝ}
    (hpos : ∀ t c x : ℝ, 0 < t → ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (t, c, x))
    (hsmall : ∀ d R : ℝ, 0 < d → 0 ≤ R → ∃ C ≥ (0 : ℝ), ∀ t c x : ℝ,
        0 < t → t ≤ 1 → d ≤ c - x → |c| ≤ R → |x| ≤ R → |f t c x| ≤ C * t ^ 2)
    {t c x : ℝ} (hcx : t = 0 → x < c) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ zeroTimeExtension f q.1 q.2.1 q.2.2) (t, c, x) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · apply (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ)) (t, c, x)).congr
    filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const ht] with q hq
    simp [zeroTimeExtension, not_lt_of_ge hq.le]
  · have hcx := hcx rfl
    let d := (c - x) / 2
    let R := |c| + |x| + 1
    obtain ⟨C, hC, h⟩ := hsmall d R (half_pos (sub_pos.mpr hcx))
      (by dsimp [R]; positivity)
    have ht₁ : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), c, x), q.1 < 1 :=
      continuous_fst.continuousAt.eventually_lt continuousAt_const zero_lt_one
    have hd : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), c, x), d < q.2.1 - q.2.2 :=
      continuousAt_const.eventually_lt (continuous_snd.fst.continuousAt.sub continuous_snd.snd.continuousAt)
        (show d < c - x from half_lt_self (sub_pos.mpr hcx))
    have hcR : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), c, x), |q.2.1| < R :=
      continuous_snd.fst.abs.continuousAt.eventually_lt continuousAt_const
        (show |c| < R by dsimp [R]; linarith [abs_nonneg x])
    have hxR : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), c, x), |q.2.2| < R :=
      continuous_snd.snd.abs.continuousAt.eventually_lt continuousAt_const
        (show |x| < R by dsimp [R]; linarith [abs_nonneg c])
    change Tendsto _ _ (𝓝 (zeroTimeExtension f 0 c x))
    rw [show zeroTimeExtension f 0 c x = 0 by simp [zeroTimeExtension]]
    refine squeeze_zero_norm' (a := fun q : ℝ × ℝ × ℝ ↦ C * q.1 ^ 2) ?_ ?_
    · filter_upwards [ht₁, hd, hcR, hxR] with q hq hqd hqc hqx
      change ‖zeroTimeExtension f q.1 q.2.1 q.2.2‖ ≤ C * q.1 ^ 2
      rw [Real.norm_eq_abs, zeroTimeExtension]
      split_ifs with hqt
      · exact h q.1 q.2.1 q.2.2 hqt hq.le hqd.le hqc.le hqx.le
      · simp only [abs_zero]; positivity
    · have hh : Continuous (fun q : ℝ × ℝ × ℝ ↦ C * q.1 ^ 2) := by fun_prop
      simpa using hh.continuousAt.tendsto (x := ((0 : ℝ), c, x))
  · apply (hpos t c x ht).congr
    filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt ht] with q hq
    simp [zeroTimeExtension, hq]

@[fun_prop] theorem continuous_normalCDF : Continuous normalCDF :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_normalCDF x).continuousAt

/-- The zero extension is continuous at every point separated from its support. -/
theorem continuousAt_heatTailExtension (z : ℝ) {t c x : ℝ} (hcx : t = 0 → x < c) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ heatTailExtension z q.2.1 q.1 q.2.2) (t, c, x) := by
  apply continuousAt_zeroTimeExtension (f := fun s a y ↦ heatGaussianTail z a s y) (hcx := hcx)
  · intro t c x ht
    unfold heatGaussianTail
    fun_prop (disch := first | exact continuous_normalCDF.continuousAt | positivity)
  · intro d R hd hR
    obtain ⟨C, hC, h⟩ := heatTailJets_small_time z hd hR
    exact ⟨C, hC, fun s a y hs hs₁ hd' ha hy ↦ (h s a y hs hs₁ hd' ha hy).1⟩

theorem continuousAt_heatTailExtensionDx (z : ℝ) {t c x : ℝ} (hcx : t = 0 → x < c) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ heatTailExtensionDx z q.2.1 q.1 q.2.2) (t, c, x) := by
  apply continuousAt_zeroTimeExtension (f := fun s a y ↦ heatTailDx z a s y) (hcx := hcx)
  · intro t c x ht
    unfold heatTailDx heatGaussianTail heatGaussian
    fun_prop (disch := first | exact continuous_normalCDF.continuousAt | positivity)
  · intro d R hd hR
    obtain ⟨C, hC, h⟩ := heatTailJets_small_time z hd hR
    exact ⟨C, hC, fun s a y hs hs₁ hd' ha hy ↦ (h s a y hs hs₁ hd' ha hy).2.1⟩

theorem continuousAt_heatTailExtensionDxx (z : ℝ) {t c x : ℝ} (hcx : t = 0 → x < c) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ heatTailExtensionDxx z q.2.1 q.1 q.2.2) (t, c, x) := by
  apply continuousAt_zeroTimeExtension (f := fun s a y ↦ heatTailDxx z a s y) (hcx := hcx)
  · intro t c x ht
    unfold heatTailDxx heatGaussianTail heatGaussian
    fun_prop (disch := first | exact continuous_normalCDF.continuousAt | positivity)
  · intro d R hd hR
    obtain ⟨C, hC, h⟩ := heatTailJets_small_time z hd hR
    exact ⟨C, hC, fun s a y hs hs₁ hd' ha hy ↦ (h s a y hs hs₁ hd' ha hy).2.2⟩

/-- Spatial differentiation commutes with the zero time extension. -/
theorem hasDerivAt_heatTailExtension_space (z c t x : ℝ) :
    HasDerivAt (heatTailExtension z c t) (heatTailExtensionDx z c t x) x := by
  by_cases ht : 0 < t
  · change HasDerivAt (fun y ↦ heatTailExtension z c t y) _ x
    simpa only [heatTailExtension_of_pos z c _ ht, heatTailExtensionDx, zeroTimeExtension,
      ite_eq_left ht, heatTailDx] using
      hasDerivAt_heatGaussianTail_space ht z c x
  · change HasDerivAt (fun y ↦ heatTailExtension z c t y) _ x
    simpa only [heatTailExtension_of_nonpos z c _ (le_of_not_gt ht), heatTailExtensionDx,
      zeroTimeExtension, ite_eq_right ht] using
      hasDerivAt_const x (0 : ℝ)

theorem hasDerivAt_heatTailExtensionDx_space (z c t x : ℝ) :
    HasDerivAt (heatTailExtensionDx z c t) (heatTailExtensionDxx z c t x) x := by
  by_cases ht : 0 < t
  · have h := hasDerivAt_heatGaussianTail_space₂ ht z c x
    have he : deriv (heatGaussianTail z c t) = heatTailExtensionDx z c t := by
      funext y
      simpa only [heatTailExtensionDx, zeroTimeExtension, ite_eq_left ht, heatTailDx] using
        (hasDerivAt_heatGaussianTail_space ht z c y).deriv
    rw [he] at h
    simpa only [heatTailExtensionDxx, zeroTimeExtension, ite_eq_left ht, heatTailDxx] using h
  · change HasDerivAt (fun y ↦ heatTailExtensionDx z c t y) _ x
    simpa only [heatTailExtensionDx, heatTailExtensionDxx, zeroTimeExtension, ite_eq_right ht] using
      hasDerivAt_const x (0 : ℝ)

/-- Separated tails solve the heat equation across the zero-time slice. -/
theorem hasDerivAt_heatTailExtension_time (z : ℝ) {c x t : ℝ} (hcx : t = 0 → x < c) :
    HasDerivAt (fun s ↦ heatTailExtension z c s x) (heatTailExtensionDxx z c t x) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [heatTailExtensionDxx, zeroTimeExtension, ite_eq_right (not_lt_of_ge ht.le)]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact heatTailExtension_of_nonpos z c x (show s < 0 from hs).le
  · have hcx := hcx rfl
    rw [heatTailExtensionDxx, zeroTimeExtension, ite_eq_right (lt_irrefl (0 : ℝ)),
      hasDerivAt_iff_tendsto_slope_zero]
    let R := |c| + |x|
    obtain ⟨C, hC, h⟩ := heatTailJets_small_time z (d := c - x) (R := R) (sub_pos.mpr hcx)
      (by dsimp [R]; positivity)
    refine squeeze_zero_norm' (a := fun s : ℝ ↦ C * |s|) ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with s hs
      simp only [smul_eq_mul, ← div_eq_inv_mul, zero_add, heatTailExtension, zeroTimeExtension,
        lt_irrefl, ite_false, sub_zero, Real.norm_eq_abs, abs_div]
      split_ifs with hs₀
      · rw [abs_of_pos hs₀, div_le_iff₀ hs₀]
        simpa only [pow_two, mul_assoc] using
          (h s c x hs₀ hs.le le_rfl (le_add_of_nonneg_right (abs_nonneg x))
            (le_add_of_nonneg_left (abs_nonneg c))).1
      · simp only [abs_zero, zero_div]; positivity
    · have hh : Continuous (fun s : ℝ ↦ C * |s|) := by fun_prop
      simpa using (hh.continuousAt.tendsto (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
  · have h := hasDerivAt_heatGaussianTail_time ht z c x
    have he : (fun s ↦ heatTailExtension z c s x) =ᶠ[𝓝 t] fun s ↦ heatGaussianTail z c s x := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [heatTailExtension, zeroTimeExtension, show 0 < s from hs]
    simpa only [heatTailExtensionDxx, zeroTimeExtension, ite_eq_left ht, heatTailDxx] using
      he.hasDerivAt_iff.2 h

@[fun_prop] theorem measurable_heatTailExtension (z : ℝ) :
    Measurable (fun q : ℝ × ℝ × ℝ ↦ heatTailExtension z q.2.1 q.1 q.2.2) := by
  unfold heatTailExtension zeroTimeExtension heatGaussianTail
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) (by fun_prop)
    measurable_const

@[fun_prop] theorem measurable_heatTailExtensionDx (z : ℝ) :
    Measurable (fun q : ℝ × ℝ × ℝ ↦ heatTailExtensionDx z q.2.1 q.1 q.2.2) := by
  unfold heatTailExtensionDx zeroTimeExtension heatTailDx heatGaussianTail heatGaussian
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) (by fun_prop)
    measurable_const

@[fun_prop] theorem measurable_heatTailExtensionDxx (z : ℝ) :
    Measurable (fun q : ℝ × ℝ × ℝ ↦ heatTailExtensionDxx z q.2.1 q.1 q.2.2) := by
  unfold heatTailExtensionDxx zeroTimeExtension heatTailDxx heatGaussianTail heatGaussian
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) (by fun_prop)
    measurable_const

theorem norm_heatTailExtension_le (z c t x : ℝ) :
    ‖heatTailExtension z c t x‖ ≤ Real.exp (z * x + z ^ 2 * t) := by
  by_cases ht : 0 < t
  · rw [heatTailExtension_of_pos z c x ht, Real.norm_eq_abs,
      abs_of_nonneg (heatGaussianTail_nonneg z c t x), heatGaussianTail]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (cdf_le_one _ _)
  · rw [heatTailExtension_of_nonpos z c x (le_of_not_gt ht), norm_zero]
    exact Real.exp_nonneg _

end AmericanPut
