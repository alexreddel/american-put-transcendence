import AmericanPut.Analysis.LogStockGapTransfer
import AmericanPut.Analysis.PremiumBoundaryDensity
import AmericanPut.Analysis.PremiumVelocityDiffusion
import AmericanPut.Analysis.StefanProfile

/-!
# The premium velocity in log-stock coordinates

Reversing the heat conjugation identifies the time derivative of the
exact premium price with the drifted Gaussian profile of Section 2.
-/

namespace AmericanPut

open Filter MeasureTheory Set
open scoped Interval Topology

/-- The normalized premium price in log-stock and diffusion-time coordinates. -/
noncomputable def logStockPremium (p : Parameters) (b : ℝ → ℝ) (s x : ℝ) : ℝ :=
  let t := s / normalizedToDiffusionTime p
  let X := -x / (1 + rho p)
  Real.exp (-(t + rho p * X)) * heatPremiumPut p b t X

theorem logStockPremium_eq (p : Parameters) (b : ℝ → ℝ) (s x : ℝ) :
    logStockPremium p b s x =
      premiumPut p b (p.strike * Real.exp x) (s / diffusionTimeScale p) / p.strike := by
  have hL := (one_add_rho_pos p).ne'
  have hT := (timeScale_pos p).ne'
  have htc : s / normalizedToDiffusionTime p / timeScale p = s / diffusionTimeScale p := by
    unfold normalizedToDiffusionTime
    field_simp [(diffusionTimeScale_pos p).ne', hT]
  have hSt : heatStock p (-x / (1 + rho p)) = p.strike * Real.exp x := by
    unfold heatStock
    congr 2
    field_simp [hL]
  unfold logStockPremium heatPremiumPut
  dsimp only
  rw [hSt, htc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]


set_option maxHeartbeats 800000 in
private theorem normalizedVelocityIntegral_eq_diffusion {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let c := normalizedToDiffusionTime p
    let L := 1 + rho p
    let X := -x / L
    let a := logStockBoundary p b
    Real.exp (-(t + rho p * X)) *
        (∫ r in (0 : ℝ)..t, Real.exp (r + rho p * extendedLogBoundary p b r) *
          heatGaussian (t - r) (X - extendedLogBoundary p b r) * deriv (extendedLogBoundary p b) r) =
      -(∫ u in (0 : ℝ)..c * t, stefanGaussian (diffusionDiscountRate p) (c * t - u) (x - a u) *
        deriv a u) := by
  let c := normalizedToDiffusionTime p
  let L := 1 + rho p
  let X := -x / L
  let a := logStockBoundary p b
  let Φ := extendedLogBoundary p b
  let k := diffusionDiscountRate p
  let E := Real.exp (-(t + rho p * X))
  have hc : 0 < c := normalizedToDiffusionTime_pos p
  have hL : 0 < L := one_add_rho_pos p
  let G (u : ℝ) := stefanGaussian k (c * t - u) (x - a u) * deriv a u
  change E * (∫ r in (0 : ℝ)..t, Real.exp (r + rho p * Φ r) *
          heatGaussian (t - r) (X - Φ r) * deriv Φ r) = -∫ u in (0 : ℝ)..c * t, G u
  calc
    _ = ∫ r in (0 : ℝ)..t, -c * G (c * r) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.le,
        intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      apply integral_congr_ae
      filter_upwards [(monotone_extendedLogBoundary hb).ae_differentiableAt.filter_mono
        (ae_mono Measure.restrict_le_self), ae_restrict_mem measurableSet_Ioo] with r hΦ hr
      have hLag := sub_pos.mpr hr.2
      have hR : Φ r = -(a (c * r) / L) := extendedLogBoundary_eq_logStockBoundary hr.1.le
      have ha : DifferentiableAt ℝ a (c * r) := by
        have hscale : HasDerivAt (fun u : ℝ ↦ u / c) (1 / c) (c * r) :=
          (hasDerivAt_id (c * r)).div_const c
        have hscaleEq : r = c * r / c := by field_simp [hc.ne']
        have h := (hΦ.hasDerivAt.comp_of_eq (c * r) hscale hscaleEq).const_mul (-L)
        have heq : a =ᶠ[𝓝 (c * r)] fun u ↦ -L * Φ (u / c) := by
          filter_upwards [Ioi_mem_nhds (mul_pos hc hr.1)] with u hu
          have hu' : 0 < u := hu
          have hh := extendedLogBoundary_eq_logStockBoundary (p := p) (b := b) (div_pos hu' hc).le
          change Φ (u / c) = -(a (c * (u / c)) / L) at hh
          have huScale : c * (u / c) = u := by field_simp [hc.ne']
          rw [huScale] at hh
          change a u = -L * Φ (u / c)
          rw [hh]
          field_simp [hL.ne']
        exact (h.congr_of_eventuallyEq heq).differentiableAt
      have hVel : deriv Φ r = -(c * deriv a (c * r)) / L :=
        (hasDerivAt_extendedLogBoundary_of_logStockBoundary hr.1 ha).deriv
      have hCut : X - Φ r = -((x - a (c * r)) / L) := by
        rw [hR]
        dsimp [X]
        ring
      have hExponent : E * Real.exp (r + rho p * Φ r) =
          Real.exp (-(t - r) + rho p * ((x - a (c * r)) / L)) := by
        dsimp [E]
        rw [← Real.exp_add]
        congr 1
        rw [hR]
        dsimp [X]
        ring
      have hKernel := stefanGaussian_eq_normalized (p := p) hLag (x - a (c * r))
      change stefanGaussian k (c * (t - r)) (x - a (c * r)) =
        L⁻¹ * Real.exp (-(t - r) + rho p * ((x - a (c * r)) / L)) *
          heatGaussian (t - r) (-((x - a (c * r)) / L)) at hKernel
      change E * (Real.exp (r + rho p * Φ r) * heatGaussian (t - r) (X - Φ r) * deriv Φ r) =
        -c * (stefanGaussian k (c * t - c * r) (x - a (c * r)) * deriv a (c * r))
      rw [← mul_sub, hKernel, ← hExponent, ← hCut, hVel]
      field_simp [hL.ne']
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left G hc.ne', mul_zero, smul_eq_mul]
      field_simp [hc.ne']


set_option maxHeartbeats 800000 in
private theorem hasDerivAt_logStockPremium_time_eq_stefanProfile_off_boundary
    {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hTime : ∀ {t X : ℝ}, 0 < t → X ≠ logBoundary p b t →
      HasDerivAt (fun u ↦ heatPremiumPut p b u X)
        (heatPremiumPut p b t X + (1 + rho p) * heatGaussian t X - (1 - rho p ^ 2) *
          ∫ r in (0 : ℝ)..t, Real.exp (r + rho p * extendedLogBoundary p b r) *
            heatGaussian (t - r) (X - extendedLogBoundary p b r) * deriv (extendedLogBoundary p b) r) t)
    {s x : ℝ} (hs : 0 < s) (hx : x ≠ logStockBoundary p b s) :
    HasDerivAt (fun u ↦ logStockPremium p b u x)
      (logStockStefanProfile p b (diffusionDiscountRate p) s (x - logStockBoundary p b s)) s := by
  let c := normalizedToDiffusionTime p
  let L := 1 + rho p
  let t := s / c
  let X := -x / L
  let a := logStockBoundary p b
  let k := diffusionDiscountRate p
  let Φ := extendedLogBoundary p b
  let E := Real.exp (-(t + rho p * X))
  have hc : 0 < c := normalizedToDiffusionTime_pos p
  have hL : 0 < L := one_add_rho_pos p
  have ht : 0 < t := div_pos hs hc
  have hct : c * t = s := by dsimp [t]; field_simp
  have hx' : X ≠ logBoundary p b t := by
    have h := extendedLogBoundary_eq_logStockBoundary (p := p) (b := b) ht.le
    change Φ t = -(a (c * t) / L) at h
    rw [hct] at h
    rw [← extendedLogBoundary_eq p b ht.le]
    intro he
    change X = Φ t at he
    rw [h] at he
    dsimp only [X] at he
    rw [neg_div, neg_inj, div_left_inj₀ hL.ne'] at he
    exact hx he
  let J := ∫ r in (0 : ℝ)..t, Real.exp (r + rho p * Φ r) *
    heatGaussian (t - r) (X - Φ r) * deriv Φ r
  have hU : HasDerivAt (fun u ↦ heatPremiumPut p b u X)
      (heatPremiumPut p b t X + L * heatGaussian t X - (1 - rho p ^ 2) * J) t := hTime ht hx'
  have hscale : HasDerivAt (fun u : ℝ ↦ u / c) (1 / c) s :=
    (hasDerivAt_id s).div_const c
  have hE : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u / c + rho p * X))) (E * -(1 / c)) s :=
    ((hscale.add_const (rho p * X)).neg).exp
  have h := hE.mul (hU.comp s hscale)
  have h' : HasDerivAt (fun u ↦ logStockPremium p b u x)
      (E * -(1 / c) * heatPremiumPut p b t X +
        E * ((heatPremiumPut p b t X + L * heatGaussian t X - (1 - rho p ^ 2) * J) * (1 / c))) s := h
  apply h'.congr_deriv
  have hJ := normalizedVelocityIntegral_eq_diffusion hb ht x
  change E * J =
    -(∫ u in (0 : ℝ)..c * t, stefanGaussian k (c * t - u) (x - a u) * deriv a u) at hJ
  rw [hct] at hJ
  have hK := stefanGaussian_eq_normalized (p := p) ht x
  change stefanGaussian k (c * t) x = L⁻¹ * Real.exp (-t + rho p * (x / L)) *
    heatGaussian t (-(x / L)) at hK
  have hExp : Real.exp (-t + rho p * (x / L)) = E := by
    dsimp [E, X]
    congr 1
    ring
  rw [hct, hExp, ← neg_div] at hK
  change stefanGaussian k s x = L⁻¹ * E * heatGaussian t X at hK
  have hk : k * c = 1 - rho p ^ 2 := by
    dsimp [k, c, diffusionDiscountRate, normalizedToDiffusionTime]
    rw [div_mul_div_cancel₀ (diffusionTimeScale_pos p).ne']
    exact rate_div_timeScale p
  have hcL : c = L ^ 2 := normalizedToDiffusionTime_eq_sq p
  let d := fun u ↦ a s - a (max (s - u) 0)
  let g := fun u ↦ deriv a (s - u)
  have hConvolve : (∫ u in (0 : ℝ)..s, stefanGaussian k (s - u) (x - a u) * deriv a u) =
      ∫ u in (0 : ℝ)..s, stefanSource k d g (x - a s) u := by
    calc
      _ = ∫ u in (0 : ℝ)..s, stefanGaussian k (s - (s - u)) (x - a (s - u)) *
          deriv a (s - u) := by
        rw [intervalIntegral.integral_comp_sub_left
          (fun u ↦ stefanGaussian k (s - u) (x - a u) * deriv a u) s, sub_self, sub_zero]
      _ = _ := by
        apply intervalIntegral.integral_congr_Ioo_of_le hs.le
        intro u hu
        simp only [stefanSource, d, g, sub_sub_cancel, max_eq_left (sub_nonneg.mpr hu.2.le)]
        congr 2
        ring
  change _ = stefanProfile k s (a s) d g (x - a s)
  unfold stefanProfile
  rw [show a s + (x - a s) = x by ring, ← hConvolve]
  calc
    _ = (L * (E * heatGaussian t X) - (1 - rho p ^ 2) * (E * J)) / c := by ring
    _ = _ := by
      rw [hJ, hK, ← hk]
      field_simp [hc.ne', hL.ne']
      rw [hcL]
      ring

private theorem hasDerivAt_heatPremiumPut_time_eq_boundaryVelocity_off_boundary
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    {t X : ℝ} (ht : 0 < t) (hx : X ≠ logBoundary p b t) :
    HasDerivAt (fun u ↦ heatPremiumPut p b u X)
      (heatPremiumPut p b t X + (1 + rho p) * heatGaussian t X - (1 - rho p ^ 2) *
        ∫ r in (0 : ℝ)..t, Real.exp (r + rho p * extendedLogBoundary p b r) *
          heatGaussian (t - r) (X - extendedLogBoundary p b r) * deriv (extendedLogBoundary p b) r) t := by
  have hΦ (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ (extendedLogBoundary p b) r :=
    (hasDerivAt_extendedLogBoundary_of_logStockBoundary hr
      (differentiableAt_logStockBoundary_of_stock hb hDiff
        (mul_pos (normalizedToDiffusionTime_pos p) hr))).differentiableAt
  rcases lt_or_gt_of_ne hx with h | h
  · exact hasDerivAt_heatPremiumPut_time_eq_boundaryVelocity hb hΦ ht h
  · exact hasDerivAt_heatPremiumPut_time_eq_boundaryVelocity_of_logBoundary_lt hb hΦ ht h

/-- In the continuation region the time derivative of the exact premium
candidate is the drifted Gaussian profile of Section 2. -/
theorem hasDerivAt_logStockPremium_time_eq_stefanProfile {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    {s x : ℝ} (hs : 0 < s) (hx : logStockBoundary p b s < x) :
    HasDerivAt (fun u ↦ logStockPremium p b u x)
      (logStockStefanProfile p b (diffusionDiscountRate p) s (x - logStockBoundary p b s)) s :=
  hasDerivAt_logStockPremium_time_eq_stefanProfile_off_boundary hb
    (hasDerivAt_heatPremiumPut_time_eq_boundaryVelocity_off_boundary hb hDiff) hs hx.ne'

/-- The same profile represents the time derivative in the open exercise
region, where the premium value is the time-independent intrinsic payoff. -/
theorem hasDerivAt_logStockPremium_time_eq_stefanProfile_of_lt_logStockBoundary
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    {s x : ℝ} (hs : 0 < s) (hx : x < logStockBoundary p b s) :
    HasDerivAt (fun u ↦ logStockPremium p b u x)
      (logStockStefanProfile p b (diffusionDiscountRate p) s (x - logStockBoundary p b s)) s :=
  hasDerivAt_logStockPremium_time_eq_stefanProfile_off_boundary hb
    (hasDerivAt_heatPremiumPut_time_eq_boundaryVelocity_off_boundary hb hDiff) hs hx.ne

/-- When the cutoff is Lipschitz on positive time tails, its almost-everywhere
velocity gives the same Gaussian profile on both sides of the exercise graph. -/
theorem hasDerivAt_logStockPremium_time_eq_stefanProfile_of_tailLipschitz
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hTail : ∀ ε > 0, ∃ C ≥ (0 : ℝ), ∀ s ≥ ε, ∀ t ≥ s,
      extendedLogBoundary p b t - extendedLogBoundary p b s ≤ C * (t - s))
    {s x : ℝ} (hs : 0 < s) (hx : x ≠ logStockBoundary p b s) :
    HasDerivAt (fun u ↦ logStockPremium p b u x)
      (logStockStefanProfile p b (diffusionDiscountRate p) s (x - logStockBoundary p b s)) s := by
  apply hasDerivAt_logStockPremium_time_eq_stefanProfile_off_boundary hb _ hs hx
  intro t X ht hX
  have hJ := integral_premiumCutoffMeasure_eq_integral_deriv hb hTail t (fun r ↦
    Real.exp (r + rho p * extendedLogBoundary p b r) * heatGaussian (t - r) (X - extendedLogBoundary p b r))
  rw [intervalIntegral.integral_of_le ht.le, ← hJ]
  rcases lt_or_gt_of_ne hX with h | h
  · exact hasDerivAt_heatPremiumPut_time_eq_stieltjesVelocity_of_lt_logBoundary hb ht h
  · exact hasDerivAt_heatPremiumPut_time_eq_stieltjesVelocity_of_logBoundary_lt hb ht h

/-- The exact premium price in the exercise region is the normalized
intrinsic payoff. -/
theorem logStockPremium_eq_payoff_of_le_logStockBoundary
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    {s x : ℝ} (hs : 0 < s) (hx : x ≤ logStockBoundary p b s) :
    logStockPremium p b s x = max (1 - Real.exp x) 0 := by
  let c := normalizedToDiffusionTime p
  let L := 1 + rho p
  let t := s / c
  let X := -x / L
  have hc : 0 < c := normalizedToDiffusionTime_pos p
  have hL : 0 < L := one_add_rho_pos p
  have ht : 0 < t := div_pos hs hc
  have hct : c * t = s := by dsimp [t]; field_simp
  have ha := extendedLogBoundary_eq_logStockBoundary (p := p) (b := b) ht.le
  rw [extendedLogBoundary_eq p b ht.le] at ha
  change logBoundary p b t = -(logStockBoundary p b (c * t) / L) at ha
  rw [hct] at ha
  have hX : logBoundary p b t ≤ X := by
    rw [ha]
    change -(logStockBoundary p b s / L) ≤ -x / L
    rw [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right hx hL.le)
  have hmul : -L * X = x := by dsimp [X]; field_simp [hL.ne']
  change Real.exp (-(t + rho p * X)) * heatPremiumPut p b t X = _
  rw [heatPremiumPut_eq_payoff_of_logBoundary_le hb ht hX, heatPayoff]
  change Real.exp (-(t + rho p * X)) *
    (Real.exp (t + rho p * X) * max (1 - Real.exp (-L * X)) 0) = _
  rw [hmul, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private theorem logStockStefanProfile_eq_zero_of_neg_of_time_deriv {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hTime : ∀ {s x : ℝ}, 0 < s → x < logStockBoundary p b s →
      HasDerivAt (fun u ↦ logStockPremium p b u x)
        (logStockStefanProfile p b (diffusionDiscountRate p) s (x - logStockBoundary p b s)) s)
    {s y : ℝ} (hs : 0 < s) (hy : y < 0) :
    logStockStefanProfile p b (diffusionDiscountRate p) s y = 0 := by
  let a := logStockBoundary p b
  let x := a s + y
  have hx : x < a s := add_lt_of_neg_right _ hy
  have ha : ContinuousAt a s :=
    ((continuousOn_logStockBoundary hb) s hs.le).continuousAt (Ici_mem_nhds hs)
  have he : (fun u ↦ logStockPremium p b u x) =ᶠ[𝓝 s] fun _ ↦ max (1 - Real.exp x) 0 := by
    filter_upwards [Ioi_mem_nhds hs, continuousAt_const.eventually_lt ha hx] with u hu hxu
    exact logStockPremium_eq_payoff_of_le_logStockBoundary hb hu hxu.le
  have hZero := (hasDerivAt_const s (max (1 - Real.exp x) 0)).congr_of_eventuallyEq he
  have h := hTime hs hx
  rw [show x - a s = y by dsimp [x]; ring] at h
  exact h.unique hZero

/-- The Gaussian velocity profile vanishes on the open exercise side
when the boundary is differentiable at positive maturities. -/
theorem logStockStefanProfile_eq_zero_of_neg {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    {s y : ℝ} (hs : 0 < s) (hy : y < 0) :
    logStockStefanProfile p b (diffusionDiscountRate p) s y = 0 :=
  logStockStefanProfile_eq_zero_of_neg_of_time_deriv hb
    (hasDerivAt_logStockPremium_time_eq_stefanProfile_of_lt_logStockBoundary hb hDiff) hs hy

/-- Local Lipschitz regularity alone suffices for the Gaussian velocity
profile to vanish on the open exercise side. -/
theorem logStockStefanProfile_eq_zero_of_neg_of_tailLipschitz {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b)
    (hTail : ∀ ε > 0, ∃ C ≥ (0 : ℝ), ∀ s ≥ ε, ∀ t ≥ s,
      extendedLogBoundary p b t - extendedLogBoundary p b s ≤ C * (t - s))
    {s y : ℝ} (hs : 0 < s) (hy : y < 0) :
    logStockStefanProfile p b (diffusionDiscountRate p) s y = 0 :=
  logStockStefanProfile_eq_zero_of_neg_of_time_deriv hb
    (fun hs hx ↦ hasDerivAt_logStockPremium_time_eq_stefanProfile_of_tailLipschitz hb hTail hs hx.ne) hs hy

/-- The stopping-side identity for the log boundary extended constantly
to negative times. -/
theorem clampedLogStockStefanProfile_eq_zero_of_neg_of_tailLipschitz
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    (hTail : ∀ ε > 0, ∃ C ≥ (0 : ℝ), ∀ s ≥ ε, ∀ t ≥ s,
      extendedLogBoundary p b t - extendedLogBoundary p b s ≤ C * (t - s))
    {s y : ℝ} (hs : 0 < s) (hy : y < 0) :
    let a := fun u ↦ logStockBoundary p b (max u 0)
    stefanProfile (diffusionDiscountRate p) s (a s) (fun h ↦ a s - a (s - h))
      (fun h ↦ deriv a (s - h)) y = 0 := by
  let a := fun u ↦ logStockBoundary p b (max u 0)
  let v := logStockBoundary p b
  let k := diffusionDiscountRate p
  have has : a s = v s := by dsimp [a, v]; rw [max_eq_left hs.le]
  have hEq : (∫ h in (0 : ℝ)..s, stefanSource k (fun h ↦ a s - a (s - h))
      (fun h ↦ deriv a (s - h)) y h) =
      ∫ h in (0 : ℝ)..s, stefanSource k (fun h ↦ v s - v (max (s - h) 0))
        (fun h ↦ deriv v (s - h)) y h := by
    apply intervalIntegral.integral_congr_Ioo_of_le hs.le
    intro h hh
    have he : a =ᶠ[𝓝 (s - h)] v := by
      filter_upwards [Ioi_mem_nhds (sub_pos.mpr hh.2)] with u hu
      exact congrArg v (max_eq_left (mem_Ioi.mp hu).le)
    simp only [stefanSource, has, he.deriv_eq]
    rfl
  change stefanProfile k s (a s) (fun h ↦ a s - a (s - h)) (fun h ↦ deriv a (s - h)) y = 0
  unfold stefanProfile
  rw [hEq, has]
  exact logStockStefanProfile_eq_zero_of_neg_of_tailLipschitz hb hTail hs hy

end AmericanPut
