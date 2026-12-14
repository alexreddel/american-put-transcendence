import AmericanPut.Analysis.Normalization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Log-stock boundary in diffusion time

These are the original log-stock coordinates of Section 2, before the
heat-conjugating change of variables in Section 3.
-/

namespace AmericanPut

open MeasureTheory Set
open scoped Interval

/-- Diffusion time satisfies s = σ² τ / 2. -/
noncomputable def diffusionTimeScale (p : Parameters) : ℝ := p.volatility ^ 2 / 2

/-- The log-stock exercise boundary in diffusion time. -/
noncomputable def logStockBoundary (p : Parameters) (b : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.log (b (s / diffusionTimeScale p) / p.strike)

theorem diffusionTimeScale_pos (p : Parameters) : 0 < diffusionTimeScale p :=
  div_pos (sq_pos_of_pos p.volatility_pos) (by norm_num)

variable {p : Parameters} {b : ℝ → ℝ}

theorem logStockBoundary_zero (hb : IsExerciseBoundary p b) :
    logStockBoundary p b 0 = 0 := by
  simp [logStockBoundary, hb.expiry, p.strike_pos.ne']

theorem logStockBoundary_lower (hb : IsExerciseBoundary p b) {s : ℝ} (hs : 0 ≤ s) :
    Real.log (perpetualBoundary p / p.strike) ≤ logStockBoundary p b s := by
  exact Real.log_le_log (div_pos (perpetualBoundary_pos p) p.strike_pos)
    (div_le_div_of_nonneg_right
      (perpetualBoundary_le_boundary hb (div_nonneg hs (diffusionTimeScale_pos p).le))
      p.strike_pos.le)

theorem antitoneOn_logStockBoundary (hb : IsExerciseBoundary p b) :
    AntitoneOn (logStockBoundary p b) (Ici (0 : ℝ)) := by
  intro s hs t ht hst
  have hscale := diffusionTimeScale_pos p
  apply Real.log_le_log (div_pos (boundary_pos_of_nonneg hb (div_nonneg ht hscale.le)) p.strike_pos)
  exact div_le_div_of_nonneg_right (hb.antitone (div_nonneg hs hscale.le)
    (div_nonneg ht hscale.le) (div_le_div_of_nonneg_right hst hscale.le)) p.strike_pos.le

theorem continuousOn_logStockBoundary (hb : IsExerciseBoundary p b) :
    ContinuousOn (logStockBoundary p b) (Ici 0) := by
  have hscale := diffusionTimeScale_pos p
  have hmaps : MapsTo (fun s : ℝ ↦ s / diffusionTimeScale p) (Ici 0) (Ici 0) :=
    fun s hs ↦ mem_Ici.mpr (div_nonneg (show 0 ≤ s from hs) hscale.le)
  have hc := hb.continuous.comp (continuous_id.div_const _).continuousOn hmaps
  exact (hc.div_const _).log fun s hs ↦
    (div_pos (boundary_pos_of_nonneg hb (hmaps hs)) p.strike_pos).ne'

theorem hasDerivAt_logStockBoundary (hb : IsExerciseBoundary p b) {s d : ℝ} (hs : 0 ≤ s)
    (hd : HasDerivAt b d (s / diffusionTimeScale p)) :
    HasDerivAt (logStockBoundary p b) (d / (diffusionTimeScale p * b (s / diffusionTimeScale p))) s := by
  let c := diffusionTimeScale p
  have hscale : 0 < c := diffusionTimeScale_pos p
  have hstock := boundary_pos_of_nonneg hb (div_nonneg hs hscale.le)
  have hc : HasDerivAt (fun t : ℝ ↦ t / c) (1 / c) s := (hasDerivAt_id s).div_const c
  have h := ((hd.comp s hc).div_const p.strike).log (div_pos hstock p.strike_pos).ne'
  change HasDerivAt (logStockBoundary p b) (d * (1 / c) / p.strike / (b (s / c) / p.strike)) s at h
  refine h.congr_deriv ?_
  change d * (1 / c) / p.strike / (b (s / c) / p.strike) = d / (c * b (s / c))
  field_simp [hscale.ne', hstock.ne', p.strike_pos.ne']

theorem differentiableAt_logStockBoundary_of_stock (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    {s : ℝ} (hs : 0 < s) : DifferentiableAt ℝ (logStockBoundary p b) s :=
  (hasDerivAt_logStockBoundary hb hs.le (hDiff s hs).hasDerivAt).differentiableAt

/-- A secant from expiry bounds the negative slope at a positive maturity.
Differentiability is only needed at that maturity. -/
theorem neg_boundary_deriv_le_secant (hb : IsExerciseBoundary p b)
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) b) {t d : ℝ} (ht : 0 < t) (hd : HasDerivAt b d t) :
    0 ≤ -d ∧ -d ≤ (p.strike - perpetualBoundary p) / t := by
  have hnonpos : d ≤ 0 := by
    rw [← hd.deriv, ← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
    exact hb.antitone.derivWithin_nonpos
  have hsec := hconv.slope_le_of_hasDerivAt (self_mem_Ici : (0 : ℝ) ∈ Ici 0)
    (mem_Ici.mpr ht.le) ht hd
  rw [slope_def_field, hb.expiry, sub_zero] at hsec
  refine ⟨neg_nonneg.mpr hnonpos, ?_⟩
  calc
    -d ≤ -( (b t - p.strike) / t) := neg_le_neg hsec
    _ = (p.strike - b t) / t := by rw [← neg_div, neg_sub]
    _ ≤ (p.strike - perpetualBoundary p) / t :=
      div_le_div_of_nonneg_right (sub_le_sub_left (perpetualBoundary_le_boundary hb ht.le) _) ht.le

/-- In diffusion time the log-boundary velocity is bounded on every time tail. -/
theorem norm_logStockBoundary_deriv_le (hb : IsExerciseBoundary p b)
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) b) {s ε d : ℝ} (hε : 0 < ε) (hs : ε ≤ s)
    (hd : HasDerivAt b d (s / diffusionTimeScale p)) :
    |deriv (logStockBoundary p b) s| ≤
      (p.strike - perpetualBoundary p) / (ε * perpetualBoundary p) := by
  have hspos := hε.trans_le hs
  have hc := diffusionTimeScale_pos p
  have ht := div_pos hspos hc
  have hstock := perpetualBoundary_le_boundary hb ht.le
  have hstockpos := (perpetualBoundary_pos p).trans_le hstock
  have hneg := neg_boundary_deriv_le_secant hb hconv ht hd
  have hd' := (hasDerivAt_logStockBoundary hb hspos.le hd).deriv
  rw [hd', abs_div, abs_of_nonneg (mul_pos hc hstockpos).le,
    abs_of_nonpos (neg_nonneg.mp hneg.1)]
  have hK : perpetualBoundary p ≤ p.strike :=
    (perpetualBoundary_le_boundary hb (t := 0) le_rfl).trans_eq hb.expiry
  have hk : 0 ≤ p.strike - perpetualBoundary p := sub_nonneg.mpr hK
  calc
    -d / (diffusionTimeScale p * b (s / diffusionTimeScale p)) ≤
        ((p.strike - perpetualBoundary p) / (s / diffusionTimeScale p)) /
          (diffusionTimeScale p * b (s / diffusionTimeScale p)) :=
      div_le_div_of_nonneg_right hneg.2 (mul_pos hc hstockpos).le
    _ = (p.strike - perpetualBoundary p) / (s * b (s / diffusionTimeScale p)) := by
      field_simp [hc.ne', hspos.ne', hstockpos.ne']
    _ ≤ (p.strike - perpetualBoundary p) / (ε * perpetualBoundary p) :=
      div_le_div_of_nonneg_left hk (mul_pos hε (perpetualBoundary_pos p))
        (mul_le_mul hs hstock (perpetualBoundary_pos p).le hspos.le)

/-- The total variation of the log boundary before any positive time is the
drop from expiry. No differentiability is required at expiry. -/
theorem intervalIntegrable_abs_deriv_logStockBoundary_of_differentiable (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ (logStockBoundary p b) s) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s ↦ |deriv (logStockBoundary p b) s|) volume 0 T ∧
      (∫ s in (0 : ℝ)..T, |deriv (logStockBoundary p b) s|) = -logStockBoundary p b T := by
  let a := logStockBoundary p b
  have hsub : Icc 0 T ⊆ Ici 0 := fun _ hs ↦ hs.1
  have hcont : ContinuousOn (fun s ↦ -a s) (Icc 0 T) :=
    ((continuousOn_logStockBoundary hb).mono hsub).neg
  have hderiv (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt (fun q ↦ -a q) |deriv a s| s := by
    have hnonpos : deriv a s ≤ 0 := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hs.1)]
      exact (antitoneOn_logStockBoundary hb).derivWithin_nonpos
    rw [abs_of_nonpos hnonpos]
    exact (hDiff s hs.1).hasDerivAt.neg
  have hi : IntervalIntegrable (fun s ↦ |deriv a s|) volume 0 T := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · rwa [uIcc_of_le hT]
    · simpa only [min_eq_left hT, max_eq_right hT] using hderiv
    · exact fun s _ ↦ abs_nonneg (deriv a s)
  refine ⟨hi, ?_⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont hderiv hi
  simpa only [a, logStockBoundary_zero hb, neg_zero, sub_zero] using he

theorem intervalIntegrable_abs_deriv_logStockBoundary (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p)) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s ↦ |deriv (logStockBoundary p b) s|) volume 0 T ∧
      (∫ s in (0 : ℝ)..T, |deriv (logStockBoundary p b) s|) = -logStockBoundary p b T :=
  intervalIntegrable_abs_deriv_logStockBoundary_of_differentiable hb
    (fun _ hs ↦ differentiableAt_logStockBoundary_of_stock hb hDiff hs) hT

/-- The perpetual boundary bounds the total variation uniformly in maturity. -/
theorem integral_abs_deriv_logStockBoundary_le (hb : IsExerciseBoundary p b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p)) {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in (0 : ℝ)..T, |deriv (logStockBoundary p b) s|) ≤
      -Real.log (perpetualBoundary p / p.strike) := by
  rw [(intervalIntegrable_abs_deriv_logStockBoundary hb hDiff hT).2]
  exact neg_le_neg (logStockBoundary_lower hb hT)

/-- The secant bound gives the Lipschitz constant of every positive time tail. -/
theorem abs_logStockBoundary_sub_le (hb : IsExerciseBoundary p b)
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) b)
    (hDiff : ∀ s > 0, DifferentiableAt ℝ b (s / diffusionTimeScale p))
    {ε s t : ℝ} (hε : 0 < ε) (hs : ε ≤ s) (ht : ε ≤ t) :
    |logStockBoundary p b s - logStockBoundary p b t| ≤
      ((p.strike - perpetualBoundary p) / (ε * perpetualBoundary p)) * |s - t| := by
  simp only [← Real.norm_eq_abs]
  exact (convex_Ici ε).norm_image_sub_le_of_norm_deriv_le
    (fun q hq ↦ (hasDerivAt_logStockBoundary hb (hε.trans_le hq).le
      (hDiff q (hε.trans_le hq)).hasDerivAt).differentiableAt)
    (fun q hq ↦ (Real.norm_eq_abs _).trans_le
      (norm_logStockBoundary_deriv_le hb hconv hε hq (hDiff q (hε.trans_le hq)).hasDerivAt))
    ht hs

end AmericanPut
