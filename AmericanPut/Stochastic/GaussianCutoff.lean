import AmericanPut.Analysis.SpatialCutoff
import AmericanPut.Stochastic.GaussianCutoffError
import AmericanPut.Stochastic.GaussianSourceCutoff
import AmericanPut.Stochastic.Premium.WeakEquation

/-! # Whole-line adjoint balance for the optimal stopping price -/

namespace AmericanPut.Stochastic

open Analysis Filter Function MeasureTheory Set
open MathFin.BlackScholes.AmericanPut.Boundary
open MathFin.BlackScholes.AmericanPut.Stopping
open scoped ContDiff Interval Topology

private theorem canonicalPrice_norm_le_one {k : ℝ} (hk : 0 ≤ k) (y t : ℝ) :
    ‖canonicalPrice k 0 y t‖ ≤ 1 := by
  have h := canonicalPrice_bounds (h := 0) hk y t
  rw [Real.norm_of_nonneg ((putPayoff_nonneg y).trans h.1)]
  exact h.2

private theorem price_kernel_integrable {k x T t : ℝ} (hk : 0 ≤ k) (ht : t < T) :
    Integrable (fun y ↦ canonicalPrice k 0 y t * adjointPutKernel k x T y t) := by
  refine (adjointPutKernel_integrable k x T ht).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
  · exact (((canonicalPrice_continuous (h := 0) hk).comp
      (show Continuous (fun y : ℝ ↦ (y, t)) by fun_prop)).aestronglyMeasurable).mul
      (adjointPutKernel_integrable k x T ht).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (adjointPutKernel_nonneg k x T y t)]
    exact mul_le_of_le_one_left (adjointPutKernel_nonneg k x T y t)
      (canonicalPrice_norm_le_one hk y t)

private theorem integral_of_cutoff_support {R : ℝ} {f : ℝ → ℝ}
    (hzero : ∀ y, 2 * R ≤ |y| → f y = 0) :
    (∫ y in (-2 * R)..(2 * R), f y) = ∫ y : ℝ, f y := by
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro y hy
  have hlt : |y| < 2 * R := lt_of_not_ge fun h ↦ hy (hzero y h)
  obtain ⟨hl, hr⟩ := abs_lt.mp hlt
  exact ⟨by linarith, hr.le⟩

private theorem cutoff_price_integrable {k x T R t : ℝ} (hk : 0 ≤ k) (ht : t < T) :
    Integrable (fun y ↦ spatialCutoff R y *
      (canonicalPrice k 0 y t * adjointPutKernel k x T y t)) := by
  apply (price_kernel_integrable hk ht).bdd_mul
    (c := 1) (spatialCutoff_contDiff R).continuous.aestronglyMeasurable
  exact Eventually.of_forall fun y ↦
    (Real.norm_of_nonneg (spatialCutoff_nonneg R y)).trans_le (spatialCutoff_le_one R y)

private theorem adjointPutKernel_contDiff_space (k x T : ℝ) {t : ℝ} (ht : t < T) :
    ContDiff ℝ 2 (fun y ↦ adjointPutKernel k x T y t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  have hpair : ContDiff ℝ (2 : ℕ∞ω) (fun v : ℝ ↦ (v, t)) := contDiff_id.prodMk contDiff_const
  have hH : ContDiffAt ℝ 2 (uncurry (adjointPutKernel k x T)) (y, t) :=
    (adjointPutKernel_contDiffAt k x T ht).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  exact ContDiffAt.fun_comp (f := fun v : ℝ ↦ (v, t))
    (g := uncurry (adjointPutKernel k x T)) y hH hpair.contDiffAt

private theorem cutoffSource_intervalIntegrable {k x T R a b : ℝ} (hk : 0 < k)
    (hab : a ≤ b) (hb : b < T) : IntervalIntegrable (cutoffSource k x T R) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hJ : Integrable (fun _ : ℝ ↦ k) (volume.restrict (Ioc a b)) := integrable_const _
  refine hJ.mono' (cutoffSource_measurable hk x T R).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact cutoffSource_norm_le hk.le x T R (ht.2.trans_lt hb)

private noncomputable def cutoffPrice (k x T R t : ℝ) : ℝ :=
  ∫ y : ℝ, spatialCutoff R y * (canonicalPrice k 0 y t * adjointPutKernel k x T y t)

private theorem cutoffPrice_rect_boundary {k x T R t : ℝ} (hR : 0 < R) (ht : t < T)
    {y : ℝ} (hy : 2 * R ≤ |y|) :
    spatialCutoff R y * adjointPutKernel k x T y t = 0 ∧
      deriv (fun v ↦ spatialCutoff R v * adjointPutKernel k x T v t) y = 0 := by
  have hχ := spatialCutoff_eq_zero hR hy
  have hχ' := deriv_spatialCutoff_eq_zero hR hy
  have hHd := (adjointPutKernel_contDiff_space k x T ht).differentiable (by norm_num)
  constructor
  · rw [hχ, zero_mul]
  · rw [deriv_fun_mul ((spatialCutoff_contDiff R).differentiable (by simp) y) (hHd y),
      hχ, hχ', zero_mul, zero_mul, add_zero]

private theorem cutoffPrice_rect_endpoints {k x T R a b : ℝ}
    (hk : 0 ≤ k) (hR : 0 < R) (ha : a < T) (hb : b < T) :
    (∫ y in (-2 * R)..(2 * R),
      canonicalPrice k 0 y b * (spatialCutoff R y * adjointPutKernel k x T y b) -
      canonicalPrice k 0 y a * (spatialCutoff R y * adjointPutKernel k x T y a)) =
      cutoffPrice k x T R b - cutoffPrice k x T R a := by
  rw [integral_of_cutoff_support (fun y hy ↦ by
    simp only [spatialCutoff_eq_zero hR hy, zero_mul, mul_zero, sub_zero])]
  have hmul (y t : ℝ) : canonicalPrice k 0 y t * (spatialCutoff R y * adjointPutKernel k x T y t) =
      spatialCutoff R y * (canonicalPrice k 0 y t * adjointPutKernel k x T y t) := mul_left_comm ..
  simp_rw [hmul]
  exact integral_sub (cutoff_price_integrable hk hb) (cutoff_price_integrable hk ha)

set_option maxHeartbeats 700000 in
private theorem canonicalPrice_cutoff_interval {k x T a b R : ℝ}
    (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) (hb : b < T) (hR : 1 ≤ R) :
    cutoffPrice k x T R b - cutoffPrice k x T R a =
      (∫ t in a..b, adjointCutoffError k x T R t) + ∫ t in a..b, cutoffSource k x T R t := by
  let H := adjointPutKernel k x T
  let χ := spatialCutoff R
  let φ : ℝ → ℝ → ℝ := fun y t ↦ χ y * H y t
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have htest (z : ℝ × ℝ) (hz : z ∈ Icc (-2 * R) (2 * R) ×ˢ Icc a b) :
      ContDiffAt ℝ ∞ (uncurry φ) z := by
    have hχ : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ ↦ χ v.1) z :=
      (spatialCutoff_contDiff R).contDiffAt.comp z contDiffAt_fst
    exact hχ.mul (adjointPutKernel_contDiffAt k x T (hz.2.2.trans_lt hb))
  have hrect := canonicalPrice_adjoint_rectangle (φ := φ) hk ha hab
    (show -2 * R ≤ 2 * R by linarith) htest
      (fun t ht ↦ cutoffPrice_rect_boundary (k := k) (x := x) hRpos (ht.2.trans_lt hb)
        (show 2 * R ≤ |-2 * R| by rw [abs_of_nonpos (by linarith)]; linarith))
      (fun t ht ↦ cutoffPrice_rect_boundary (k := k) (x := x) hRpos (ht.2.trans_lt hb)
        (show 2 * R ≤ |2 * R| by rw [abs_of_nonneg (by positivity)]))
  change (∫ y in (-2 * R)..(2 * R), canonicalPrice k 0 y b *
      (χ y * H y b) - canonicalPrice k 0 y a * (χ y * H y a)) = _ at hrect
  rw [cutoffPrice_rect_endpoints hk.le hRpos (hab.trans_lt hb) hb] at hrect
  rw [← intervalIntegral.integral_add (adjointCutoffError_intervalIntegrable hk.le hR hab hb)
    (cutoffSource_intervalIntegrable hk hab hb)]
  refine hrect.trans (intervalIntegral.integral_congr fun t ht ↦ ?_)
  rw [uIcc_of_le hab] at ht
  have htT := ht.2.trans_lt hb
  have ht₀ : 0 ≤ t := ha.le.trans ht.1
  have hA (y : ℝ) : deriv (φ y) t + deriv (deriv (fun v ↦ φ v t)) y -
      (k - 1) * deriv (fun v ↦ φ v t) y - k * φ y t = adjointCutoffResidual k x T R y t :=
    pricingAdjoint_mul_spatialCutoff (H := H) k R y t
      (adjointPutKernel_contDiff_space k x T htT) (adjointPutKernel_equation k x T y htT)
  have hS (y : ℝ) : (if y ≤ canonicalLogBoundary k 0 t then k else 0) * φ y t =
      χ y * (if y ≤ canonicalLogBoundary k 0 (max t 0) then k * H y t else 0) := by
    rw [max_eq_left ht₀]
    split_ifs <;> simp only [φ, mul_zero, zero_mul, mul_left_comm]
  simp_rw [hA, hS]
  rw [integral_of_cutoff_support (fun y hy ↦ by
    simp only [adjointCutoffResidual_eq_zero hRpos hy, χ, spatialCutoff_eq_zero hRpos hy,
      mul_zero, zero_mul, add_zero])]
  exact integral_add (adjointCutoffError_spatialIntegrable hk.le hR htT)
    (cutoffSource_integrable_space k x T R htT)

/-- The whole-line Gaussian adjoint balance on a positive subinterval of maturity. -/
theorem canonicalPrice_adjoint_interval {k x T a b : ℝ}
    (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
    (∫ y : ℝ, canonicalPrice k 0 y b * adjointPutKernel k x T y b) -
      (∫ y : ℝ, canonicalPrice k 0 y a * adjointPutKernel k x T y a) =
    ∫ t in a..b, k * (∫ y in Iic (canonicalLogBoundary k 0 t), adjointPutKernel k x T y t) := by
  have hJ₁ := tendsto_spatialCutoff_integral (price_kernel_integrable (k := k) (x := x) hk.le hb)
  have hJ₀ := tendsto_spatialCutoff_integral
    (price_kernel_integrable (k := k) (x := x) hk.le (hab.trans_lt hb))
  have hlim := (tendsto_cutoff_error (x := x) hk.le hab hb).add
    (tendsto_cutoffSource (x := x) hk ha.le hab hb)
  rw [zero_add] at hlim
  apply tendsto_nhds_unique ((hJ₁.sub hJ₀).congr' ?_) hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact canonicalPrice_cutoff_interval hk ha hab hb hR

end AmericanPut.Stochastic
