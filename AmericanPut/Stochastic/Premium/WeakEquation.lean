import AmericanPut.Stochastic.Premium.CanonicalSlices
import Mathlib.MeasureTheory.Integral.Prod

/-! # Testing the canonical price against the adjoint pricing operator -/

namespace AmericanPut.Stochastic

open Filter Function MeasureTheory Set
open MathFin.BlackScholes.AmericanPut.Boundary MathFin.BlackScholes.AmericanPut.Stopping
open scoped Topology ContDiff

set_option maxHeartbeats 400000

private theorem absolutelyContinuousOnInterval_of_smoothAt {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ y ∈ Icc a b, ContDiffAt ℝ 1 f y) :
    AbsolutelyContinuousOnInterval f a b := by
  have hc : ContinuousOn f (Icc a b) := fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt
  have hd : ContinuousOn (deriv f) (Icc a b) := by
    intro y hy
    have h := (hf y hy).derivWithin (m := 0) (by norm_num)
    exact h.continuousAt.continuousWithinAt
  exact absolutelyContinuousOnInterval_of_differentiable_off_point (c := a) hab hc
    (fun y hy _ ↦ (hf y (Ioo_subset_Icc_self hy)).differentiableAt (by norm_num))
    (hd.intervalIntegrable_of_Icc hab)

private theorem definite_adjoint_spatial_integral {k t A B : ℝ} {φ η : ℝ → ℝ}
    (hk : 0 < k) (ht : 0 < t) (hAB : A ≤ B)
    (hφ : ∀ x ∈ Icc A B, ContDiffAt ℝ ∞ φ x) (hη : ContinuousOn η (Icc A B))
    (hφA : φ A = 0 ∧ deriv φ A = 0) (hφB : φ B = 0 ∧ deriv φ B = 0) :
    (∫ x in A..B, deriv (canonicalPrice k 0 x) t * φ x + canonicalPrice k 0 x t * η x) =
      ∫ x in A..B, canonicalPrice k 0 x t *
        (η x + deriv (deriv φ) x - (k - 1) * deriv φ x - k * φ x) +
        (if x ≤ canonicalLogBoundary k 0 t then k else 0) * φ x := by
  let F := fun x ↦ canonicalPrice k 0 x t
  let S := fun x ↦ if x ≤ canonicalLogBoundary k 0 t then k else 0
  obtain ⟨hF, hF'⟩ : AbsolutelyContinuousOnInterval F A B ∧
      AbsolutelyContinuousOnInterval (deriv F) A B :=
    canonicalPrice_spatial_absolutelyContinuous hk ht hAB
  have hφ₀ := absolutelyContinuousOnInterval_of_smoothAt hAB
    (fun x hx ↦ (hφ x hx).of_le (by simp))
  have hφ₁ : AbsolutelyContinuousOnInterval (deriv φ) A B :=
    absolutelyContinuousOnInterval_of_smoothAt hAB
      (fun x hx ↦ (hφ x hx).derivWithin (m := 1) (by simp))
  have hη' : ContinuousOn η (uIcc A B) := by simpa [uIcc_of_le hAB] using hη
  have h₁ := hF'.intervalIntegrable_deriv.mul_continuousOn hφ₀.continuousOn
  have h₂ := (hF.intervalIntegrable_deriv.mul_continuousOn hφ₀.continuousOn).const_mul (k - 1)
  have h₃ : IntervalIntegrable (fun x ↦ -k * (F x * φ x)) volume A B :=
    ((hF.continuousOn.mul hφ₀.continuousOn).intervalIntegrable (μ := volume)).const_mul (-k)
  have h₄ : IntervalIntegrable (fun x ↦ S x * φ x) volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB]
    have hbase := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hAB).1
      ((hφ₀.continuousOn.const_mul k).intervalIntegrable (μ := volume))
    convert hbase.indicator (t := Iic (canonicalLogBoundary k 0 t)) measurableSet_Iic using 1
    ext x
    simp only [S, indicator_apply, mem_Iic]
    split <;> simp
  have h₅ : IntervalIntegrable (fun x ↦ F x * η x) volume A B :=
    (hF.continuousOn.mul hη').intervalIntegrable (μ := volume)
  have h₁' := hφ₁.intervalIntegrable_deriv.continuousOn_mul hF.continuousOn
  have h₂' := (hφ₀.intervalIntegrable_deriv.continuousOn_mul hF.continuousOn).const_mul (-(k - 1))
  calc
    _ = ∫ x in A..B, deriv (deriv F) x * φ x +
          ((k - 1) * (deriv F x * φ x) +
          ((-k) * (F x * φ x) + (S x * φ x + F x * η x))) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne (canonicalLogBoundary k 0 t)] with x hx _
      rw [canonicalPrice_pde_off_boundary hk ht hx]
      change (deriv (deriv F) x + (k - 1) * deriv F x - k * F x + S x) * φ x + F x * η x = _
      ring
    _ = ∫ x in A..B, F x * deriv (deriv φ) x +
          (-(k - 1) * (F x * deriv φ x) + ((-k) * (F x * φ x) + (S x * φ x + F x * η x))) := by
      rw [intervalIntegral.integral_add h₁ (h₂.add (h₃.add (h₄.add h₅))),
        intervalIntegral.integral_add h₂ (h₃.add (h₄.add h₅)),
        intervalIntegral.integral_add h₁' (h₂'.add (h₃.add (h₄.add h₅))),
        intervalIntegral.integral_add h₂' (h₃.add (h₄.add h₅)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_deriv_mul_of_zero_endpoints hF hφ₀ hφA.1 hφB.1,
        integral_secondDeriv_mul_of_zero_endpoints hF hF' hφ₀ hφ₁ hφA.1 hφB.1 hφA.2 hφB.2]
      ring
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x _
      change _ = F x * (η x + deriv (deriv φ) x - (k - 1) * deriv φ x - k * φ x) + S x * φ x
      ring

/-- The time derivative of the canonical value is integrable on each compact
rectangle. Its time integral is bounded by the normalized strike. -/
theorem canonicalPrice_time_deriv_integrableOn {k A B a b : ℝ}
    (hk : 0 < k) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun z : ℝ × ℝ ↦ deriv (canonicalPrice k 0 z.1) z.2)
      (Icc A B ×ˢ Icc a b) := by
  let μ : Measure ℝ := volume.restrict (Icc A B)
  let ν : Measure ℝ := volume.restrict (Icc a b)
  let D := fun z : ℝ × ℝ ↦ deriv (canonicalPrice k 0 z.1) z.2
  have hm : μ.prod ν = volume.restrict (Icc A B ×ˢ Icc a b) := Measure.prod_restrict _ _
  change Integrable D (volume.restrict _)
  rw [← hm]
  have hD' : StronglyMeasurable D := stronglyMeasurable_deriv_with_param
    (show Continuous (uncurry (canonicalPrice k 0)) from canonicalPrice_continuous hk.le)
  have hD : AEStronglyMeasurable D (μ.prod ν) := hD'.aestronglyMeasurable
  refine (integrable_prod_iff hD).2 ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1
      (canonicalPrice_time_absolutelyContinuous hk ha hab x).intervalIntegrable_deriv
  · let : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    apply (integrable_const (1 : ℝ)).mono' hD.norm.integral_prod_right'
    apply Eventually.of_forall
    intro x
    have hnonneg (t : ℝ) : 0 ≤ deriv (canonicalPrice k 0 x) t :=
      canonicalPrice_time_deriv_nonneg hk.le x t
    have heq : (∫ t, ‖D (x, t)‖ ∂ν) = canonicalPrice k 0 x b - canonicalPrice k 0 x a := by
      simp_rw [D, Real.norm_of_nonneg (hnonneg _)]
      change (∫ t in Icc a b, deriv (canonicalPrice k 0 x) t) = _
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      exact (canonicalPrice_time_absolutelyContinuous hk ha hab x).integral_deriv_eq_sub
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), heq]
    linarith [(canonicalPrice_bounds (h := 0) hk.le x b).2,
      (putPayoff_nonneg x).trans (canonicalPrice_bounds (h := 0) hk.le x a).1]

private theorem test_time_deriv_continuousOn {φ : ℝ → ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hφ : ∀ z ∈ s, ContDiffAt ℝ ∞ (uncurry φ) z) :
    ContinuousOn (fun z : ℝ × ℝ ↦ deriv (φ z.1) z.2) s := by
  have hD : ContinuousOn (fun z ↦ fderiv ℝ (uncurry φ) z (0, 1)) s := by
    intro z hz
    exact (((hφ z hz).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  refine hD.congr (fun z hz ↦ ?_)
  have hf := ((hφ z hz).differentiableAt (by simp)).hasFDerivAt
  have hg : HasDerivAt (fun t : ℝ ↦ (z.1, t)) (0, 1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  exact ((hf.comp_hasDerivAt z.2 hg).deriv : _)

/-- The weak pricing equation on a finite rectangle. The test and its first
spatial derivative vanish at the two spatial endpoints. -/
theorem canonicalPrice_adjoint_rectangle {k A B a b : ℝ} {φ : ℝ → ℝ → ℝ}
    (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) (hAB : A ≤ B)
    (hφ : ∀ z ∈ Icc A B ×ˢ Icc a b, ContDiffAt ℝ ∞ (uncurry φ) z)
    (hleft : ∀ t ∈ Icc a b, φ A t = 0 ∧ deriv (fun x ↦ φ x t) A = 0)
    (hright : ∀ t ∈ Icc a b, φ B t = 0 ∧ deriv (fun x ↦ φ x t) B = 0) :
    (∫ x in A..B, canonicalPrice k 0 x b * φ x b - canonicalPrice k 0 x a * φ x a) =
      ∫ t in a..b, ∫ x in A..B, canonicalPrice k 0 x t *
        (deriv (φ x) t + deriv (deriv fun y ↦ φ y t) x -
          (k - 1) * deriv (fun y ↦ φ y t) x - k * φ x t) +
        (if x ≤ canonicalLogBoundary k 0 t then k else 0) * φ x t := by
  let μ : Measure ℝ := volume.restrict (Icc A B)
  let ν : Measure ℝ := volume.restrict (Icc a b)
  let F := fun x t ↦ canonicalPrice k 0 x t
  let dF := fun x t ↦ deriv (F x) t
  let dφ := fun x t ↦ deriv (φ x) t
  let H := fun x t ↦ dF x t * φ x t + F x t * dφ x t
  have hm : μ.prod ν = volume.restrict (Icc A B ×ˢ Icc a b) := Measure.prod_restrict _ _
  have hcompact := (isCompact_Icc (a := A) (b := B)).prod (isCompact_Icc (a := a) (b := b))
  have hset : MeasurableSet (Icc A B ×ˢ Icc a b) := measurableSet_Icc.prod measurableSet_Icc
  have hφc : ContinuousOn (uncurry φ) (Icc A B ×ˢ Icc a b) :=
    fun z hz ↦ (hφ z hz).continuousAt.continuousWithinAt
  have hdφc : ContinuousOn (uncurry dφ) (Icc A B ×ˢ Icc a b) := test_time_deriv_continuousOn hφ
  have hsecond : Integrable (uncurry fun x t ↦ F x t * dφ x t) (μ.prod ν) := by
    rw [hm]
    exact ((canonicalPrice_continuous hk.le).continuousOn.mul hdφc).integrableOn_compact hcompact
  have hfirst : Integrable (uncurry fun x t ↦ dF x t * φ x t) (μ.prod ν) := by
    rw [hm]
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hφc
    exact (canonicalPrice_time_deriv_integrableOn hk ha.le hab).mul_bdd
      (hφc.aestronglyMeasurable hset) (ae_restrict_of_forall_mem hset hC)
  have hInt : Integrable (uncurry H) (μ.prod ν) := hfirst.add hsecond
  calc
    _ = ∫ x in A..B, ∫ t in a..b, H x t := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hAB] at hx
      have hcφ : AbsolutelyContinuousOnInterval (φ x) a b :=
        absolutelyContinuousOnInterval_of_smoothAt hab (fun t ht ↦
          by simpa only [Function.comp_def, uncurry_apply_pair] using ((hφ (x,t) ⟨hx, ht⟩).comp t
            (show ContDiffAt ℝ ∞ (fun s : ℝ ↦ (x, s)) t by fun_prop)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
      have hcF := canonicalPrice_time_absolutelyContinuous hk ha.le hab x
      exact (hcF.integral_deriv_mul_eq_sub hcφ).symm
    _ = ∫ t in a..b, ∫ x in A..B, H x t := by
      simp only [intervalIntegral.integral_of_le hAB, intervalIntegral.integral_of_le hab,
        ← integral_Icc_eq_integral_Ioc]
      exact integral_integral_swap hInt
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      have hφx (x : ℝ) (hx : x ∈ Icc A B) : ContDiffAt ℝ ∞ (fun y ↦ φ y t) x := by
        simpa only [Function.comp_def, uncurry_apply_pair] using (hφ (x,t) ⟨hx, ht⟩).comp x
          (show ContDiffAt ℝ ∞ (fun y : ℝ ↦ (y, t)) x by fun_prop)
      have hdφx : ContinuousOn (fun x ↦ deriv (φ x) t) (Icc A B) :=
        hdφc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx ↦ ⟨hx, ht⟩)
      exact definite_adjoint_spatial_integral hk (ha.trans_le ht.1) hAB hφx hdφx
        (hleft t ht) (hright t ht)

end AmericanPut.Stochastic
