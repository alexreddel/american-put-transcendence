import AmericanPut.Analysis.StefanInitialRestart
import AmericanPut.Analysis.StefanSourceRestart

/-!
# Heat restart for a weighted wall source and finite initial data
-/

namespace AmericanPut

open MeasureTheory Set
open scoped Interval

set_option maxHeartbeats 950000 in
/-- The initial evolution and the moving source add to a full-line mild solution.
The Gaussian contribution from the wall is even in the wall coordinate. -/
theorem stefanWeightedLayer_eq_heatDuhamel_from_time
    {a g f ρ : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (haM : Measurable a) (hgM : Measurable g) (hfM : Measurable f)
    (hρM : Measurable ρ) (hρ : Integrable ρ μ) {k s t M : ℝ}
    (hs : 0 < s) (hst : s < t) (hk : 0 ≤ k) (hM : 0 ≤ M) (y : ℝ)
    (ha : ContinuousOn a (Icc 0 t)) (hDiff : ∀ u ∈ Ioo 0 t, HasDerivAt a (g u) u)
    (hd : ContinuousOn g (Icc s t))
    (hg : IntervalIntegrable (fun r ↦ |g r|) volume 0 t)
    (hf : IntervalIntegrable (fun r ↦ |f r|) volume 0 t)
    (hlocal : ∀ r ∈ Ioc (t / 2) t, |g r| + |f r| ≤ M) :
    let V (u x : ℝ) := stefanInitialLayer a k μ ρ u x + stefanSourceLayer a f k u x
    V t y = (∫ x : ℝ, heatGaussian (t - s) (y - x) * V s x) +
        (∫ r in s..t, heatGaussian (t - r) y * f r) +
        ∫ u in s..t, ∫ x : ℝ, heatForcingKernel k (k - 1 + g u) (t - u) y x * V u x := by
  dsimp only
  let I := stefanInitialLayer a k μ ρ
  let R := stefanSourceLayer a f k
  let K := fun x : ℝ ↦ heatGaussian (t - s) (y - x)
  let J := fun u x : ℝ ↦ heatForcingKernel k (k - 1 + g u) (t - u) y x
  obtain ⟨hII, hI⟩ := stefanInitialLayer_eq_heatDuhamel_from_time haM hgM hρM hρ hs hst hk y
    (ha.mono (Icc_subset_Icc_left hs.le)) hd (fun u hu ↦ hDiff u ⟨hs.trans hu.1, hu.2⟩)
  obtain ⟨hRI, hR⟩ := stefanSourceLayer_eq_heatDuhamel_from_time haM hgM hfM hs hst hk hM y ha hDiff hg hf hlocal
  have hKM : Measurable K := by unfold K heatGaussian; fun_prop
  have hK x := heatGaussian_bound (sub_pos.mpr hst) (y - x)
  have hKI := integrable_mul_stefanInitialLayer (a := a) (k := k) hρM hρ hKM hs hK
  have hKR := integrable_mul_stefanSourceLayer (k := k) haM hfM hKM hs hk hK
    (hf.1.mono_set (Ioc_subset_Ioc_right hst.le))
  change I t y + R t y = (∫ x, K x * (I s x + R s x)) +
    (∫ r in s..t, heatGaussian (t - r) y * f r) +
    ∫ u in s..t, ∫ x, J u x * (I u x + R u x)
  change Integrable (fun x ↦ K x * I s x) at hKI
  change Integrable (fun x ↦ K x * R s x) at hKR
  simp only [mul_add]
  rw [integral_add hKI hKR]
  have hJ : (∫ u in s..t, ∫ x, J u x * I u x + J u x * R u x) =
      (∫ u in s..t, ∫ x, J u x * I u x) + ∫ u in s..t, ∫ x, J u x * R u x := by
    rw [← intervalIntegral.integral_add hII hRI]
    apply intervalIntegral.integral_congr_Ioo_of_le hst.le
    intro u hu
    have hu₀ := hs.trans hu.1
    have hJM := measurable_heatForcingKernel k (k - 1 + g u) (t - u) y
    have hJbound := norm_heatForcingKernel_le (sub_pos.mpr hu.2) k (k - 1 + g u) y
    have hLeft : Integrable (fun x ↦ J u x * I u x) :=
      integrable_mul_stefanInitialLayer hρM hρ hJM hu₀ hJbound
    have hRight : Integrable (fun x ↦ J u x * R u x) :=
      integrable_mul_stefanSourceLayer haM hfM hJM hu₀ hk hJbound
        (hf.1.mono_set (Ioc_subset_Ioc_right hu.2.le))
    exact integral_add hLeft hRight
  rw [hJ]
  change I t y = (∫ x, K x * I s x) + ∫ u in s..t, ∫ x, J u x * I u x at hI
  change R t y = (∫ x, K x * R s x) + (∫ r in s..t, heatGaussian (t - r) y * f r) +
    ∫ u in s..t, ∫ x, J u x * R u x at hR
  rw [hI, hR]
  ring

end AmericanPut
