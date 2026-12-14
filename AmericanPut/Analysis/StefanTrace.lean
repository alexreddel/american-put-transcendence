import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The trace and flattening identities for the American put equation

The time coordinate is the first coordinate. Differentials at the free
boundary are taken within the closed continuation region.
-/

namespace AmericanPut.Analysis

open Filter Set
open scoped Topology

/-- The continuation region including the graph of the moving boundary. -/
def closedContinuationRegion (a : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | a q.1 ≤ q.2}

private noncomputable def timeSpaceDifferential (v w : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  v • ContinuousLinearMap.fst ℝ ℝ ℝ + w • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] private theorem timeSpaceDifferential_apply (v w : ℝ) (q : ℝ × ℝ) :
    timeSpaceDifferential v w q = v * q.1 + w * q.2 := by
  simp [timeSpaceDifferential, smul_eq_mul]

private theorem deriv_along_boundary {a : ℝ → ℝ} {p : ℝ × ℝ → ℝ}
    {s a' pₛ pₓ : ℝ} (ha : HasDerivAt a a' s)
    (hp : HasFDerivWithinAt p (timeSpaceDifferential pₛ pₓ)
      (closedContinuationRegion a) (s, a s)) :
    HasDerivAt (fun q ↦ p (q, a q)) (pₛ + pₓ * a') s := by
  have hcurve : HasDerivAt (fun q ↦ (q, a q)) (1, a') s :=
    (hasDerivAt_id s).prodMk ha
  have hmem : ∀ᶠ q in 𝓝 s, (q, a q) ∈ closedContinuationRegion a :=
    Eventually.of_forall fun q ↦ show a q ≤ a q from le_rfl
  have h : HasDerivAt (fun q ↦ p (q, a q)) (timeSpaceDifferential pₛ pₓ (1, a')) s :=
    hp.comp_hasDerivAt s hcurve hmem
  rwa [timeSpaceDifferential_apply, mul_one] at h

/-- Differentiate the value and smooth-fit identities on the graph.
The trace of the continuation equation supplies the second spatial derivative. -/
theorem stefan_boundary_traces {a : ℝ → ℝ} {p px : ℝ × ℝ → ℝ}
    {s a' k v pxx vx : ℝ} (ha : HasDerivAt a a' s)
    (hvalue : (fun q ↦ p (q, a q)) =ᶠ[𝓝 s] fun q ↦ 1 - Real.exp (a q))
    (hfit : (fun q ↦ px (q, a q)) =ᶠ[𝓝 s] fun q ↦ -Real.exp (a q))
    (hp : HasFDerivWithinAt p
      (v • ContinuousLinearMap.fst ℝ ℝ ℝ + (-Real.exp (a s)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (closedContinuationRegion a) (s, a s))
    (hpx : HasFDerivWithinAt px
      (vx • ContinuousLinearMap.fst ℝ ℝ ℝ + pxx • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (closedContinuationRegion a) (s, a s))
    (heq : v = pxx + (k - 1) * (-Real.exp (a s)) - k * (1 - Real.exp (a s))) :
    v = 0 ∧ pxx = k - Real.exp (a s) ∧ vx = -k * a' := by
  have hvalTrace := deriv_along_boundary ha hp
  have hval := ((hasDerivAt_const s (1 : ℝ)).sub ha.exp).congr_of_eventuallyEq hvalue
  have hv : v = 0 := by linarith [hvalTrace.unique hval]
  have hxx : pxx = k - Real.exp (a s) := by
    rw [hv] at heq
    linear_combination -heq
  have hfitTrace := deriv_along_boundary ha hpx
  have hfit' := ha.exp.neg.congr_of_eventuallyEq hfit
  have hdiff := hfitTrace.unique hfit'
  rw [hxx] at hdiff
  refine ⟨hv, hxx, ?_⟩
  linear_combination hdiff

/-- The time derivative after moving the boundary to zero. The coefficient of
the first spatial derivative is expressed using the Stefan boundary trace. -/
theorem hasDerivAt_flattened_stefan_time {a : ℝ → ℝ} {v : ℝ × ℝ → ℝ}
    {s y a' k vₛ vₓ vₓₓ trace : ℝ} (hk : k ≠ 0) (ha : HasDerivAt a a' s)
    (hv : HasFDerivAt v
      (vₛ • ContinuousLinearMap.fst ℝ ℝ ℝ + vₓ • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, a s + y))
    (heq : vₛ = vₓₓ + (k - 1) * vₓ - k * v (s, a s + y))
    (htrace : trace = -k * a') :
    HasDerivAt (fun q ↦ v (q, a q + y))
      (vₓₓ + (k - 1 - trace / k) * vₓ - k * v (s, a s + y)) s := by
  have hcurve : HasDerivAt (fun q ↦ (q, a q + y)) (1, a') s :=
    (hasDerivAt_id s).prodMk (ha.add_const y)
  have h : HasDerivAt (fun q ↦ v (q, a q + y))
      (timeSpaceDifferential vₛ vₓ (1, a')) s :=
    hv.comp_hasDerivAt s hcurve
  convert h using 1
  simp only [timeSpaceDifferential_apply, mul_one, htrace, heq]
  field_simp [hk]
  ring

end AmericanPut.Analysis
