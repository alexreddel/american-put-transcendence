import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Bounded Dirichlet profiles

Odd bounded continuously differentiable functions model Dirichlet
initial data by odd reflection. Their derivative graph is a closed
complex subspace in the product supremum norm.
-/

namespace AmericanPut.Analysis

open Filter Set
open scoped BoundedContinuousFunction Topology

/-- Odd continuously differentiable profiles with bounded value and derivative. -/
def dirichletProfiles : Submodule ℂ ((ℝ →ᵇ ℂ) × (ℝ →ᵇ ℂ)) where
  carrier := {p | (∀ x : ℝ, p.1 (-x) = -p.1 x) ∧ ∀ x : ℝ, HasDerivAt p.1 (p.2 x) x}
  zero_mem' := ⟨by simp, fun x ↦ hasDerivAt_const x (0 : ℂ)⟩
  add_mem' := by
    intro p q hp hq
    refine ⟨fun x ↦ ?_, fun x ↦ (hp.2 x).add (hq.2 x)⟩
    change p.1 (-x) + q.1 (-x) = -(p.1 x + q.1 x)
    rw [hp.1, hq.1, neg_add]
  smul_mem' := by
    intro c p hp
    refine ⟨fun x ↦ ?_, fun x ↦ (hp.2 x).const_smul c⟩
    change c • p.1 (-x) = -(c • p.1 x)
    rw [hp.1, smul_neg]

private noncomputable def scalarDeriv : ℂ →L[ℝ] ℝ →L[ℝ] ℂ :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℂ (1 : ℝ →L[ℝ] ℝ)

private theorem hasFDerivAt_scalarDeriv {f : ℝ → ℂ} {c : ℂ} {x : ℝ}
    (h : HasDerivAt f c x) : HasFDerivAt f (scalarDeriv c) x :=
  h.hasFDerivAt

/-- The derivative graph and the oddness condition are closed under the
uniform convergence of the two spatial components. -/
theorem isClosed_dirichletProfiles :
    IsClosed (dirichletProfiles : Set ((ℝ →ᵇ ℂ) × (ℝ →ᵇ ℂ))) := by
  refine isClosed_iff_clusterPt.mpr fun p hp ↦ ?_
  let l := 𝓝[(dirichletProfiles : Set ((ℝ →ᵇ ℂ) × (ℝ →ᵇ ℂ)))] p
  have : l.NeBot := hp
  have ht : Tendsto id l (𝓝 p) := nhdsWithin_le_nhds
  have h₁ : Tendsto (fun w : (ℝ →ᵇ ℂ) × (ℝ →ᵇ ℂ) ↦ w.1) l (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp ht
  have h₂ : Tendsto (fun w : (ℝ →ᵇ ℂ) × (ℝ →ᵇ ℂ) ↦ w.2) l (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp ht
  have hfun (x : ℝ) : Tendsto (fun w : (ℝ →ᵇ ℂ) × (ℝ →ᵇ ℂ) ↦ w.1 x) l (𝓝 (p.1 x)) :=
    (BoundedContinuousFunction.lipschitz_eval_const x).continuous.continuousAt.tendsto.comp h₁
  have hd := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h₂
  have hd' := scalarDeriv.uniformContinuous.comp_tendstoUniformly hd
  have hs : ∀ᶠ w in l, w ∈ dirichletProfiles := self_mem_nhdsWithin
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (hfun (-x)) (hfun x).neg ?_
    exact hs.mono fun w hw ↦ hw.1 x
  · have hh : HasFDerivAt p.1 (scalarDeriv (p.2 x)) x := by
      apply hasFDerivAt_of_tendstoUniformlyOnFilter
        (f := fun w : (ℝ →ᵇ ℂ) × (ℝ →ᵇ ℂ) ↦ (w.1 : ℝ → ℂ))
        (f' := fun w y ↦ scalarDeriv (w.2 y))
        (g' := fun y ↦ scalarDeriv (p.2 y))
        (hd'.tendstoUniformlyOnFilter.mono_right le_top)
      · filter_upwards [tendsto_fst.eventually hs] with w hw
        exact hasFDerivAt_scalarDeriv (hw.2 w.2)
      · exact Eventually.of_forall hfun
    have hp' := hh.hasDerivAt
    change HasDerivAt p.1 ((1 : ℝ) • p.2 x) x at hp'
    simpa only [one_smul] using hp'

/-- The Banach space of Dirichlet profiles for the fixed half-line. -/
abbrev DirichletProfile := ↥dirichletProfiles

instance : CompleteSpace DirichletProfile := isClosed_dirichletProfiles.completeSpace_coe

@[simp]
theorem DirichletProfile.value_zero (w : DirichletProfile) : w.val.1 0 = 0 := by
  have he := w.property.1 0
  rw [neg_zero] at he
  have htwo : (2 : ℂ) * w.val.1 0 = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp he
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

end AmericanPut.Analysis
