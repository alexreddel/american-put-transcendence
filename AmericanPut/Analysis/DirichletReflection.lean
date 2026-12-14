import AmericanPut.Analysis.ReflectedConvolution
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Reflecting bounded Dirichlet initial data

A bounded differentiable half-line function with zero trace and a bounded
continuous one-sided derivative gives an odd Dirichlet profile.
-/

namespace AmericanPut.Analysis

open Filter Set
open scoped BoundedContinuousFunction Topology

private theorem halfLineExtension_of_nonpos (f : HalfLineForcing) {x : ℝ} (hx : x ≤ 0) :
    halfLineExtension f x = f ⟨0, self_mem_Ici⟩ := by
  simp only [halfLineExtension, max_eq_right hx]

private theorem halfLineExtension_of_nonneg (f : HalfLineForcing) {x : ℝ} (hx : 0 ≤ x) :
    halfLineExtension f x = f ⟨x, hx⟩ := by
  simp only [halfLineExtension, max_eq_left hx]

private noncomputable def oddReflection (f : HalfLineForcing) (x : ℝ) : ℂ :=
  halfLineExtension f x - halfLineExtension f (-x)

private noncomputable def evenReflection (df : HalfLineForcing) (x : ℝ) : ℂ :=
  halfLineExtension df |x|

private theorem oddReflection_of_nonneg (f : HalfLineForcing) (hf : f ⟨0, self_mem_Ici⟩ = 0)
    {x : ℝ} (hx : 0 ≤ x) : oddReflection f x = halfLineExtension f x := by
  rw [oddReflection, halfLineExtension_of_nonpos _ (neg_nonpos.mpr hx), hf, sub_zero]

private theorem oddReflection_of_nonpos (f : HalfLineForcing) (hf : f ⟨0, self_mem_Ici⟩ = 0)
    {x : ℝ} (hx : x ≤ 0) : oddReflection f x = -halfLineExtension f (-x) := by
  rw [oddReflection, halfLineExtension_of_nonpos _ hx, hf, zero_sub]

private theorem norm_oddReflection_le (f : HalfLineForcing) (hf : f ⟨0, self_mem_Ici⟩ = 0) (x : ℝ) :
    ‖oddReflection f x‖ ≤ ‖f‖ := by
  rcases le_total 0 x with hx | hx
  · rw [oddReflection_of_nonneg f hf hx]
    exact norm_halfLineExtension_le _ _
  · rw [oddReflection_of_nonpos f hf hx, norm_neg]
    exact norm_halfLineExtension_le _ _

set_option maxHeartbeats 1000000 in
private theorem hasDerivAt_oddReflection (f df : HalfLineForcing) (hf : f ⟨0, self_mem_Ici⟩ = 0)
    (hderiv : ∀ x : Ici (0 : ℝ), HasDerivWithinAt (halfLineExtension f) (df x) (Ici 0) x)
    (x : ℝ) : HasDerivAt (oddReflection f) (evenReflection df x) x := by
  have hright (y : ℝ) (hy : 0 ≤ y) :
      HasDerivWithinAt (oddReflection f) (evenReflection df y) (Ici 0) y := by
    rw [evenReflection, abs_of_nonneg hy, halfLineExtension_of_nonneg df hy]
    exact (hderiv ⟨y, hy⟩).congr_of_mem (fun z hz ↦ oddReflection_of_nonneg f hf hz) hy
  have hleft (y : ℝ) (hy : y ≤ 0) :
      HasDerivWithinAt (oddReflection f) (evenReflection df y) (Iic 0) y := by
    have hmaps : MapsTo (fun z : ℝ ↦ -z) (Iic 0) (Ici 0) :=
      fun _ hz ↦ mem_Ici.mpr (neg_nonneg.mpr hz)
    have hn : HasDerivWithinAt (fun z : ℝ ↦ -z) (-1) (Iic 0) y := hasDerivWithinAt_neg y (Iic 0)
    have hd : HasDerivWithinAt (halfLineExtension f) (df ⟨-y, neg_nonneg.mpr hy⟩) (Ici 0) (-y) :=
      hderiv ⟨-y, neg_nonneg.mpr hy⟩
    have hc := hd.scomp y hn hmaps
    have hc' : HasDerivWithinAt (fun z ↦ -halfLineExtension f (-z))
        (-((-1 : ℝ) • df ⟨-y, neg_nonneg.mpr hy⟩)) (Iic 0) y := hc.neg
    rw [evenReflection, abs_of_nonpos hy, halfLineExtension_of_nonneg df (neg_nonneg.mpr hy)]
    apply HasDerivWithinAt.congr_of_mem _ (fun z hz ↦ oddReflection_of_nonpos f hf hz) hy
    simpa only [neg_smul, one_smul, neg_neg] using hc'
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (hleft x hx.le).hasDerivAt (Iic_mem_nhds hx)
  · have h := (hright 0 le_rfl).union (hleft 0 le_rfl)
    rw [Ici_union_Iic] at h
    exact h.hasDerivAt univ_mem
  · exact (hright x hx.le).hasDerivAt (Ici_mem_nhds hx)

/-- A half-line function with zero trace and continuous bounded first
derivative extends to an odd, continuously differentiable profile. -/
noncomputable def dirichletProfileOfHalfLine (f df : HalfLineForcing) (hf : f ⟨0, self_mem_Ici⟩ = 0)
    (hderiv : ∀ x : Ici (0 : ℝ), HasDerivWithinAt (halfLineExtension f) (df x) (Ici 0) x) :
    DirichletProfile :=
  ⟨(BoundedContinuousFunction.ofNormedAddCommGroup (oddReflection f)
      ((continuous_halfLineExtension f).sub ((continuous_halfLineExtension f).comp continuous_neg))
      ‖f‖ (norm_oddReflection_le f hf),
    BoundedContinuousFunction.ofNormedAddCommGroup (evenReflection df)
      ((continuous_halfLineExtension df).comp continuous_abs)
      ‖df‖ (fun x ↦ norm_halfLineExtension_le df |x|)),
    by
      refine ⟨fun x ↦ ?_, hasDerivAt_oddReflection f df hf hderiv⟩
      change oddReflection f (-x) = -oddReflection f x
      simp only [oddReflection, neg_neg, neg_sub]⟩

@[simp] theorem dirichletValue_profileOfHalfLine (f df : HalfLineForcing)
    (hf : f ⟨0, self_mem_Ici⟩ = 0)
    (hderiv : ∀ x : Ici (0 : ℝ), HasDerivWithinAt (halfLineExtension f) (df x) (Ici 0) x) :
    dirichletValue (dirichletProfileOfHalfLine f df hf hderiv) = f := by
  ext x
  change oddReflection f x = f x
  rw [oddReflection_of_nonneg f hf x.2, halfLineExtension_of_nonneg f x.2]

@[simp] theorem dirichletDerivative_profileOfHalfLine (f df : HalfLineForcing)
    (hf : f ⟨0, self_mem_Ici⟩ = 0)
    (hderiv : ∀ x : Ici (0 : ℝ), HasDerivWithinAt (halfLineExtension f) (df x) (Ici 0) x) :
    dirichletDerivative (dirichletProfileOfHalfLine f df hf hderiv) = df := by
  ext x
  change evenReflection df x = df x
  rw [evenReflection, abs_of_nonneg x.2, halfLineExtension_of_nonneg df x.2]

theorem norm_dirichletProfileOfHalfLine_le (f df : HalfLineForcing)
    (hf : f ⟨0, self_mem_Ici⟩ = 0)
    (hderiv : ∀ x : Ici (0 : ℝ), HasDerivWithinAt (halfLineExtension f) (df x) (Ici 0) x) :
    ‖dirichletProfileOfHalfLine f df hf hderiv‖ ≤ max ‖f‖ ‖df‖ := by
  change max ‖(dirichletProfileOfHalfLine f df hf hderiv).val.1‖
    ‖(dirichletProfileOfHalfLine f df hf hderiv).val.2‖ ≤ max ‖f‖ ‖df‖
  exact max_le_max
    (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _) (norm_oddReflection_le f hf))
    (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _)
      fun x ↦ norm_halfLineExtension_le df |x|)

/-- Time continuity of both half-line components implies continuity of the
reflected pair in the profile norm, by this difference estimate. -/
theorem norm_sub_dirichletProfileOfHalfLine_le (f df g dg : HalfLineForcing)
    (hf : f ⟨0, self_mem_Ici⟩ = 0) (hg : g ⟨0, self_mem_Ici⟩ = 0)
    (hdf : ∀ x : Ici (0 : ℝ), HasDerivWithinAt (halfLineExtension f) (df x) (Ici 0) x)
    (hdg : ∀ x : Ici (0 : ℝ), HasDerivWithinAt (halfLineExtension g) (dg x) (Ici 0) x) :
    ‖dirichletProfileOfHalfLine f df hf hdf - dirichletProfileOfHalfLine g dg hg hdg‖ ≤
      max ‖f - g‖ ‖df - dg‖ := by
  let p := dirichletProfileOfHalfLine f df hf hdf
  let q := dirichletProfileOfHalfLine g dg hg hdg
  change max ‖p.val.1 - q.val.1‖ ‖p.val.2 - q.val.2‖ ≤ _
  apply max_le_max
  · rw [BoundedContinuousFunction.norm_le (norm_nonneg (f - g))]
    intro x
    have hfg : (f - g) ⟨0, self_mem_Ici⟩ = 0 := by
      change f ⟨0, self_mem_Ici⟩ - g ⟨0, self_mem_Ici⟩ = 0
      rw [hf, hg, sub_zero]
    have he : oddReflection f x - oddReflection g x = oddReflection (f - g) x := by
      unfold oddReflection halfLineExtension
      simp only [sub_apply]
      abel
    change ‖oddReflection f x - oddReflection g x‖ ≤ _
    rw [he]
    exact norm_oddReflection_le (f - g) hfg x
  · rw [BoundedContinuousFunction.norm_le (norm_nonneg (df - dg))]
    intro x
    exact norm_halfLineExtension_le (df - dg) |x|

end AmericanPut.Analysis
