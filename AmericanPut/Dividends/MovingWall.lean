import AmericanPut.Analysis.DirichletHeatRegularity
import AmericanPut.Dividends.BoundaryCoordinates
import AmericanPut.Dividends.ExerciseCarry
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Holomorphic extensions for the dividend moving-wall equation -/

namespace AmericanPut.Dividends

open Analysis Complex Filter MeasureTheory Metric Set
open scoped Topology

private theorem uniform_extensions_of_mild_flow
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (S : ℂ → F →L[ℂ] E) (initial : E →L[ℂ] F) (N : E → F)
    (projection : E →L[ℂ] ℂ) (u : ℝ → ℝ) (w : ℝ → E)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hS : AnalyticOnNhd ℂ S (timeSector 1))
    (hK : ∀ z ∈ timeSector 1, ‖S z‖ * Real.sqrt ‖z‖ ≤ C)
    (hFree : ∀ z ∈ timeSector 1, ∀ x : E, ‖S z (initial x)‖ ≤ D * ‖x‖)
    (hN : AnalyticOnNhd ℂ N univ)
    (hNbound : ∀ R ≥ 0, ∃ M ≥ 0, ∃ L ≥ 0,
      (∀ x, ‖x‖ ≤ R → ‖N x‖ ≤ M) ∧
      (∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖N x - N y‖ ≤ L * ‖x - y‖))
    (hw : ContinuousOn w (Ioi 0))
    (hb : ∀ ε > 0, ∃ B ≥ 0, ∀ t ≥ ε, ‖w t‖ ≤ B)
    (hEq : ∀ s > 0, ∀ t > 0, w (s + t) = S (t : ℂ) (initial (w s)) +
      sectorDuhamel S N (fun z ↦ w (s + z.re)) (t : ℂ))
    (hproj : ∀ t > 0, projection (w t) = (u t : ℂ)) :
    HasUniformGapExtensions u := by
  intro ε hε
  obtain ⟨B, hB, hbound⟩ := hb (ε / 2) (half_pos hε)
  let R := (D + 1) * B + 1
  have hBR : B ≤ R := by
    dsimp only [R]
    nlinarith [mul_nonneg hD hB]
  have hR : 0 ≤ R := hB.trans hBR
  have hDR : D * B < R := by dsimp only [R]; nlinarith
  obtain ⟨M, _, L, hL, hM, hLip⟩ := hNbound R hR
  obtain ⟨δ, hδ, hball, hsmall⟩ := exists_short_sector (C := C) (M := M) (L := L) hε hDR
  let r := δ / 16
  have hr : 0 < r := by dsimp only [r]; positivity [hδ.1]
  have hδ₁ : δ ≤ 1 := hδ.2.trans (min_le_right _ _)
  have hsector : timeSector δ ⊆ timeSector 1 :=
    fun _ hz ↦ ⟨hz.1, hz.2.trans_le hδ₁⟩
  refine ⟨r, hr, ‖projection‖ * R, by positivity, fun t ht ↦ ?_⟩
  let s := t - δ / 2
  have hs : ε / 2 ≤ s := by dsimp only [s]; linarith [hδ.2.trans (min_le_left ε 1)]
  have hs₀ : 0 < s := (half_pos hε).trans_le hs
  let free : ℂ → E := fun z ↦ S z (initial (w s))
  have hSa := hS.mono hsector
  have hfa : AnalyticOnNhd ℂ free (timeSector δ) := by
    intro z hz
    exact ((ContinuousLinearMap.apply ℂ E (initial (w s))).analyticAt (S z)).comp (hSa z hz)
  have hK' z (hz : z ∈ timeSector δ) := hK z (hsector hz)
  have hA z (hz : z ∈ timeSector δ) : ‖free z‖ ≤ D * B :=
    (hFree z (hsector hz) (w s)).trans (mul_le_mul_of_nonneg_left (hbound _ hs) hD)
  obtain ⟨W, hW, hWR, hWEq⟩ :=
    exists_analytic_sectorDuhamel_solution hSa hN hfa hC hL hR hK' hA hM hLip hball hsmall
  let wreal : ℝ → E := fun v ↦ w (s + v)
  let Wreal : ℝ → E := fun v ↦ W (v : ℂ)
  have hshift : MapsTo (fun v : ℝ ↦ s + v) (Ioo 0 δ) (Ioi 0) :=
    fun v hv ↦ add_pos hs₀ hv.1
  have hrealSector : MapsTo (ofReal : ℝ → ℂ) (Ioo 0 δ) (timeSector δ) := by
    intro x hx
    exact ⟨by simpa using hx.1, by simpa [Real.norm_eq_abs, abs_of_pos hx.1] using hx.2⟩
  have hv : ContinuousOn Wreal (Ioo 0 δ) := hW.continuousOn.comp continuous_ofReal.continuousOn hrealSector
  have hw' : ContinuousOn wreal (Ioo 0 δ) :=
    hw.comp (continuous_const.add continuous_id).continuousOn hshift
  have hwR v (hv : v ∈ Ioo 0 δ) : ‖wreal v‖ ≤ R :=
    (hbound (s + v) (by linarith [hv.1])).trans hBR
  have hEqW v (hv : v ∈ Ioo 0 δ) :
      Wreal v = free v + sectorDuhamel S N (Wreal ∘ re) (v : ℂ) := by
    rw [show sectorDuhamel S N (Wreal ∘ re) (v : ℂ) = sectorDuhamel S N W (v : ℂ) from
      sectorDuhamel_ofReal_restrict W v]
    exact hWEq (hrealSector hv)
  have hmatch := eqOn_sectorDuhamel_real_of_contraction hδ.1 hSa.continuousOn
    (continuousOn_univ.mp hN.continuousOn) hC hL hK' hM hLip hsmall hv hw'
    (fun v hv ↦ hWR _ (hrealSector hv)) hwR hEqW (fun v hv ↦ hEq s hs₀ v hv.1)
  let f : ℂ → ℂ := fun z ↦ projection (W (z - (s : ℂ)))
  have hmaps : MapsTo (fun z : ℂ ↦ z - (s : ℂ)) (ball (t : ℂ) (2 * r)) (timeSector δ) := by
    intro z hz
    apply disk_midpoint_subset_sector hδ.1
    rw [mem_ball_iff_norm, sub_sub, ← ofReal_add, show s + δ / 2 = t by dsimp [s]; ring]
    exact (mem_ball_iff_norm.mp hz).trans_le (by dsimp [r]; linarith)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro z hz
    have hsub : AnalyticAt ℂ (fun y : ℂ ↦ y - (s : ℂ)) z := analyticAt_id.sub analyticAt_const
    have hcomp : AnalyticAt ℂ (fun y : ℂ ↦ W (y - (s : ℂ))) z :=
      AnalyticAt.comp (f := fun y : ℂ ↦ y - (s : ℂ)) (x := z) (hW _ (hmaps hz)) hsub
    exact (projection.analyticAt _).comp hcomp
  · intro z hz
    exact (projection.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
      (hWR _ (hmaps (sphere_subset_ball (by linarith) hz))) (norm_nonneg _)
  · intro x hx
    have hx₁ : t - δ / 16 < x := hx.1
    have hx₂ : x < t + δ / 16 := hx.2
    have hreal : x - s ∈ Ioo 0 δ := ⟨by dsimp [s]; linarith [hδ.1], by dsimp [s]; linarith [hδ.1]⟩
    have hxpos : 0 < x := by linarith [hreal.1]
    change (u x : ℂ) = projection (W ((x : ℂ) - (s : ℂ)))
    rw [← ofReal_sub, show W ((x - s : ℝ) : ℂ) = w (s + (x - s)) from hmatch hreal,
      show s + (x - s) = x by ring, hproj x hxpos]

private def BoundedOnBalls {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (f : E → F) : Prop :=
  ∀ R ≥ 0, ∃ B ≥ 0, ∃ L ≥ 0, (∀ x, ‖x‖ ≤ R → ‖f x‖ ≤ B) ∧
    (∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f x - f y‖ ≤ L * ‖x - y‖)

namespace BoundedOnBalls

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]

private theorem const (c : F) : BoundedOnBalls (fun _ : E ↦ c) := by
  intro R hR
  refine ⟨‖c‖, norm_nonneg c, 0, le_rfl, fun _ _ ↦ le_rfl, fun _ _ _ _ ↦ ?_⟩
  simp

private theorem clm (f : E →L[ℂ] F) : BoundedOnBalls f := by
  intro R hR
  refine ⟨‖f‖ * R, mul_nonneg (norm_nonneg _) hR, ‖f‖, norm_nonneg _, ?_, ?_⟩
  · intro x hx
    exact (f.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  · intro x y _ _
    rw [← map_sub]
    exact f.le_opNorm _

private theorem add {f g : E → F} (hf : BoundedOnBalls f) (hg : BoundedOnBalls g) :
    BoundedOnBalls (fun x ↦ f x + g x) := by
  intro R hR
  obtain ⟨B, hB, L, hL, hb, hl⟩ := hf R hR
  obtain ⟨D, hD, K, hK, hd, hk⟩ := hg R hR
  refine ⟨B + D, add_nonneg hB hD, L + K, add_nonneg hL hK, ?_, ?_⟩
  · exact fun x hx ↦ (norm_add_le _ _).trans (add_le_add (hb x hx) (hd x hx))
  · intro x y hx hy
    rw [show f x + g x - (f y + g y) = (f x - f y) + (g x - g y) by abel, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hl x y hx hy) (hk x y hx hy))

private theorem neg {f : E → F} (hf : BoundedOnBalls f) :
    BoundedOnBalls (fun x ↦ -f x) := by
  intro R hR
  obtain ⟨B, hB, L, hL, hb, hl⟩ := hf R hR
  exact ⟨B, hB, L, hL, fun x hx ↦ by simpa only [norm_neg] using hb x hx,
    fun x y hx hy ↦ by simpa only [neg_sub_neg, norm_sub_rev] using hl x y hx hy⟩

private theorem smul {f : E → ℂ} {g : E → F} (hf : BoundedOnBalls f) (hg : BoundedOnBalls g) :
    BoundedOnBalls (fun x ↦ f x • g x) := by
  intro R hR
  obtain ⟨B, hB, L, hL, hb, hl⟩ := hf R hR
  obtain ⟨D, hD, K, hK, hd, hk⟩ := hg R hR
  refine ⟨B * D, mul_nonneg hB hD, B * K + L * D, by positivity, ?_, ?_⟩
  · intro x hx
    rw [norm_smul]
    exact mul_le_mul (hb x hx) (hd x hx) (norm_nonneg _) hB
  · intro x y hx hy
    rw [show f x • g x - f y • g y = f x • (g x - g y) + (f x - f y) • g y by
      rw [smul_sub, sub_smul]; abel]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, add_mul, mul_assoc, mul_right_comm L]
    exact add_le_add
      (mul_le_mul (hb x hx) (hk x y hx hy) (norm_nonneg _) hB)
      (mul_le_mul (hl x y hx hy) (hd y hy) (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)))

private theorem prod {f : E → F} {g : E → G} (hf : BoundedOnBalls f) (hg : BoundedOnBalls g) :
    BoundedOnBalls (fun x ↦ (f x, g x)) := by
  intro R hR
  obtain ⟨B, hB, L, hL, hb, hl⟩ := hf R hR
  obtain ⟨D, hD, K, hK, hd, hk⟩ := hg R hR
  refine ⟨max B D, hB.trans (le_max_left _ _), max L K, hL.trans (le_max_left _ _), ?_, ?_⟩
  · exact fun x hx ↦ max_le_max (hb x hx) (hd x hx)
  · intro x y hx hy
    change max ‖f x - f y‖ ‖g x - g y‖ ≤ max L K * ‖x - y‖
    rw [max_mul_of_nonneg _ _ (norm_nonneg _)]
    exact max_le_max (hl x y hx hy) (hk x y hx hy)

end BoundedOnBalls

open ContinuousLinearMap

/-- The wall, its discounted reciprocal source, and the ratio of the stock
contribution to the total source. These scalars make the moving-wall system
polynomial without extending the reciprocal across complex zeros. -/
abbrev WallScalars := ℂ × ℂ × ℂ

abbrev WallState := DirichletProfile × WallScalars

noncomputable def wallInitial : WallState →L[ℂ] (HalfLineForcing × WallScalars) :=
  dirichletValue.prodMap (ContinuousLinearMap.id ℂ WallScalars)

noncomputable def wallHeat (z : ℂ) : (HalfLineForcing × WallScalars) →L[ℂ] WallState :=
  (dirichletHeat z).prodMap (ContinuousLinearMap.id ℂ WallScalars)

private noncomputable def wallPosition : WallState →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ DirichletProfile WallScalars)

private noncomputable def wallReciprocal : WallState →L[ℂ] ℂ :=
  ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).comp
    (ContinuousLinearMap.snd ℂ DirichletProfile WallScalars)

private noncomputable def wallRatio : WallState →L[ℂ] ℂ :=
  ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).comp
    (ContinuousLinearMap.snd ℂ DirichletProfile WallScalars)

private noncomputable def wallTrace : WallState →L[ℂ] ℂ :=
  dirichletBoundaryDerivative.comp (ContinuousLinearMap.fst ℂ DirichletProfile WallScalars)

private noncomputable def wallProfileValue : WallState →L[ℂ] HalfLineForcing :=
  dirichletValue.comp (ContinuousLinearMap.fst ℂ DirichletProfile WallScalars)

private noncomputable def wallSpatialDerivative : WallState →L[ℂ] HalfLineForcing :=
  dirichletDerivative.comp (ContinuousLinearMap.fst ℂ DirichletProfile WallScalars)

/-- Velocity determined by the reciprocal source weight and the profile's
inward spatial derivative at the exercise boundary. -/
noncomputable def wallVelocity (x : WallState) : ℂ :=
  -wallReciprocal x * wallTrace x

/-- The forcing in the flattened Dirichlet equation and its three scalar equations. -/
noncomputable def wallForcing (p : Parameters) (κ : ℝ) (x : WallState) : HalfLineForcing × WallScalars :=
  (wallVelocity x • wallSpatialDerivative x + ((κ : ℂ) - 1) • wallProfileValue x,
    (wallVelocity x,
      -(κ : ℂ) * wallReciprocal x + wallReciprocal x *
        ((heatDrift p : ℂ) + (heatLengthScale p : ℂ) * wallRatio x) * wallVelocity x,
      (heatLengthScale p : ℂ) * wallRatio x * (1 + wallRatio x) * wallVelocity x))

private theorem analyticOnNhd_wallForcing (p : Parameters) (κ : ℝ) : AnalyticOnNhd ℂ (wallForcing p κ) univ := by
  intro x _
  have hV : AnalyticAt ℂ wallVelocity x :=
    (wallReciprocal.analyticAt x).neg.mul (wallTrace.analyticAt x)
  have hD := wallSpatialDerivative.analyticAt x
  have hR := wallReciprocal.analyticAt x
  have hB := wallRatio.analyticAt x
  have hρ : AnalyticAt ℂ (fun _ : WallState ↦ (heatDrift p : ℂ)) x := analyticAt_const
  have hℓ : AnalyticAt ℂ (fun _ : WallState ↦ (heatLengthScale p : ℂ)) x := analyticAt_const
  have hOne : AnalyticAt ℂ (fun _ : WallState ↦ (1 : ℂ)) x := analyticAt_const
  have hQ : AnalyticAt ℂ (fun _ : WallState ↦ (κ : ℂ) - 1) x := analyticAt_const
  have hκ : AnalyticAt ℂ (fun _ : WallState ↦ -(κ : ℂ)) x := analyticAt_const
  exact ((hV.smul hD).add (hQ.smul (wallProfileValue.analyticAt x))).prod (hV.prod
    (((hκ.mul hR).add ((hR.mul (hρ.add (hℓ.mul hB))).mul hV)).prod
      (((hℓ.mul hB).mul (hOne.add hB)).mul hV)))

private theorem boundedOnBalls_wallForcing (p : Parameters) (κ : ℝ) : BoundedOnBalls (wallForcing p κ) := by
  have hV : BoundedOnBalls wallVelocity :=
    (BoundedOnBalls.clm wallReciprocal).neg.smul (BoundedOnBalls.clm wallTrace)
  have hR := BoundedOnBalls.clm wallReciprocal
  have hB := BoundedOnBalls.clm wallRatio
  have hρ : BoundedOnBalls (fun _ : WallState ↦ (heatDrift p : ℂ)) := BoundedOnBalls.const _
  have hℓ : BoundedOnBalls (fun _ : WallState ↦ (heatLengthScale p : ℂ)) := BoundedOnBalls.const _
  have hOne : BoundedOnBalls (fun _ : WallState ↦ (1 : ℂ)) := BoundedOnBalls.const _
  have hProfile := (hV.smul (BoundedOnBalls.clm wallSpatialDerivative)).add
    ((BoundedOnBalls.const ((κ : ℂ) - 1)).smul (BoundedOnBalls.clm wallProfileValue))
  exact hProfile.prod (hV.prod
    ((((BoundedOnBalls.const (-(κ : ℂ))).smul hR).add
      ((hR.smul (hρ.add (hℓ.smul hB))).smul hV)).prod
      (((hℓ.smul hB).smul (hOne.add hB)).smul hV)))

private noncomputable def embedWallHeat :
    (HalfLineForcing →L[ℂ] DirichletProfile) →L[ℂ] ((HalfLineForcing × WallScalars) →L[ℂ] WallState) :=
  (prodMapL ℂ HalfLineForcing DirichletProfile WallScalars WallScalars).comp
    (inl ℂ (HalfLineForcing →L[ℂ] DirichletProfile) (WallScalars →L[ℂ] WallScalars))

private noncomputable def wallScalarHeat : (HalfLineForcing × WallScalars) →L[ℂ] WallState :=
  (inr ℂ DirichletProfile WallScalars).comp (snd ℂ HalfLineForcing WallScalars)

private theorem embedWallHeat_add (z : ℂ) :
    embedWallHeat (dirichletHeat z) + wallScalarHeat = wallHeat z := by
  apply ContinuousLinearMap.ext
  intro x
  change (dirichletHeat z x.1, (0 : WallScalars)) + (0, x.2) = (dirichletHeat z x.1, x.2)
  simp

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem analyticOnNhd_wallHeat (δ : ℝ) : AnalyticOnNhd ℂ wallHeat (timeSector δ) := by
  intro z hz
  have hDir := analyticOnNhd_dirichletHeat δ z hz
  have hembed : AnalyticAt ℂ (fun f : HalfLineForcing →L[ℂ] DirichletProfile ↦ embedWallHeat f)
      (dirichletHeat z) := ContinuousLinearMap.analyticAt (𝕜 := ℂ)
        (E := HalfLineForcing →L[ℂ] DirichletProfile)
        (F := (HalfLineForcing × WallScalars) →L[ℂ] WallState) embedWallHeat (dirichletHeat z)
  have hcomp : AnalyticAt ℂ (fun w ↦ embedWallHeat (dirichletHeat w)) z :=
    AnalyticAt.comp (f := dirichletHeat) (x := z) hembed hDir
  have h : AnalyticAt ℂ (fun w ↦ embedWallHeat (dirichletHeat w) + wallScalarHeat) z :=
    hcomp.add analyticAt_const
  exact h.congr (Filter.Eventually.of_forall embedWallHeat_add)

private theorem norm_wallHeat_le (z : ℂ) : ‖wallHeat z‖ ≤ max ‖dirichletHeat z‖ 1 := by
  have hn : 0 ≤ max ‖dirichletHeat z‖ 1 := zero_le_one.trans (le_max_right _ _)
  apply opNorm_le_bound _ hn
  intro x
  change max ‖dirichletHeat z x.1‖ ‖x.2‖ ≤ max ‖dirichletHeat z‖ 1 * ‖x‖
  refine max_le ?_ ?_
  · exact ((dirichletHeat z).le_opNorm x.1).trans
      (mul_le_mul (le_max_left _ _) (norm_fst_le _) (norm_nonneg _) hn)
  · exact (norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))

/-- A bounded moving-wall mild flow has uniform holomorphic extensions on positive time tails. -/
theorem uniform_extensions_of_wall_mild (p : Parameters) (κ : ℝ) (u : ℝ → ℝ) (w : ℝ → WallState)
    (hw : ContinuousOn w (Ioi 0))
    (hbound : ∀ ε > 0, ∃ B ≥ 0, ∀ t ≥ ε, ‖w t‖ ≤ B)
    (hEq : ∀ s > 0, ∀ t > 0, w (s + t) = wallHeat (t : ℂ) (wallInitial (w s)) +
      sectorDuhamel wallHeat (wallForcing p κ) (fun z ↦ w (s + z.re)) (t : ℂ))
    (hproj : ∀ t > 0, (w t).2.1 = (u t : ℂ)) :
    HasUniformGapExtensions u := by
  let D := (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt (8 * Real.pi)
  let C := max (max (2 * D) (8 * (Real.sqrt (4 * Real.pi))⁻¹)) 1
  have hD : 0 ≤ D := by unfold D; positivity
  refine uniform_extensions_of_mild_flow wallHeat wallInitial (wallForcing p κ) wallPosition u w
    (C := C) (D := max D 1) (zero_le_one.trans (le_max_right _ _))
    (hD.trans (le_max_left _ _)) (analyticOnNhd_wallHeat 1) ?_ ?_
    (analyticOnNhd_wallForcing p κ) (boundedOnBalls_wallForcing p κ) hw hbound hEq hproj
  · intro z hz
    refine (mul_le_mul_of_nonneg_right (norm_wallHeat_le z) (Real.sqrt_nonneg _)).trans ?_
    rw [max_mul_of_nonneg _ _ (Real.sqrt_nonneg _), one_mul]
    apply max_le
    · refine (norm_dirichletHeat_mul_sqrt_le hz).trans ?_
      rw [Real.sqrt_one, mul_one, mul_assoc]
      exact le_max_left _ _
    · exact (by simpa using Real.sqrt_le_sqrt hz.2.le : Real.sqrt ‖z‖ ≤ 1).trans (le_max_right _ _)
  · intro z hz x
    change max ‖dirichletHeat z (dirichletValue x.1)‖ ‖x.2‖ ≤ max D 1 * ‖x‖
    refine max_le ?_ ?_
    · exact (norm_dirichletHeat_initial_le hz x.1).trans
        (mul_le_mul (le_max_left _ _) (norm_fst_le _) (norm_nonneg _) (zero_le_one.trans (le_max_right _ _)))
    · exact (norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))

private noncomputable def cashWeightComplex (p : Parameters) (y : ℂ) : ℂ :=
  cashSourceAmplitude p * Complex.exp (-(heatDrift p : ℂ) * y)

private noncomputable def stockWeightComplex (p : Parameters) (y : ℂ) : ℂ :=
  stockSourceAmplitude p * Complex.exp (-((heatDrift p : ℂ) - heatLengthScale p) * y)

private noncomputable def sourceWeightComplex (p : Parameters) (y : ℂ) : ℂ :=
  cashWeightComplex p y - stockWeightComplex p y

private theorem sourceWeightComplex_ofReal (p : Parameters) (y : ℝ) :
    sourceWeightComplex p (y : ℂ) = (heatSourceWeight p y : ℂ) := by
  rw [heatSourceWeight_eq_exponentials]
  push_cast [sourceWeightComplex, cashWeightComplex, stockWeightComplex]
  rfl

/-- The scalar coordinates of the wall system along a real free boundary. -/
noncomputable def wallScalars (p : Parameters) (κ : ℝ) (u : ℝ → ℝ) (t : ℝ) : WallScalars :=
  ((u t : ℂ),
    Complex.exp (-(κ : ℂ) * (t : ℂ)) / sourceWeightComplex p (u t),
    stockWeightComplex p (u t) / sourceWeightComplex p (u t))

/-- Differentiating the reciprocal-weight and stock-ratio coordinates removes
division from the moving-wall system. -/
theorem hasDerivAt_wallScalars (p : Parameters) (κ : ℝ) {u : ℝ → ℝ} {t : ℝ} {v : ℂ}
    (hu : HasDerivAt (fun s ↦ (u s : ℂ)) v t) (hω : heatSourceWeight p (u t) ≠ 0) :
    HasDerivAt (wallScalars p κ u)
      (v,
       -(κ : ℂ) * (wallScalars p κ u t).2.1 + (wallScalars p κ u t).2.1 *
         ((heatDrift p : ℂ) + (heatLengthScale p : ℂ) * (wallScalars p κ u t).2.2) * v,
       (heatLengthScale p : ℂ) * (wallScalars p κ u t).2.2 *
         (1 + (wallScalars p κ u t).2.2) * v) t := by
  let A (s : ℝ) := cashWeightComplex p (u s)
  let D (s : ℝ) := stockWeightComplex p (u s)
  let W (s : ℝ) := sourceWeightComplex p (u s)
  let E (s : ℝ) := Complex.exp (-(κ : ℂ) * (s : ℂ))
  let ρ : ℂ := heatDrift p
  let ℓ : ℂ := heatLengthScale p
  have hA : HasDerivAt A (-ρ * A t * v) t := by
    unfold A cashWeightComplex
    convert ((hu.const_mul (-ρ)).cexp.const_mul (cashSourceAmplitude p : ℂ)) using 1
    ring
  have hD : HasDerivAt D (-(ρ - ℓ) * D t * v) t := by
    unfold D stockWeightComplex
    convert ((hu.const_mul (-(ρ - ℓ))).cexp.const_mul (stockSourceAmplitude p : ℂ)) using 1
    ring
  have hW : HasDerivAt W (-(ρ * W t + ℓ * D t) * v) t := by
    convert hA.sub hD using 1
    · rfl
    · change -(ρ * (A t - D t) + ℓ * D t) * v = _
      ring
  have hW₀ : W t ≠ 0 := by
    simpa only [W, sourceWeightComplex_ofReal, ofReal_ne_zero] using hω
  have hE : HasDerivAt E (-(κ : ℂ) * E t) t := by
    have hc : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
      simpa only [id_eq, ofReal_one] using (hasDerivAt_id t).ofReal_comp
    simpa only [E, mul_one, mul_comm (Complex.exp _) (-(κ : ℂ))] using
      (hc.const_mul (-(κ : ℂ))).cexp
  have hR : HasDerivAt (fun s ↦ E s / W s)
      (-(κ : ℂ) * (E t / W t) + (E t / W t) * (ρ + ℓ * (D t / W t)) * v) t := by
    convert hE.div hW hW₀ using 1
    field_simp [hW₀]
    ring
  have hB : HasDerivAt (fun s ↦ D s / W s)
      (ℓ * (D t / W t) * (1 + D t / W t) * v) t := by
    convert hD.div hW hW₀ using 1
    field_simp [hW₀]
    ring
  exact hu.prodMk (hR.prodMk hB)

/-- The state associated with a real boundary trajectory and its Dirichlet profile. -/
noncomputable def wallTrajectory (p : Parameters) (κ : ℝ) (u : ℝ → ℝ) (w : ℝ → DirichletProfile)
    (t : ℝ) : WallState :=
  (w t, wallScalars p κ u t)

/-- Strict exercise carry at the left endpoint of a positive time tail gives
a uniform lower bound for the normalized source at the moving boundary. -/
theorem heatSourceWeight_lower_on_tail (p : Parameters) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {ε : ℝ} (hε : 0 < ε)
    (hcarry : 0 < p.rate * p.strike - p.dividend * b ((heatTimeScale p)⁻¹ * ε)) :
    ∃ m > (0 : ℝ), ∀ t ≥ ε, m ≤ heatSourceWeight p (normalizedBoundaryGap p b t) := by
  let u := normalizedBoundaryGap p b
  let a := (heatTimeScale p)⁻¹
  let e := min 0 (-heatDrift p * u 0)
  let c := p.rate * p.strike - p.dividend * b (a * ε)
  have ha := inv_pos.mpr (heatTimeScale_pos p)
  refine ⟨Real.exp e * c / (p.rate * p.strike - p.dividend * perpetualBoundary p),
    div_pos (mul_pos (Real.exp_pos _) hcarry) (perpetualExerciseSource_pos p), ?_⟩
  intro t ht
  have ht₀ := hε.trans_le ht
  have hstock : perpetualBoundary p * Real.exp (heatLengthScale p * u t) = b (a * t) := by
    change perpetualBoundary p * Real.exp (heatLengthScale p * normalizedBoundaryGap p b t) = _
    rw [normalizedBoundaryGap, ite_eq_left ht₀, heatSpot,
      show heatLengthScale p * (Real.log (b (a * t) / perpetualBoundary p) / heatLengthScale p) =
        Real.log (b (a * t) / perpetualBoundary p) by field_simp [(heatLengthScale_pos p).ne'],
      Real.exp_log (div_pos (hb.interior _ (mul_pos ha ht₀)).1 (perpetualBoundary_pos p))]
    field_simp [(perpetualBoundary_pos p).ne']
    simp [a, div_eq_mul_inv]
  have he : e ≤ -heatDrift p * u t := by
    by_cases hρ : 0 ≤ -heatDrift p
    · exact (min_le_left _ _).trans (mul_nonneg hρ (normalizedBoundaryGap_nonneg p hb t))
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left
        (normalizedBoundaryGap_antitone p hb ht₀.le) (le_of_not_ge hρ))
  have hc : c ≤ p.rate * p.strike - p.dividend * b (a * t) :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left
      (hb.antitone (mul_pos ha hε).le (mul_pos ha ht₀).le (mul_le_mul_of_nonneg_left ht ha.le))
      p.dividend_nonneg) _
  change _ ≤ heatSourceWeight p (u t)
  rw [heatSourceWeight, hstock]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (Real.exp_le_exp.mpr he) hc hcarry.le (Real.exp_nonneg _))
    (perpetualExerciseSource_pos p).le

/-- A profile bound and a positive lower bound on the source at the boundary
control the full state on a positive time tail. -/
theorem wallTrajectory_bound_of_profile (p : Parameters) {κ : ℝ} (hκ : 0 ≤ κ) {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (w : ℝ → DirichletProfile)
    {ε B m : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) (hm : 0 < m)
    (hw : ∀ t ≥ ε, ‖w t‖ ≤ B)
    (hcarry : ∀ t ≥ ε, m ≤ heatSourceWeight p (normalizedBoundaryGap p b t)) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ ε, ‖wallTrajectory p κ (normalizedBoundaryGap p b) w t‖ ≤ C := by
  let u := normalizedBoundaryGap p b
  have hpos := normalizedBoundaryGap_nonneg p hb
  have hmono := normalizedBoundaryGap_antitone p hb
  have hweight : Continuous (fun y : ℝ ↦ stockWeightComplex p (y : ℂ)) := by
    unfold stockWeightComplex
    fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := u 0)).exists_bound_of_continuousOn
    hweight.continuousOn
  refine ⟨max B (max (u 0) (max (1 / m) (M / m))),
    hB.trans (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht₀ := hε.le.trans ht
  have hω : m ≤ ‖sourceWeightComplex p (u t)‖ := by
    rw [sourceWeightComplex_ofReal, norm_real, Real.norm_eq_abs, abs_of_pos (hm.trans_le (hcarry t ht))]
    exact hcarry t ht
  have htime : ‖Complex.exp (-(κ : ℂ) * (t : ℂ))‖ ≤ 1 := by
    simp only [Complex.norm_exp, mul_re, neg_re, neg_im, ofReal_re, ofReal_im,
      neg_zero, zero_mul, sub_zero, neg_mul]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hκ ht₀))
  change max ‖w t‖ (max ‖(u t : ℂ)‖
    (max ‖Complex.exp (-(κ : ℂ) * (t : ℂ)) / sourceWeightComplex p (u t)‖
      ‖stockWeightComplex p (u t) / sourceWeightComplex p (u t)‖)) ≤ _
  refine max_le_max (hw t ht) (max_le_max ?_ (max_le_max ?_ ?_))
  · rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos t)]
    exact hmono ht₀
  · rw [norm_div]
    exact div_le_div₀ zero_le_one htime hm hω
  · rw [norm_div]
    have hMu := hM (u t) ⟨hpos t, hmono ht₀⟩
    exact div_le_div₀ ((norm_nonneg _).trans hMu) hMu hm hω

private theorem wallHeat_sqrt_bound {δ : ℝ} :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ timeSector δ, ‖wallHeat z‖ * Real.sqrt ‖z‖ ≤ C := by
  let C₁ := max (2 * (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt (8 * Real.pi) * Real.sqrt δ)
    (8 * (Real.sqrt (4 * Real.pi))⁻¹)
  refine ⟨max C₁ (Real.sqrt δ), (Real.sqrt_nonneg _).trans (le_max_right _ _), fun z hz ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_right (norm_wallHeat_le z) (Real.sqrt_nonneg _)).trans ?_
  rw [max_mul_of_nonneg _ _ (Real.sqrt_nonneg _), one_mul]
  exact max_le_max (norm_dirichletHeat_mul_sqrt_le hz) (Real.sqrt_le_sqrt hz.2.le)

set_option maxHeartbeats 800000 in
/-- The scalar velocity equations and the real Dirichlet mild equation imply
uniform holomorphic extensions of the moving boundary. -/
theorem uniform_extensions_of_flattened_wall
    (p : Parameters) (κ : ℝ) (u : ℝ → ℝ) (w : ℝ → DirichletProfile)
    (hw : ContinuousOn w (Ioi 0))
    (hbound : ∀ ε > 0, ∃ B ≥ 0, ∀ t ≥ ε, ‖wallTrajectory p κ u w t‖ ≤ B)
    (hω : ∀ t > 0, heatSourceWeight p (u t) ≠ 0)
    (hvel : ∀ t > 0, HasDerivAt (fun s ↦ (u s : ℂ)) (wallVelocity (wallTrajectory p κ u w t)) t)
    (hprofile : ∀ s > 0, ∀ t > 0, w (s + t) = dirichletHeat (t : ℂ) (dirichletValue (w s)) +
      ∫ q in Ioo (0 : ℝ) 1,
        (t : ℂ) • dirichletHeat ((1 - (q : ℂ)) * t)
          (let r := s + ((q : ℂ) * (t : ℂ)).re
           wallVelocity (wallTrajectory p κ u w r) • dirichletDerivative (w r) +
             ((κ : ℂ) - 1) • dirichletValue (w r))) :
    HasUniformGapExtensions u := by
  let W := wallTrajectory p κ u w
  have hsc (t : ℝ) (ht : 0 < t) :
      HasDerivAt (wallScalars p κ u) (wallForcing p κ (W t)).2 t :=
    hasDerivAt_wallScalars p κ (hvel t ht) (hω t ht)
  have hscalar : ContinuousOn (wallScalars p κ u) (Ioi 0) :=
    fun t ht ↦ (hsc t ht).continuousAt.continuousWithinAt
  have hW : ContinuousOn W (Ioi 0) := hw.prodMk hscalar
  refine uniform_extensions_of_wall_mild p κ u W hW hbound ?_ (fun _ _ ↦ rfl)
  intro s hs t ht
  let δ := t + 1
  have hz : (t : ℂ) ∈ timeSector δ := by
    exact ⟨by simpa, by simpa [δ, Real.norm_eq_abs, abs_of_pos ht]⟩
  obtain ⟨C, hC, hK⟩ := wallHeat_sqrt_bound (δ := δ)
  have hN := continuousOn_univ.mp (analyticOnNhd_wallForcing p κ).continuousOn
  have htime : MapsTo (fun z : ℂ ↦ s + z.re) (timeSector δ) (Icc s (s + δ)) := by
    intro z hz'
    change s ≤ s + z.re ∧ s + z.re ≤ s + δ
    exact ⟨le_add_of_nonneg_right (abs_nonneg _ |>.trans_lt hz'.1).le,
      add_le_add (le_refl s) ((Complex.re_le_norm _).trans hz'.2.le)⟩
  have hshift : MapsTo (fun z : ℂ ↦ s + z.re) (timeSector δ) (Ioi 0) :=
    fun z hz' ↦ hs.trans_le (htime hz').1
  have hcont : ContinuousOn (fun z : ℂ ↦ W (s + z.re)) (timeSector δ) :=
    hW.comp (continuous_const.add continuous_re).continuousOn hshift
  have hcontN : ContinuousOn (fun x : ℝ ↦ wallForcing p κ (W x)) (Icc s (s + δ)) :=
    (hN.comp_continuousOn hW).mono (fun _ hx ↦ hs.trans_le hx.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontN
  have hIntegrable := integrable_sectorDuhamel (analyticOnNhd_wallHeat δ).continuousOn
    hN hcont hC hK (fun _ hz' ↦ hM _ (htime hz')) hz
  apply Prod.ext
  · rw [Prod.fst_add]
    change w (s + t) = dirichletHeat (t : ℂ) (dirichletValue (w s)) +
      (sectorDuhamel wallHeat (wallForcing p κ) (fun z ↦ W (s + z.re)) (t : ℂ)).1
    rw [hprofile s hs t ht]
    congr 1
    unfold sectorDuhamel
    rw [fst_integral hIntegrable]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro q _
    rfl
  · rw [Prod.snd_add]
    change wallScalars p κ u (s + t) = wallScalars p κ u s +
      (sectorDuhamel wallHeat (wallForcing p κ) (fun z ↦ W (s + z.re)) (t : ℂ)).2
    unfold sectorDuhamel
    rw [snd_integral hIntegrable]
    let f (q : ℝ) := wallScalars p κ u (s + q * t)
    let g (q : ℝ) := t • (wallForcing p κ (W (s + q * t))).2
    have hderiv (q : ℝ) (hq : q ∈ uIcc (0 : ℝ) 1) : HasDerivAt f (g q) q := by
      rw [uIcc_of_le zero_le_one] at hq
      have hsqt : 0 < s + q * t := add_pos_of_pos_of_nonneg hs (mul_nonneg hq.1 ht.le)
      have hlin : HasDerivAt (fun v : ℝ ↦ s + v * t) t q := by
        simpa only [id_eq, one_mul] using ((hasDerivAt_id q).mul_const t).const_add s
      have he := (hsc _ hsqt).scomp q hlin
      simpa only [f, g, Function.comp_def] using he
    have hg : ContinuousOn g (Icc (0 : ℝ) 1) := by
      suffices ContinuousOn (fun q : ℝ ↦ (wallForcing p κ (W (s + q * t))).2) (Icc 0 1) from
        this.const_smul t
      apply continuous_snd.comp_continuousOn ((hN.comp_continuousOn hW).comp
        (continuous_const.add (continuous_id.mul continuous_const)).continuousOn ?_)
      intro q hq
      exact add_pos_of_pos_of_nonneg hs (mul_nonneg hq.1 ht.le)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg.intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hFTC
    have hInt : (∫ q in Ioo (0 : ℝ) 1,
        ((t : ℂ) • wallHeat ((1 - (q : ℂ)) * t)
          (wallForcing p κ (W (s + ((q : ℂ) * t).re)))).2) =
        ∫ q in Ioo (0 : ℝ) 1, g q := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro q _
      have hqt : ((q : ℂ) * (t : ℂ)).re = q * t := by simp [Complex.mul_re]
      change (t : ℂ) • (wallForcing p κ (W (s + ((q : ℂ) * (t : ℂ)).re))).2 = _
      rw [hqt]
      exact IsScalarTower.algebraMap_smul ℂ t _
    rw [hInt, hFTC]
    simp [f]

/-- For the premium boundary, value matching supplies the strict source
bounds needed to turn the real flattened equation into holomorphic extensions. -/
theorem uniform_extensions_of_flattened_premium_wall
    (p : Parameters) {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hcontact : ∀ t > 0, premiumPut p b (b t) t = p.strike - b t)
    (w : ℝ → DirichletProfile) (hw : ContinuousOn w (Ioi 0))
    (hbounded : ∀ ε > 0, ∃ B ≥ 0, ∀ t ≥ ε, ‖w t‖ ≤ B)
    (hvel : ∀ t > 0, HasDerivAt (fun s ↦ (normalizedBoundaryGap p b s : ℂ))
      (wallVelocity (wallTrajectory p κ (normalizedBoundaryGap p b) w t)) t)
    (hprofile : ∀ s > 0, ∀ t > 0, w (s + t) = dirichletHeat (t : ℂ) (dirichletValue (w s)) +
      ∫ q in Ioo (0 : ℝ) 1,
        (t : ℂ) • dirichletHeat ((1 - (q : ℂ)) * t)
          (let r := s + ((q : ℂ) * (t : ℂ)).re
           wallVelocity (wallTrajectory p κ (normalizedBoundaryGap p b) w r) • dirichletDerivative (w r) +
             ((κ : ℂ) - 1) • dirichletValue (w r))) :
    HasUniformGapExtensions (normalizedBoundaryGap p b) := by
  refine uniform_extensions_of_flattened_wall p κ _ w hw ?_ (fun t ht ↦ ?_) hvel hprofile
  · intro ε hε
    obtain ⟨B, hB, hBtail⟩ := hbounded ε hε
    have hphysical := mul_pos (inv_pos.mpr (heatTimeScale_pos p)) hε
    obtain ⟨m, hm, hmtail⟩ := heatSourceWeight_lower_on_tail p hb hε
      (exerciseCarry_pos_of_premium_contact p hb hcontact hphysical)
    exact wallTrajectory_bound_of_profile p hκ hb w hε hB hm hBtail hmtail
  · exact (heatSourceWeight_pos_below_boundary_of_premium_contact p hb hcontact ht le_rfl).ne'

/-- The velocity in the bounded, discounted velocity profile. -/
theorem wallVelocity_of_undiscounted_weight (p : Parameters) (u : ℝ → ℝ)
    (w : ℝ → DirichletProfile) (t : ℝ) :
    wallVelocity (wallTrajectory p 0 u w t) =
      -((heatSourceWeight p (u t) : ℂ)⁻¹) * dirichletBoundaryDerivative (w t) := by
  change -(Complex.exp (-(↑(0 : ℝ) : ℂ) * (t : ℂ)) / sourceWeightComplex p (u t)) *
    dirichletBoundaryDerivative (w t) = _
  simp [sourceWeightComplex_ofReal]

end AmericanPut.Dividends
