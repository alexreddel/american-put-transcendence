import AmericanPut.Analysis.SectorDuhamel

/-!
# Holomorphic Duhamel solutions on a short sector

The analytic functions form a closed subspace of the bounded continuous
functions for the supremum metric. The Duhamel map preserves a closed
ball and is a contraction when its square-root bound is small enough.
-/

namespace AmericanPut.Analysis

open Filter Metric Set
open scoped BoundedContinuousFunction NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private noncomputable def extendBounded {U : Set ℂ} (f : U →ᵇ E) (z : ℂ) : E :=
  open Classical in if hz : z ∈ U then f ⟨z, hz⟩ else 0

omit [NormedSpace ℂ E] [CompleteSpace E] in
private theorem extendBounded_eq {U : Set ℂ} (f : U →ᵇ E) {z : ℂ} (hz : z ∈ U) :
    extendBounded f z = f ⟨z, hz⟩ := by
  rw [extendBounded, dite_eq_left hz]

private def analyticBall (U : Set ℂ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) : Set (U →ᵇ E) :=
  {f | AnalyticOnNhd ℂ (extendBounded f) U ∧ ‖f‖ ≤ R}

private theorem isClosed_analyticBall {U : Set ℂ} (hU : IsOpen U) (R : ℝ) :
    IsClosed (analyticBall U E R) := by
  refine isClosed_iff_clusterPt.mpr fun f hf ↦ ?_
  let l : Filter (U →ᵇ E) := 𝓝[analyticBall U E R] f
  have : l.NeBot := hf
  have ht : Tendsto id l (𝓝 f) := nhdsWithin_le_nhds
  have huni := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht
  have hlim : TendstoUniformlyOn (fun g : U →ᵇ E ↦ extendBounded g) (extendBounded f) l U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp huni ε hε] with g hg z hz
    simpa only [extendBounded_eq _ hz, id_eq] using hg ⟨z, hz⟩
  have hs : ∀ᶠ g in l, g ∈ analyticBall U E R := self_mem_nhdsWithin
  exact ⟨(hlim.tendstoLocallyUniformlyOn.differentiableOn
      (hs.mono fun _ hg ↦ hg.1.differentiableOn) hU).analyticOnNhd hU,
    le_of_tendsto ht.norm (hs.mono fun _ hg ↦ hg.2)⟩

omit [CompleteSpace E] in
private theorem zero_mem_analyticBall {U : Set ℂ} {R : ℝ} (hU : IsOpen U) (hR : 0 ≤ R) :
    (0 : U →ᵇ E) ∈ analyticBall U E R := by
  refine ⟨(analyticOnNhd_const (v := (0 : E))).congr hU ?_, by simpa using hR⟩
  exact fun z hz ↦ (extendBounded_eq (0 : U →ᵇ E) hz).symm

/-- Short-sector existence for the analytic Duhamel equation on the
closed ball of radius `R`. The hypotheses quantify the operator
singularity, the size of the free term, and the Lipschitz bound on the ball. -/
theorem exists_analytic_sectorDuhamel_solution {δ C M L R A : ℝ}
    {S : ℂ → F →L[ℂ] E} {N : E → F} {free : ℂ → E}
    (hS : AnalyticOnNhd ℂ S (timeSector δ)) (hN : AnalyticOnNhd ℂ N univ)
    (hfree : AnalyticOnNhd ℂ free (timeSector δ))
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hK : ∀ z ∈ timeSector δ, ‖S z‖ * Real.sqrt ‖z‖ ≤ C)
    (hA : ∀ z ∈ timeSector δ, ‖free z‖ ≤ A)
    (hM : ∀ x : E, ‖x‖ ≤ R → ‖N x‖ ≤ M)
    (hLip : ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖N x - N y‖ ≤ L * ‖x - y‖)
    (hball : A + 2 * C * Real.sqrt δ * M ≤ R)
    (hsmall : 2 * C * Real.sqrt δ * L < 1) :
    ∃ w : ℂ → E, AnalyticOnNhd ℂ w (timeSector δ) ∧
      (∀ z ∈ timeSector δ, ‖w z‖ ≤ R) ∧
      EqOn w (fun z ↦ free z + sectorDuhamel S N w z) (timeSector δ) := by
  let U := timeSector δ
  let B := analyticBall U E R
  have hU : IsOpen U := isOpen_timeSector δ
  let : CompleteSpace B := (isClosed_analyticBall hU R).completeSpace_coe
  let zero : B := ⟨0, zero_mem_analyticBall hU hR⟩
  let : Nonempty B := ⟨zero⟩
  have hbound (w : B) (z : ℂ) (hz : z ∈ U) : ‖extendBounded w.val z‖ ≤ R := by
    rw [extendBounded_eq _ hz]
    exact (w.val.norm_coe_le_norm ⟨z, hz⟩).trans w.property.2
  have hNbound (w : B) (z : ℂ) (hz : z ∈ U) : ‖N (extendBounded w.val z)‖ ≤ M :=
    hM _ (hbound w z hz)
  let φ (w : B) (z : ℂ) := free z + sectorDuhamel S N (extendBounded w.val) z
  have han (w : B) : AnalyticOnNhd ℂ (φ w) U :=
    hfree.add (analyticOnNhd_sectorDuhamel hS hN w.property.1 hC hK (hNbound w))
  have hb (w : B) (z : ℂ) (hz : z ∈ U) : ‖φ w z‖ ≤ R :=
    (norm_add_le _ _).trans
      ((add_le_add (hA z hz) (norm_sectorDuhamel_le hC hK (hNbound w) hz)).trans hball)
  let mapBC (w : B) : U →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ φ w z) (continuousOn_iff_continuous_domRestrict.mp (han w).continuousOn) R
    (fun z ↦ hb w z z.property)
  have heval (w : B) (z : U) : mapBC w z = φ w z := rfl
  let mapBall (w : B) : B := ⟨mapBC w,
    (han w).congr hU (fun z hz ↦ by rw [extendBounded_eq _ hz, heval]),
    (BoundedContinuousFunction.norm_le hR).2 (fun z ↦ hb w z z.property)⟩
  have hk : 0 ≤ 2 * C * Real.sqrt δ * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (Real.sqrt_nonneg _)) hL
  let k : ℝ≥0 := ⟨2 * C * Real.sqrt δ * L, hk⟩
  have hcontract : ContractingWith k mapBall := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    change dist (mapBC u) (mapBC v) ≤ (k : ℝ) * dist u.val v.val
    refine (BoundedContinuousFunction.dist_le (mul_nonneg k.coe_nonneg dist_nonneg)).2 fun z ↦ ?_
    have hD (y : ℂ) (hy : y ∈ U) :
        ‖N (extendBounded u.val y) - N (extendBounded v.val y)‖ ≤ L * dist u.val v.val := by
      refine (hLip _ _ (hbound u y hy) (hbound v y hy)).trans ?_
      rw [extendBounded_eq _ hy, extendBounded_eq _ hy, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left
        (u.val.dist_coe_le_dist (g := v.val) (⟨y, hy⟩ : U)) hL
    have h := norm_sectorDuhamel_sub_le hS.continuousOn (continuousOn_univ.mp hN.continuousOn)
      u.property.1.continuousOn v.property.1.continuousOn hC hK (hNbound u) (hNbound v)
      hD z.property
    rw [heval, heval, dist_eq_norm]
    change ‖φ u z - φ v z‖ ≤ (2 * C * Real.sqrt δ * L) * dist u.val v.val
    simpa only [φ, add_sub_add_left_eq_sub, mul_assoc] using h
  let w := hcontract.fixedPoint
  have hw : mapBall w = w := hcontract.fixedPoint_isFixedPt.eq
  refine ⟨extendBounded w.val, w.property.1, hbound w, ?_⟩
  intro z hz
  have h := congrArg (fun g : B ↦ g.val ⟨z, hz⟩) hw
  rw [extendBounded_eq _ hz]
  exact h.symm

end AmericanPut.Analysis
