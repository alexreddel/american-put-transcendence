import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Integration along a monotone graph

A continuous monotone function can be used as a Stieltjes integrator before
its derivative is known. The inverse of the sum of its two graph coordinates
gives a Lipschitz parametrization of the graph.
-/

namespace AmericanPut.Analysis

open Filter MeasureTheory Set
open scoped NNReal Topology

/-- Package a continuous monotone function with its Stieltjes measure. -/
def continuousStieltjes (c : ℝ → ℝ) (hmono : Monotone c) (hc : Continuous c) :
    StieltjesFunction ℝ where
  toFun := c
  mono' := hmono
  right_continuous' _ := hc.continuousAt.continuousWithinAt

@[simp] theorem continuousStieltjes_apply {c : ℝ → ℝ} {hmono : Monotone c}
    {hc : Continuous c} (x : ℝ) : continuousStieltjes c hmono hc x = c x := rfl

instance continuousStieltjes_nullSingletonClass {c : ℝ → ℝ} (hmono : Monotone c)
    (hc : Continuous c) : NullSingletonClass (continuousStieltjes c hmono hc).measure where
  measure_singleton x := by
    rw [StieltjesFunction.measure_singleton]
    change ENNReal.ofReal (c x - Function.leftLim c x) = 0
    rw [hc.continuousAt.continuousWithinAt.leftLim_eq, sub_self, ENNReal.ofReal_zero]

private theorem stieltjes_measure_eq_withDensity_deriv {c : ℝ → ℝ}
    (hmono : Monotone c) (hc : ∀ a b, AbsolutelyContinuousOnInterval c a b)
    (hcont : Continuous c) :
    (continuousStieltjes c hmono hcont).measure =
      volume.withDensity (fun x ↦ ENNReal.ofReal (deriv c x)) := by
  apply Measure.ext_of_Ioc
  intro x y hxy
  rw [StieltjesFunction.measure_Ioc, withDensity_apply _ measurableSet_Ioc]
  simp only [continuousStieltjes_apply]
  have hi := (hc x y).intervalIntegrable_deriv
  rw [← ofReal_integral_eq_lintegral_ofReal
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy.le |>.mp hi)
    (Eventually.of_forall fun _ ↦ hmono.deriv_nonneg),
    ← intervalIntegral.integral_of_le hxy.le, (hc x y).integral_deriv_eq_sub]

private theorem continuousStieltjes_id_measure :
    (continuousStieltjes id monotone_id continuous_id).measure = volume := by
  apply Measure.ext_of_Ioc
  intro x y _
  rw [StieltjesFunction.measure_Ioc, Real.volume_Ioc]
  rfl

/-- The order isomorphism sending graph time `x` to `x + c x`. -/
noncomputable def monotoneGraphClock {c : ℝ → ℝ} (hmono : Monotone c) (hc : Continuous c) :
    ℝ ≃o ℝ := by
  have hsum : Continuous (fun x ↦ x + c x) := continuous_id.add hc
  have htop : Tendsto (fun x ↦ x + c x) atTop atTop := by
    apply tendsto_atTop.mpr
    intro y
    filter_upwards [eventually_ge_atTop (max 0 (y - c 0))] with x hx
    have hcx := hmono ((le_max_left _ _).trans hx)
    have hy := (le_max_right (0 : ℝ) (y - c 0)).trans hx
    linarith
  have hbot : Tendsto (fun x ↦ x + c x) atBot atBot := by
    apply tendsto_atBot.mpr
    intro y
    filter_upwards [eventually_le_atBot (min 0 (y - c 0))] with x hx
    have hcx := hmono (hx.trans (min_le_left _ _))
    have hy := hx.trans (min_le_right (0 : ℝ) (y - c 0))
    linarith
  exact StrictMono.orderIsoOfSurjective (fun x ↦ x + c x)
    (fun _ _ hxy ↦ add_lt_add_of_lt_of_le hxy (hmono hxy.le)) (hsum.surjective htop hbot)

@[simp] theorem monotoneGraphClock_apply {c : ℝ → ℝ} (hmono : Monotone c) (hc : Continuous c)
    (x : ℝ) : monotoneGraphClock hmono hc x = x + c x := rfl

private theorem graphClock_coord_diff {c : ℝ → ℝ} (hmono : Monotone c) (hc : Continuous c)
    {u v : ℝ} (huv : u ≤ v) :
    0 ≤ (monotoneGraphClock hmono hc).symm v - (monotoneGraphClock hmono hc).symm u ∧
      0 ≤ c ((monotoneGraphClock hmono hc).symm v) - c ((monotoneGraphClock hmono hc).symm u) ∧
      ((monotoneGraphClock hmono hc).symm v - (monotoneGraphClock hmono hc).symm u) +
        (c ((monotoneGraphClock hmono hc).symm v) - c ((monotoneGraphClock hmono hc).symm u)) = v - u := by
  let e := monotoneGraphClock hmono hc
  have hcoord := e.symm.monotone huv
  refine ⟨sub_nonneg.mpr hcoord, sub_nonneg.mpr (hmono hcoord), ?_⟩
  have hu := e.apply_symm_apply u
  have hv := e.apply_symm_apply v
  simp only [e, monotoneGraphClock_apply] at hu hv
  change e.symm v - e.symm u + (c (e.symm v) - c (e.symm u)) = v - u
  linarith

theorem lipschitz_monotoneGraphClock_symm {c : ℝ → ℝ} (hmono : Monotone c) (hc : Continuous c) :
    LipschitzWith 1 ((monotoneGraphClock hmono hc).symm : ℝ → ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  wlog h : u ≤ v generalizing u v
  · rw [dist_comm u v, dist_comm ((monotoneGraphClock hmono hc).symm u)]
    exact this v u (le_of_not_ge h)
  obtain ⟨huv, hcv, ht⟩ := graphClock_coord_diff hmono hc h
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rw [abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp huv)), abs_of_nonpos (sub_nonpos.mpr h)]
  linarith

theorem lipschitz_monotoneGraphClock_cut {c : ℝ → ℝ} (hmono : Monotone c) (hc : Continuous c) :
    LipschitzWith 1 (fun u ↦ c ((monotoneGraphClock hmono hc).symm u)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  wlog h : u ≤ v generalizing u v
  · rw [dist_comm u v, dist_comm (c ((monotoneGraphClock hmono hc).symm u))]
    exact this v u (le_of_not_ge h)
  obtain ⟨huv, hcv, ht⟩ := graphClock_coord_diff hmono hc h
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rw [abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hcv)), abs_of_nonpos (sub_nonpos.mpr h)]
  linarith

private theorem integral_stieltjes_reparam {c : ℝ → ℝ} (hmono : Monotone c) (hc : Continuous c)
    (e : ℝ ≃o ℝ) {K : ℝ≥0} (hLip : LipschitzWith K (c ∘ e.symm)) (f : ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Ioc a b, f x ∂(continuousStieltjes c hmono hc).measure) =
      ∫ u in e a..e b, f (e.symm u) * deriv (c ∘ e.symm) u := by
  let d := c ∘ e.symm
  have hm : Monotone d := hmono.comp e.symm.monotone
  have hcd : Continuous d := hc.comp e.symm.continuous
  let ν := (continuousStieltjes d hm hcd).measure
  have hMap : (continuousStieltjes c hmono hc).measure = Measure.map e.symm ν := by
    apply Measure.ext_of_Ioc
    intro x y _
    rw [Measure.map_apply e.symm.continuous.measurable measurableSet_Ioc, e.symm.preimage_Ioc]
    simp [ν, StieltjesFunction.measure_Ioc, d]
  have hEmb : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  rw [hMap, hEmb.setIntegral_map, e.symm.preimage_Ioc, OrderIso.symm_symm,
    intervalIntegral.integral_of_le (e.monotone hab)]
  change (∫ u in Ioc (e a) (e b), f (e.symm u) ∂ν) = _
  unfold ν
  rw [stieltjes_measure_eq_withDensity_deriv hm
    (fun _ _ ↦ hLip.lipschitzOnWith.absolutelyContinuousOnInterval) hcd,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_deriv d).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ioc]
  apply integral_congr_ae
  refine Eventually.of_forall fun u ↦ ?_
  change (ENNReal.ofReal (deriv d u)).toReal • f (e.symm u) = f (e.symm u) * deriv d u
  rw [ENNReal.toReal_ofReal hm.deriv_nonneg, smul_eq_mul, mul_comm]

set_option maxHeartbeats 600000 in
/-- The chain rule integrated along a continuous monotone graph. The second
coordinate contributes a Stieltjes integral, including singular variation. -/
theorem integral_stieltjes_graph_chain_rule {c : ℝ → ℝ} (hmono : Monotone c)
    (hc : Continuous c) {a b : ℝ} (hab : a ≤ b) (F : ℝ × ℝ → ℝ)
    (hF : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 F (x, c x)) :
    F (b, c b) - F (a, c a) =
      (∫ x in a..b, fderiv ℝ F (x, c x) (1, 0)) +
      ∫ x in Ioc a b, fderiv ℝ F (x, c x) (0, 1) ∂(continuousStieltjes c hmono hc).measure := by
  let e := monotoneGraphClock hmono hc
  let α : ℝ → ℝ := e.symm
  let β := c ∘ α
  let γ := fun u ↦ (α u, β u)
  let I := Icc (e a) (e b)
  let G := F ∘ γ
  let Q := fun x ↦ fderiv ℝ F (x, c x) (1, 0)
  let R := fun x ↦ fderiv ℝ F (x, c x) (0, 1)
  let D₁ := fun u ↦ Q (α u) * deriv α u
  let D₂ := fun u ↦ R (α u) * deriv β u
  have hα : LipschitzWith 1 α := lipschitz_monotoneGraphClock_symm hmono hc
  have hβ : LipschitzWith 1 β := lipschitz_monotoneGraphClock_cut hmono hc
  have hγ : LipschitzWith 1 γ := hα.prodMk hβ
  have hmα : Monotone α := e.symm.monotone
  have hmβ : Monotone β := hmono.comp hmα
  have hei : e a ≤ e b := e.monotone hab
  have hmem {u : ℝ} (hu : u ∈ I) : α u ∈ Icc a b := by
    exact ⟨by simpa only [e.symm_apply_apply] using e.symm.monotone hu.1,
      by simpa only [e.symm_apply_apply] using e.symm.monotone hu.2⟩
  have hGloc : LocallyLipschitzOn I G := by
    intro u hu
    obtain ⟨K, T, hT, hLip⟩ := (hF (α u) (hmem hu)).exists_lipschitzOnWith
    exact ⟨K * 1, γ ⁻¹' T,
      mem_nhdsWithin_of_mem_nhds (hγ.continuous.continuousAt hT),
      hLip.comp hγ.lipschitzOnWith (mapsTo_preimage _ _)⟩
  obtain ⟨K, hG⟩ := hGloc.exists_lipschitzOnWith_of_compact (isCompact_Icc (a := e a) (b := e b))
  have hGac : AbsolutelyContinuousOnInterval G (e a) (e b) := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
    rwa [uIcc_of_le hei]
  have hcont (v : ℝ × ℝ) : ContinuousOn (fun u ↦ fderiv ℝ F (γ u) v) I := by
    intro u hu
    exact (((hF (α u) (hmem hu)).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const |>.comp_of_eq (f := γ) hγ.continuous.continuousAt rfl).continuousWithinAt
  have hD₁ : IntervalIntegrable D₁ volume (e a) (e b) := by
    refine (hα.lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv).continuousOn_mul ?_
    rw [uIcc_of_le hei]
    exact hcont (1, 0)
  have hD₂ : IntervalIntegrable D₂ volume (e a) (e b) := by
    refine (hβ.lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv).continuousOn_mul ?_
    rw [uIcc_of_le hei]
    exact hcont (0, 1)
  have hd : (∫ u in e a..e b, deriv G u) = ∫ u in e a..e b, D₁ u + D₂ u := by
    rw [intervalIntegral.integral_of_le hei, intervalIntegral.integral_of_le hei]
    apply integral_congr_ae
    filter_upwards [hmα.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      hmβ.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioc] with u huα huβ hu
    have huI : u ∈ I := ⟨hu.1.le, hu.2⟩
    have hDer := ((hF (α u) (hmem huI)).differentiableAt one_ne_zero).hasFDerivAt
    change HasFDerivAt F (fderiv ℝ F (γ u)) (γ u) at hDer
    rw [(hDer.comp_hasDerivAt u (huα.hasDerivAt.prodMk huβ.hasDerivAt)).deriv]
    change fderiv ℝ F (γ u) (deriv α u, deriv β u) = D₁ u + D₂ u
    rw [show (deriv α u, deriv β u) = deriv α u • (1, 0) + deriv β u • (0, 1) by
      ext <;> simp]
    rw [map_add, map_smul, map_smul]
    simp only [D₁, D₂, Q, R, γ, β, Function.comp_apply, smul_eq_mul, mul_comm]
  have hReparam₁ : (∫ u in e a..e b, D₁ u) = ∫ x in a..b, Q x := by
    rw [intervalIntegral.integral_of_le hab]
    simpa only [D₁, α, Function.id_comp, continuousStieltjes_id_measure] using
      (integral_stieltjes_reparam monotone_id continuous_id e (by simpa using hα) Q hab).symm
  have hReparam₂ : (∫ u in e a..e b, D₂ u) =
      ∫ x in Ioc a b, R x ∂(continuousStieltjes c hmono hc).measure :=
    (integral_stieltjes_reparam hmono hc e hβ R hab).symm
  rw [intervalIntegral.integral_add hD₁ hD₂, hReparam₁, hReparam₂] at hd
  rw [hGac.integral_deriv_eq_sub] at hd
  simpa only [G, Function.comp_apply, γ, α, β, e.symm_apply_apply] using hd

/-- Endpoint version of the chain rule. The values and the partial derivatives
need continuous traces at the endpoint, where `F` may be defined only from
one side of the path. -/
theorem integral_stieltjes_graph_chain_rule_of_continuousOn {c : ℝ → ℝ} (hmono : Monotone c)
    (hc : Continuous c) {a b : ℝ} (hab : a < b) (F : ℝ × ℝ → ℝ) (Q R : ℝ → ℝ)
    (hF : ∀ x ∈ Ico a b, ContDiffAt ℝ 1 F (x, c x))
    (hFc : ContinuousOn (fun x ↦ F (x, c x)) (Icc a b))
    (hQc : ContinuousOn Q (Icc a b)) (hRc : ContinuousOn R (Icc a b))
    (hQ : ∀ x ∈ Ico a b, fderiv ℝ F (x, c x) (1, 0) = Q x)
    (hR : ∀ x ∈ Ico a b, fderiv ℝ F (x, c x) (0, 1) = R x) :
    F (b, c b) - F (a, c a) =
      (∫ x in a..b, Q x) + ∫ x in Ioc a b, R x ∂(continuousStieltjes c hmono hc).measure := by
  let μ := (continuousStieltjes c hmono hc).measure
  have hEq : EqOn (fun y ↦ F (y, c y) - F (a, c a))
      (fun y ↦ (∫ x in a..y, Q x) + ∫ x in Ioc a y, R x ∂μ) (Ico a b) := by
    intro y hy
    have hsub : Icc a y ⊆ Ico a b := fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hy.2⟩
    have hh := integral_stieltjes_graph_chain_rule hmono hc hy.1 F (fun x hx ↦ hF x (hsub hx))
    change F (y, c y) - F (a, c a) = (∫ x in a..y, Q x) + ∫ x in Ioc a y, R x ∂μ
    rw [hh]
    congr 1
    · exact intervalIntegral.integral_congr fun x hx ↦ hQ x (hsub (uIcc_of_le hy.1 ▸ hx))
    · exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ hR x (hsub ⟨hx.1.le, hx.2⟩)
  have hQc' : ContinuousOn (fun y ↦ ∫ x in a..y, Q x) (Icc a b) := by
    rw [← uIcc_of_le hab.le] at hQc ⊢
    exact intervalIntegral.continuousOn_primitive_interval (hQc.integrableOn_compact isCompact_uIcc)
  have hRc' : ContinuousOn (fun y ↦ ∫ x in Ioc a y, R x ∂μ) (Icc a b) :=
    intervalIntegral.continuousOn_primitive (hRc.integrableOn_compact isCompact_Icc)
  have hsub : Icc a b ⊆ closure (Ico a b) := (closure_Ico hab.ne).ge
  exact hEq.of_subset_closure (hFc.sub continuousOn_const) (hQc'.add hRc')
    Ico_subset_Icc_self hsub ⟨hab.le, le_rfl⟩

end AmericanPut.Analysis
