import AmericanPut.Analysis.DirichletHeatAnalytic
import AmericanPut.Analysis.RealDirichletKernel
import AmericanPut.Analysis.RealHeatApproximation
import AmericanPut.Analysis.SectorDuhamel

/-!
# Variation of constants on the fixed half-line

Differentiate a Dirichlet profile against the backward heat kernel. The
second spatial derivative cancels the derivative of the backward operator.
-/

namespace AmericanPut.Analysis

open Complex Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology

local instance : ContinuousSMul ℝ (HalfLineForcing →L[ℂ] DirichletProfile) :=
  IsScalarTower.continuousSMul ℂ

private noncomputable def valueAt (x : ℝ) : DirichletProfile →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ x).comp
    ((ContinuousLinearMap.fst ℂ (ℝ →ᵇ ℂ) (ℝ →ᵇ ℂ)).comp dirichletProfiles.subtypeL)

private theorem differentiableAt_dirichletHeat_real {h : ℝ} (hh : 0 < h) :
    DifferentiableAt ℝ (fun h : ℝ ↦ dirichletHeat (h : ℂ)) h := by
  have hz : (h : ℂ) ∈ timeSector (h + 1) :=
    ⟨by simpa using hh, by simp [norm_real, Real.norm_eq_abs, abs_of_pos hh]⟩
  exact ((analyticOnNhd_dirichletHeat (h + 1) (h : ℂ) hz).differentiableAt
    |>.restrictScalars ℝ).comp h Complex.ofRealCLM.differentiableAt

set_option maxHeartbeats 800000 in
/-- The backward heat test differentiates to the heat evolution of the
inhomogeneous term. -/
theorem hasDerivAt_dirichletHeat_backward {w : ℝ → DirichletProfile} {r T : ℝ}
    (hrT : r < T) (g N : HalfLineForcing)
    (hw : HasDerivAt (fun u ↦ dirichletValue (w u)) g r)
    (hw₂ : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (w r).val.2
      (halfLineExtension (g - N) y) y) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (dirichletHeat ((T - u : ℝ) : ℂ) (dirichletValue (w u))).val.1 x)
      ((dirichletHeat ((T - r : ℝ) : ℂ) N).val.1 x) r := by
  have hp : 0 < T - r := sub_pos.mpr hrT
  let S := fun u : ℝ ↦ dirichletHeat ((T - u : ℝ) : ℂ)
  let v := dirichletValue (w r)
  let L := (valueAt x).restrictScalars ℝ
  have hS : ContinuousAt S r :=
    (differentiableAt_dirichletHeat_real hp).continuousAt.comp
      ((hasDerivAt_id r).const_sub T).continuousAt
  let K := ∫ y in Ioi (0 : ℝ), realDirichletKernelDyy (T - r) x y * halfLineExtension v y
  have hK₀ := (hasDerivAt_dirichletHeat_real_value hp v x).scomp r ((hasDerivAt_id r).const_sub T)
  have hK : HasDerivAt (fun u ↦ L (S u v)) (-K) r := by
    change HasDerivAt (fun u ↦ L (S u v)) ((-1 : ℝ) • K) r at hK₀
    simpa only [neg_one_smul] using hK₀
  have hvar : HasDerivAt (fun u ↦ L (S u (dirichletValue (w u) - v))) (L (S r g)) r := by
    rw [hasDerivAt_iff_tendsto_slope]
    have heval : Continuous (fun p : (HalfLineForcing →L[ℂ] DirichletProfile) × HalfLineForcing ↦
        L (p.1 p.2)) := L.continuous.comp isBoundedBilinearMap_apply.continuous
    have hc := heval.continuousAt.tendsto.comp
      ((hS.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hw.tendsto_slope)
    refine hc.congr (fun u ↦ ?_)
    change L (S u (slope (fun u ↦ dirichletValue (w u)) r u)) = _
    simp only [slope, v, vsub_eq_sub, sub_self, map_zero, sub_zero]
    change L (((S u).restrictScalars ℝ) ((u - r)⁻¹ • (dirichletValue (w u) - dirichletValue (w r)))) = _
    rw [map_smul, map_smul]
    rfl
  have hM : IntegrableOn (realDirichletKernel (T - r) x * halfLineExtension (g - N))
      (Ioi (0 : ℝ)) := by
    refine ((integrable_realDirichletKernel hp x).norm.mul_const ‖g - N‖).integrableOn.mono'
      (((integrable_realDirichletKernel hp x).aestronglyMeasurable.mul
        (continuous_halfLineExtension (g - N)).aestronglyMeasurable).restrict) ?_
    exact Eventually.of_forall fun y ↦ by
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_halfLineExtension_le _ _) (norm_nonneg _)
  have htransfer := integral_realDirichletKernel_mul_second hp x (w r) hw₂ hM
  have hright : (∫ y in Ioi (0 : ℝ), realDirichletKernelDyy (T - r) x y * (w r).val.1 y) = K := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy₀ : 0 ≤ y := (show 0 < y from hy).le
    simp [v, halfLineExtension, max_eq_left hy₀]
  have hk : L (S r (g - N)) = K := (dirichletHeat_real_value hp _ x).trans (htransfer.trans hright)
  have hout : L (S r g) + -K = L (S r N) := by
    rw [← hk, map_sub, map_sub]
    abel
  change HasDerivAt (fun u ↦ L (S u (dirichletValue (w u)))) (L (S r N)) r
  rw [← hout]
  convert hvar.add hK using 1
  funext u
  simp only [Pi.add_apply, map_sub, sub_add_cancel]

private theorem tendsto_dirichletHeat_variable_initial {α : Type*} {l : Filter α}
    {h : α → ℝ} {w : α → DirichletProfile} {w₀ : DirichletProfile}
    (hh : Tendsto h l (𝓝[>] 0)) (hw : Tendsto w l (𝓝 w₀)) (x : ℝ) :
    Tendsto (fun a ↦ (dirichletHeat (h a : ℂ) (dirichletValue (w a))).val.1 x)
      l (𝓝 (w₀.val.1 x)) := by
  let C := (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt (8 * Real.pi)
  have hp : ∀ᶠ a in l, 0 < h a := hh.eventually self_mem_nhdsWithin
  have hdiff : Tendsto (fun a ↦ (dirichletHeat (h a : ℂ) (dirichletValue (w a - w₀))).val.1 x)
      l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun a ↦ C * ‖w a - w₀‖)
    · filter_upwards [hp] with a ha
      let v := dirichletHeat (h a : ℂ) (dirichletValue (w a - w₀))
      have hz : (h a : ℂ) ∈ timeSector (h a + 1) :=
        ⟨by simpa using ha, by simp [norm_real, Real.norm_eq_abs, abs_of_pos ha]⟩
      exact (v.val.1.norm_coe_le_norm x).trans
        ((norm_fst_le v.val).trans (norm_dirichletHeat_initial_le hz (w a - w₀)))
    · simpa only [sub_self, norm_zero, mul_zero] using (hw.sub_const w₀).norm.const_mul C
  have hfixed := (tendsto_dirichletHeat_initial w₀ x).1.comp hh
  have hadd := hdiff.add hfixed
  rw [zero_add] at hadd
  refine hadd.congr (fun a ↦ ?_)
  change valueAt x (dirichletHeat (h a : ℂ) (dirichletValue (w a - w₀))) +
      valueAt x (dirichletHeat (h a : ℂ) (dirichletValue w₀)) =
    valueAt x (dirichletHeat (h a : ℂ) (dirichletValue (w a)))
  simp only [map_sub, sub_add_cancel]

private theorem dirichletProfile_eq_of_value_eq {v w : DirichletProfile}
    (h : ∀ x, v.val.1 x = w.val.1 x) : v = w := by
  have hv : v.val.1 = w.val.1 := BoundedContinuousFunction.ext h
  apply Subtype.ext
  refine Prod.ext hv (BoundedContinuousFunction.ext fun x ↦ ?_)
  exact (hv ▸ v.property.2 x).unique (w.property.2 x)

/-- Pointwise time derivatives that are continuous in the forcing norm
give time differentiability in that norm. -/
theorem hasDerivAt_halfLineForcing_of_pointwise {f g : ℝ → HalfLineForcing}
    (hg : ContinuousOn g (Ioi 0))
    (hpoint : ∀ t > 0, ∀ y : Ici (0 : ℝ), HasDerivAt (fun u ↦ f u y) (g t y) t)
    {r : ℝ} (hr : 0 < r) : HasDerivAt f (g r) r := by
  have hrg := hg.continuousAt (Ioi_mem_nhds hr)
  have hmeas : StronglyMeasurableAtFilter g (𝓝 r) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hg r hr
  have hderiv := (intervalIntegral.integral_hasDerivAt_right
    (a := r) (b := r) IntervalIntegrable.refl hmeas hrg).const_add (f r)
  apply hderiv.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  have hsub : uIcc r t ⊆ Ioi (0 : ℝ) := fun z hz ↦ (lt_min hr ht).trans_le hz.1
  have hI : IntervalIntegrable g volume r t := (hg.mono hsub).intervalIntegrable
  apply BoundedContinuousFunction.ext
  intro y
  let e : HalfLineForcing →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ y
  have hi : IntervalIntegrable (fun u ↦ e (g u)) volume r t :=
    ⟨e.integrable_comp hI.1, e.integrable_comp hI.2⟩
  have hFTC : (∫ u in r..t, e (g u)) = e (f t) - e (f r) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ hpoint z (hsub hz) y) hi
  rw [e.intervalIntegral_comp_comm hI] at hFTC
  change e (f t) = e (f r + ∫ u in r..t, g u)
  rw [map_add, hFTC]
  abel

set_option maxHeartbeats 1000000 in
/-- A continuous Dirichlet profile satisfying the pointwise parabolic
equation and differentiable in the uniform value norm satisfies the real
Duhamel equation. -/
theorem real_dirichlet_mild_of_classical (w : ℝ → DirichletProfile) (N : DirichletProfile → HalfLineForcing)
    (hw : ContinuousOn w (Ioi 0)) (hN : Continuous N)
    (g : ℝ → HalfLineForcing)
    (htime : ∀ r > 0, HasDerivAt (fun u ↦ dirichletValue (w u)) (g r) r)
    (hspace : ∀ r > 0, ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (w r).val.2
      (halfLineExtension (g r - N (w r)) y) y)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    w (s + t) = dirichletHeat (t : ℂ) (dirichletValue (w s)) +
      sectorDuhamel dirichletHeat N (fun z ↦ w (s + z.re)) (t : ℂ) := by
  let δ := t + 1
  let W := fun z : ℂ ↦ w (s + z.re)
  let qtime := fun q : ℝ ↦ s + q * t
  let lag := fun q : ℝ ↦ (1 - q) * t
  let F := fun q : ℝ ↦ (t : ℂ) • dirichletHeat ((1 - (q : ℂ)) * (t : ℂ)) (N (W ((q : ℂ) * t)))
  have hz : (t : ℂ) ∈ timeSector δ :=
    ⟨by simpa using ht, by simp [δ, norm_real, Real.norm_eq_abs, abs_of_pos ht]⟩
  have hW : ContinuousOn W (timeSector δ) :=
    hw.comp (continuous_const.add Complex.continuous_re).continuousOn
      (fun z hz' ↦ show 0 < s + z.re from add_pos hs (timeSector_re_pos hz'))
  have himage : MapsTo (fun z : ℂ ↦ s + z.re) (timeSector δ) (Icc s (s + δ)) := by
    intro z hz'
    have hr := timeSector_re_pos hz'
    have hb := (Complex.re_le_norm z).trans hz'.2.le
    exact ⟨by linarith, by linarith⟩
  have hsub : Icc s (s + δ) ⊆ Ioi 0 := fun _ hr ↦ hs.trans_le hr.1
  have hcN : ContinuousOn (fun r : ℝ ↦ ‖N (w r)‖) (Icc s (s + δ)) :=
    (hN.comp_continuousOn (hw.mono hsub)).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcN).bddAbove
  have hM' : ∀ z ∈ timeSector δ, ‖N (W z)‖ ≤ M := fun z h ↦ hM ⟨_, himage h, rfl⟩
  let C := max (2 * (Real.sqrt (4 * Real.pi))⁻¹ * Real.sqrt (8 * Real.pi) * Real.sqrt δ)
    (8 * (Real.sqrt (4 * Real.pi))⁻¹)
  have hC : 0 ≤ C := (by positivity : 0 ≤ 8 * (Real.sqrt (4 * Real.pi))⁻¹).trans (le_max_right ..)
  have hbound z (hz' : z ∈ timeSector δ) : ‖dirichletHeat z‖ * Real.sqrt ‖z‖ ≤ C :=
    norm_dirichletHeat_mul_sqrt_le hz'
  have hF : IntegrableOn F (Ioo (0 : ℝ) 1) :=
    integrable_sectorDuhamel (continuousOn_dirichletHeat δ) hN hW hC hbound hM' hz
  apply dirichletProfile_eq_of_value_eq
  intro x
  let E := valueAt x
  let V := fun q : ℝ ↦ E (dirichletHeat (lag q : ℂ) (dirichletValue (w (qtime q))))
  have hderiv q (hq : q ∈ Ioo (0 : ℝ) 1) : HasDerivAt V (E (F q)) q := by
    have hq₁ : 0 < qtime q := add_pos hs (mul_pos hq.1 ht)
    have hq₂ : qtime q < s + t := by
      unfold qtime
      linarith [(mul_lt_mul_of_pos_right hq.2 ht)]
    have hqtime : HasDerivAt qtime t q := by
      simpa [qtime] using (((hasDerivAt_id q).mul_const t).const_add s)
    have hh := (hasDerivAt_dirichletHeat_backward hq₂ (g _) (N (w _))
      (htime _ hq₁) (hspace _ hq₁) x).scomp q hqtime
    have he : ∀ p, s + t - qtime p = lag p := fun p ↦ by unfold qtime lag; ring
    simp only [Function.comp_def, he] at hh
    change HasDerivAt (fun p ↦ (dirichletHeat (lag p : ℂ) (dirichletValue (w (qtime p)))).val.1 x)
      (E (F q)) q
    have hFq : F q = (t : ℂ) • dirichletHeat (lag q : ℂ) (N (w (qtime q))) := by
      simp only [F, W, lag, qtime, ← ofReal_mul, ofReal_re, ← ofReal_sub, ← ofReal_one]
    rw [hFq, map_smul]
    exact hh
  have hq₀ (r : ℝ) (hr : 0 ≤ r) : ContinuousAt (fun q ↦ w (qtime q)) r := by
    have hqr : ContinuousAt qtime r := by unfold qtime; fun_prop
    have hpos : 0 < qtime r := add_pos_of_pos_of_nonneg hs (mul_nonneg hr ht.le)
    exact (hw.continuousAt (Ioi_mem_nhds hpos)).comp hqr
  have h0 : Tendsto V (𝓝[>] 0) (𝓝 (E (dirichletHeat (t : ℂ) (dirichletValue (w s))))) := by
    have hSw : ContinuousAt (fun q ↦ dirichletHeat (lag q : ℂ)) 0 := by
      have hlag : lag 0 = t := by simp [lag]
      exact ((differentiableAt_dirichletHeat_real (hlag.symm ▸ ht)).continuousAt).comp
        (by unfold lag; fun_prop)
    have hw₀ := hq₀ 0 le_rfl
    have hc : ContinuousAt V 0 := E.continuous.continuousAt.comp
      (hSw.clm_apply (dirichletValue.continuous.continuousAt.comp hw₀))
    simpa [V, lag, qtime] using hc.continuousWithinAt.tendsto (s := Ioi 0)
  have h1 : Tendsto V (𝓝[<] 1) (𝓝 (E (w (s + t)))) := by
    have hlag : Tendsto lag (𝓝[<] 1) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt lag 1 := by unfold lag; fun_prop
        simpa [lag] using hc.continuousWithinAt.tendsto (s := Iio 1)
      · filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ))] with q hq
        exact mul_pos (sub_pos.mpr hq) ht
    have hwt : Tendsto (fun q ↦ w (qtime q)) (𝓝[<] (1 : ℝ)) (𝓝 (w (s + t))) := by
      simpa [qtime] using (hq₀ 1 zero_le_one).continuousWithinAt.tendsto (s := Iio (1 : ℝ))
    exact tendsto_dirichletHeat_variable_initial hlag hwt x
  have hEF : IntegrableOn (fun q ↦ E (F q)) (Ioo (0 : ℝ) 1) := E.integrable_comp hF
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    hderiv ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hEF) h0 h1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    E.integral_comp_comm hF] at hFTC
  change E (w (s + t)) = E (dirichletHeat (t : ℂ) (dirichletValue (w s)) + ∫ q in Ioo (0 : ℝ) 1, F q)
  rw [map_add, hFTC]
  abel

end AmericanPut.Analysis
