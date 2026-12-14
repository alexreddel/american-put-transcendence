import AmericanPut.Analysis.HeatTailAway
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Heat potentials of moving tilted tails

Time differentiation is at a fixed source time. When the evaluation point is
separated from the current source boundary, the zero extension makes the
time and spatial derivatives agree across the diagonal of the Duhamel integral.
-/

namespace AmericanPut

open Filter MeasureTheory Metric Set
open scoped Topology

/-- The potential of the moving tilted tail, with source factor `exp r`. -/
noncomputable def heatTailPotential (z : ℝ) (c : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, Real.exp r * heatTailExtension z (c r) (t - r) x

private theorem integral_eq_fixed_of_vanish {F : ℝ → ℝ} {t T : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ T) (hzero : ∀ r > t, F r = 0) :
    (∫ r in (0 : ℝ)..t, F r) = ∫ r in Ioc 0 T, F r := by
  rw [intervalIntegral.integral_of_le ht]
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right htt
  have he : Ioc (0 : ℝ) T ∩ Ioc 0 t = Ioc 0 t := inter_eq_right.mpr hsub
  rw [← he, ← setIntegral_indicator measurableSet_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  by_cases hrt : r ≤ t
  · exact indicator_of_mem (show r ∈ Ioc 0 t from ⟨hr.1, hrt⟩) F
  · have hn : r ∉ Ioc (0 : ℝ) t := fun hh ↦ hrt hh.2
    rw [indicator_of_notMem hn, hzero r (lt_of_not_ge hrt)]

theorem heatTailPotential_eq_fixed (z : ℝ) (c : ℝ → ℝ) {t T : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ T) (x : ℝ) :
    heatTailPotential z c t x = ∫ r in Ioc 0 T, Real.exp r * heatTailExtension z (c r) (t - r) x := by
  exact integral_eq_fixed_of_vanish ht htt fun r hr ↦ by
    rw [heatTailExtension_of_nonpos z (c r) x (sub_nonpos.mpr hr.le), mul_zero]

private theorem hasDerivAt_fixedIntegral {F G : ℝ → ℝ → ℝ} {T t : ℝ} {J : Set ℝ}
    (hJ : J ∈ 𝓝 t) (hF : ∀ y, Measurable (F y)) (hG : Measurable (G t))
    {B : ℝ} (hB : ∀ y ∈ J, ∀ r ∈ Ioc 0 T, ‖F y r‖ ≤ B ∧ ‖G y r‖ ≤ B)
    (hD : ∀ r ∈ Ioc 0 T, ∀ y ∈ J, HasDerivAt (F · r) (G y r) y) :
    HasDerivAt (fun y ↦ ∫ r in Ioc 0 T, F y r) (∫ r in Ioc 0 T, G t r) t := by
  have hBI : IntegrableOn (fun _ : ℝ ↦ B) (Ioc 0 T) := integrableOn_const measure_Ioc_lt_top.ne
  have ht : t ∈ J := mem_of_mem_nhds hJ
  have htI : IntegrableOn (F t) (Ioc 0 T) := hBI.mono' (hF t).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ (hB t ht r hr).1)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc 0 T)) hJ
    (.of_forall fun y ↦ (hF y).aestronglyMeasurable) htI hG.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr y hy ↦ (hB y hy r hr).2) hBI
    (ae_restrict_of_forall_mem measurableSet_Ioc hD)).2

/-- A continuous moving cutoff gives a continuous premium potential,
including at expiry. The possible jump of the integrand at a single source
time has zero measure in the time integral. -/
theorem continuousOn_heatTailPotential (z : ℝ) {c : ℝ → ℝ} (hc : Continuous c) :
    ContinuousOn (fun q : ℝ × ℝ ↦ heatTailPotential z c q.1 q.2) (Ici 0 ×ˢ univ) := by
  rintro ⟨t, x⟩ ht
  let T := t + 1
  have hT : t < T := by dsimp [T]; linarith
  let F (q : ℝ × ℝ) (r : ℝ) := Real.exp r * heatTailExtension z (c r) (q.1 - r) q.2
  let B := Real.exp (T + |z| * (|x| + 1) + z ^ 2 * T)
  let S : Set (ℝ × ℝ) := Ici 0 ×ˢ univ
  let l := 𝓝[S] (t, x)
  have he : (fun q : ℝ × ℝ ↦ heatTailPotential z c q.1 q.2) =ᶠ[l]
      fun q ↦ ∫ r in Ioc 0 T, F q r := by
    filter_upwards [self_mem_nhdsWithin (s := S),
      nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually_lt continuousAt_const hT)] with q hq hqT
    exact heatTailPotential_eq_fixed z c hq.1 hqT.le q.2
  have hv : heatTailPotential z c t x = ∫ r in Ioc 0 T, F (t, x) r :=
    heatTailPotential_eq_fixed z c ht.1 hT.le x
  change Tendsto _ l (𝓝 (heatTailPotential z c t x))
  rw [hv]
  apply Tendsto.congr' he.symm
  refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc 0 T))
    (fun _ ↦ B) ?_ ?_ (integrableOn_const measure_Ioc_lt_top.ne) ?_
  · exact .of_forall fun q ↦ (Real.continuous_exp.measurable.mul
      ((measurable_heatTailExtension z).comp
        (show Measurable (fun r : ℝ ↦ (q.1 - r, c r, q.2)) by fun_prop))).aestronglyMeasurable
  · have hx : |x| < |x| + 1 := by linarith
    filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually_lt continuousAt_const hT),
      nhdsWithin_le_nhds (continuous_snd.abs.continuousAt.eventually_lt continuousAt_const hx)] with q hqT hqx
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro r hr
    change ‖Real.exp r * heatTailExtension z (c r) (q.1 - r) q.2‖ ≤ B
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos r)]
    have hzq : z * q.2 ≤ |z| * (|x| + 1) := by
        calc
          z * q.2 ≤ |z * q.2| := le_abs_self _
          _ = |z| * |q.2| := abs_mul _ _
          _ ≤ |z| * (|x| + 1) := mul_le_mul_of_nonneg_left hqx.le (abs_nonneg z)
    have hlag : q.1 - r ≤ T := by linarith [hr.1]
    calc
      _ ≤ Real.exp r * Real.exp (z * q.2 + z ^ 2 * (q.1 - r)) :=
        mul_le_mul_of_nonneg_left (norm_heatTailExtension_le z (c r) (q.1 - r) q.2) (Real.exp_nonneg r)
      _ ≤ _ := by
        rw [← Real.exp_add]
        dsimp [B]
        exact Real.exp_le_exp.mpr (by linarith [hr.2, mul_le_mul_of_nonneg_left hlag (sq_nonneg z)])
  · filter_upwards [(volume.restrict (Ioc 0 T)).ae_ne t] with r hr
    have htail := continuousAt_heatTailExtension z (t := t - r) (c := c r) (x := x)
      (fun hz ↦ (hr (sub_eq_zero.mp hz).symm).elim)
    have hmap : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 - r, c r, q.2)) (t, x) := by fun_prop
    have h := ((htail.comp (x := (t, x)) hmap).const_mul (Real.exp r)).tendsto
    exact h.mono_left nhdsWithin_le_nhds

private theorem exists_bound_heatTailKernel {c : ℝ → ℝ} (hc : Continuous c)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    (hsep : ∀ q ∈ K, q.1.1 = q.2 → q.1.2 < c q.2) {f : ℝ → ℝ → ℝ → ℝ}
    (hcont : ∀ t a x : ℝ, (t = 0 → x < a) →
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ f q.2.1 q.1 q.2.2) (t, a, x)) :
    ∃ B : ℝ, ∀ q ∈ K, ‖Real.exp q.2 * f (c q.2) (q.1.1 - q.2) q.1.2‖ ≤ B := by
  apply hK.exists_bound_of_continuousOn
  intro q hq
  apply ContinuousAt.continuousWithinAt
  have hmap : ContinuousAt (fun v : (ℝ × ℝ) × ℝ ↦ (v.1.1 - v.2, c v.2, v.1.2)) q := by
    fun_prop
  have hE : ContinuousAt (fun v : (ℝ × ℝ) × ℝ ↦ Real.exp v.2) q := by fun_prop
  have hV := (hcont _ _ _ (fun h ↦ hsep q hq (sub_eq_zero.mp h))).comp (x := q) hmap
  exact hE.mul (by simpa only [Function.comp_def] using hV)

/-- The heat potential solves the homogeneous heat equation to the left of
the current cutoff. Earlier source times need no spatial separation. -/
theorem hasDerivAt_heatTailPotential_heat_explicit (z : ℝ) {c : ℝ → ℝ} (hc : Continuous c)
    {t x : ℝ} (ht : 0 < t) (hx : x < c t) :
    let B := ∫ r in (0 : ℝ)..t, Real.exp r * heatTailExtensionDxx z (c r) (t - r) x
    ∃ A : ℝ, HasDerivAt (fun s ↦ heatTailPotential z c s x) B t ∧
      HasDerivAt (heatTailPotential z c t) A x ∧
      HasDerivAt (deriv (heatTailPotential z c t)) B x := by
  let U : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.2 < c q.1}
  have hU : IsOpen U := by
    unfold U
    exact (isOpen_lt (continuous_const : Continuous (fun _ : ℝ × ℝ ↦ (0 : ℝ))) continuous_fst).inter
      (isOpen_lt continuous_snd (hc.comp continuous_fst))
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (show (t, x) ∈ U from ⟨ht, hx⟩))
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hδr : δ < r := half_lt_self hr
  let T := t + δ
  let K := closedBall (t, x) δ ×ˢ Icc (0 : ℝ) T
  have hK : IsCompact K := (isCompact_closedBall (t,x) δ).prod isCompact_Icc
  have hKU : closedBall (t, x) δ ⊆ U := fun q hq ↦
    hrU (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hq).trans_lt hδr))
  have hsep : ∀ q ∈ K, q.1.1 = q.2 → q.1.2 < c q.2 := by
    intro q hq he
    rw [← he]
    exact (hKU hq.1).2
  let F (q : ℝ × ℝ) (s : ℝ) := Real.exp s * heatTailExtension z (c s) (q.1 - s) q.2
  let G (q : ℝ × ℝ) (s : ℝ) := Real.exp s * heatTailExtensionDx z (c s) (q.1 - s) q.2
  let H (q : ℝ × ℝ) (s : ℝ) := Real.exp s * heatTailExtensionDxx z (c s) (q.1 - s) q.2
  obtain ⟨B₁, h₁⟩ := exists_bound_heatTailKernel hc hK hsep
    (fun t a y h ↦ continuousAt_heatTailExtension z h)
  obtain ⟨B₂, h₂⟩ := exists_bound_heatTailKernel hc hK hsep
    (fun t a y h ↦ continuousAt_heatTailExtensionDx z h)
  obtain ⟨B₃, h₃⟩ := exists_bound_heatTailKernel hc hK hsep
    (fun t a y h ↦ continuousAt_heatTailExtensionDxx z h)
  let B := max B₁ (max B₂ B₃)
  have hbound (q : ℝ × ℝ) (hq : q ∈ closedBall (t, x) δ) (s : ℝ) (hs : s ∈ Ioc 0 T) :
      ‖F q s‖ ≤ B ∧ ‖G q s‖ ≤ B ∧ ‖H q s‖ ≤ B := by
    have hk : (q,s) ∈ K := ⟨hq, ⟨hs.1.le, hs.2⟩⟩
    exact ⟨(h₁ _ hk).trans (le_max_left _ _),
      (h₂ _ hk).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (h₃ _ hk).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hm (q : ℝ × ℝ) : Measurable (fun s : ℝ ↦ (q.1 - s, c s, q.2)) := by fun_prop
  have hmF (q : ℝ × ℝ) : Measurable (F q) :=
    Real.continuous_exp.measurable.mul ((measurable_heatTailExtension z).comp (hm q))
  have hmG (q : ℝ × ℝ) : Measurable (G q) :=
    Real.continuous_exp.measurable.mul ((measurable_heatTailExtensionDx z).comp (hm q))
  have hmH (q : ℝ × ℝ) : Measurable (H q) :=
    Real.continuous_exp.measurable.mul ((measurable_heatTailExtensionDxx z).comp (hm q))
  have hxt (y : ℝ) (hy : y ∈ ball x δ) : (t, y) ∈ closedBall (t, x) δ := by
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_self, max_le_iff]
    exact ⟨hδ.le, (Metric.mem_ball.mp hy).le⟩
  have htx (s : ℝ) (hs : s ∈ ball t δ) : (s, x) ∈ closedBall (t, x) δ := by
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_self, max_le_iff]
    exact ⟨(Metric.mem_ball.mp hs).le, hδ.le⟩
  have htime : HasDerivAt (fun s ↦ ∫ r in Ioc 0 T, F (s, x) r)
      (∫ r in Ioc 0 T, H (t, x) r) t := by
    apply hasDerivAt_fixedIntegral (ball_mem_nhds t hδ) (fun s ↦ hmF (s,x)) (hmH (t,x))
      (B := B)
    · intro s hs r hr
      have hh := hbound (s,x) (htx s hs) r hr
      exact ⟨hh.1, hh.2.2⟩
    · intro s hs u hu
      have hcut : u - s = 0 → x < c s := by
        intro he
        exact hsep ((u,x),s) ⟨htx u hu, ⟨hs.1.le,hs.2⟩⟩ (sub_eq_zero.mp he)
      have h := (hasDerivAt_heatTailExtension_time z hcut).comp u ((hasDerivAt_id u).sub_const s)
      simpa only [F,H, mul_one, Function.comp_def, id_eq] using h.const_mul (Real.exp s)
  have hspace (y : ℝ) (hy : y ∈ ball x δ) : HasDerivAt (heatTailPotential z c t)
      (∫ r in Ioc 0 T, G (t, y) r) y := by
    have hh := hasDerivAt_fixedIntegral (F := fun v r ↦ F (t,v) r) (G := fun v r ↦ G (t,v) r)
      (isOpen_ball.mem_nhds hy) (fun v ↦ hmF (t,v)) (hmG (t,y))
      (B := B)
      (fun v hv r hr ↦ ⟨(hbound (t,v) (hxt v hv) r hr).1, (hbound (t,v) (hxt v hv) r hr).2.1⟩)
      (fun r hr v hv ↦ (hasDerivAt_heatTailExtension_space z (c r) (t-r) v).const_mul (Real.exp r))
    apply hh.congr_of_eventuallyEq
    exact .of_forall fun v ↦ heatTailPotential_eq_fixed z c ht.le (le_add_of_nonneg_right hδ.le) v
  have hspace₂ : HasDerivAt (fun y ↦ ∫ r in Ioc 0 T, G (t, y) r)
      (∫ r in Ioc 0 T, H (t, x) r) x :=
    hasDerivAt_fixedIntegral (ball_mem_nhds x hδ) (fun v ↦ hmG (t,v)) (hmH (t,x))
      (B := B)
      (fun v hv r hr ↦ (hbound (t,v) (hxt v hv) r hr).2)
      (fun r hr v hv ↦ (hasDerivAt_heatTailExtensionDx_space z (c r) (t-r) v).const_mul (Real.exp r))
  change ∃ A : ℝ, HasDerivAt (fun s ↦ heatTailPotential z c s x) (∫ r in (0 : ℝ)..t, H (t,x) r) t ∧
    HasDerivAt (heatTailPotential z c t) A x ∧
    HasDerivAt (deriv (heatTailPotential z c t)) (∫ r in (0 : ℝ)..t, H (t,x) r) x
  rw [integral_eq_fixed_of_vanish ht.le (le_add_of_nonneg_right hδ.le)
    (F := H (t,x)) (fun r hr ↦ by
      dsimp [H]
      rw [heatTailExtensionDxx_of_nonpos z (c r) x (sub_nonpos.mpr hr.le), mul_zero])]
  refine ⟨_, htime.congr_of_eventuallyEq ?_, hspace x (mem_ball_self hδ),
    hspace₂.congr_of_eventuallyEq ?_⟩
  · filter_upwards [ball_mem_nhds t hδ, Ioi_mem_nhds ht] with u hu hu₀
    have huT : u ≤ T := by
      have hh : |u - t| < δ := by simpa only [Real.dist_eq] using Metric.mem_ball.mp hu
      have hh' := (abs_lt.mp hh).2
      dsimp [T]
      linarith
    exact heatTailPotential_eq_fixed z c (show 0 < u from hu₀).le huT x
  · filter_upwards [ball_mem_nhds x hδ] with y hy
    exact (hspace y hy).deriv

theorem hasDerivAt_heatTailPotential_heat (z : ℝ) {c : ℝ → ℝ} (hc : Continuous c)
    {t x : ℝ} (ht : 0 < t) (hx : x < c t) :
    ∃ A B : ℝ, HasDerivAt (fun s ↦ heatTailPotential z c s x) B t ∧
      HasDerivAt (heatTailPotential z c t) A x ∧
      HasDerivAt (deriv (heatTailPotential z c t)) B x := by
  obtain ⟨A, h⟩ := hasDerivAt_heatTailPotential_heat_explicit z hc ht hx
  exact ⟨A, _, h⟩

/-- Time differentiation of the tail potential away from its current source. -/
theorem hasDerivAt_heatTailPotential_time (z : ℝ) {c : ℝ → ℝ} (hc : Continuous c)
    {t x : ℝ} (ht : 0 < t) (hx : x < c t) :
    HasDerivAt (fun s ↦ heatTailPotential z c s x)
      (∫ r in (0 : ℝ)..t, Real.exp r * heatTailExtensionDxx z (c r) (t - r) x) t := by
  obtain ⟨A, h, _⟩ := hasDerivAt_heatTailPotential_heat_explicit z hc ht hx
  exact h

end AmericanPut
