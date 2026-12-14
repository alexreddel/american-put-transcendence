import AmericanPut.Analysis.ElementaryContinuation
import AmericanPut.Analysis.LaplaceAnalytic
import AmericanPut.Analysis.RemainderContinuation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Initial slit continuation of the gap transform

The principal square root brings the order-one Taylor identity to a slit
half-plane. Agreement with the original transform uses the complex identity
principle together with the equation on the positive real ray.
-/

namespace AmericanPut

open Complex Set Filter
open scoped Topology

@[simp] theorem complexSqrt_sq (s : ℂ) : Complex.sqrt s ^ (2 : ℕ) = s := by
  unfold Complex.sqrt
  rw [← cpow_mul_nat, show (2⁻¹ : ℂ) * (2 : ℕ) = 1 by norm_num, cpow_one]

open scoped ComplexOrder in
theorem complexSqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) :=
  Complex.sqrt_of_nonneg (by exact_mod_cast hx)

theorem complexSqrt_re_pos {s : ℂ} (hs : s ∈ slitPlane) : 0 < (Complex.sqrt s).re := by
  have harg := mem_slitPlane_iff_arg.mp hs
  unfold Complex.sqrt
  rw [cpow_def_of_ne_zero harg.2, exp_re]
  have hm : (log s * (2⁻¹ : ℂ)).im = s.arg / 2 := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.mul_im]
    simp [Complex.log_im, div_eq_mul_inv]
  rw [hm]
  apply mul_pos (Real.exp_pos _)
  have hlt := lt_of_le_of_ne (arg_le_pi s) harg.1
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_pi_lt_arg s], by linarith⟩

theorem analyticAt_complexSqrt {s : ℂ} (hs : s ∈ slitPlane) :
    AnalyticAt ℂ Complex.sqrt s :=
  analyticAt_id.cpow analyticAt_const hs

/-- Agreement on a real ray starting inside a connected domain determines
the holomorphic continuation throughout the domain. -/
theorem eqOn_of_analyticOnNhd_of_eq_real_tail {U : Set ℂ} {F G : ℂ → ℂ} {a : ℝ}
    (hF : AnalyticOnNhd ℂ F U) (hG : AnalyticOnNhd ℂ G U)
    (hU : IsPreconnected U) (ha : (a : ℂ) ∈ U)
    (heq : ∀ t : ℝ, a < t → F (t : ℂ) = G (t : ℂ)) : EqOn F G U := by
  refine hF.eqOn_of_preconnected_of_frequently_eq hG hU ha ?_
  have hT : Tendsto (ofReal : ℝ → ℂ) (𝓝[>] a) (𝓝[≠] (a : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (continuous_ofReal.continuousAt.tendsto (x := a)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := a)] with t ht
      change (t : ℂ) ≠ (a : ℂ)
      exact_mod_cast ne_of_gt (show a < t from ht)
  apply hT.frequently
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin (a := a)] with t ht
  exact heq t ht

/-- Slit half-plane reached by a continuation to depth `M`. -/
def slitHalfPlane (M : ℝ) : Set ℂ := {s | -M < s.re} ∩ slitPlane

/-- Continuation at depth one supplied by the first Taylor remainder. -/
noncomputable def initialGapContinuation (p : Parameters) (u : ℝ → ℝ) (s : ℂ) : ℂ :=
  continuedElementaryTransform p (Complex.sqrt s) +
    continuedGapRemainder u 1 (rho p) (Complex.sqrt s)

theorem analyticOnNhd_initialGapContinuation (p : Parameters) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t)) :
    AnalyticOnNhd ℂ (initialGapContinuation p u) (slitHalfPlane 1) := by
  intro s hs
  have hpos := complexSqrt_re_pos hs.2
  have hne : Complex.sqrt s ≠ -1 := by
    intro he
    rw [he] at hpos
    norm_num at hpos
  have hre : -(1 : ℝ) < ((Complex.sqrt s) ^ (2 : ℕ)).re := by
    rw [complexSqrt_sq]
    exact hs.1
  exact ((analyticOnNhd_continuedElementaryTransform p _ hne).comp
    (analyticAt_complexSqrt hs.2)).add
    ((analyticOnNhd_continuedGapRemainder 1 (rho p) hu hM hdecay _ hre).comp
      (analyticAt_complexSqrt hs.2))

/-- The normalized Laplace equation (4), on the real ray where it comes from
the adjoint heat equation. -/
def SatisfiesGapEquation (p : Parameters) (u : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 1 < x →
    (∫ t in Ioi (0 : ℝ), laplaceWeight ((x : ℂ) ^ 2) t *
      Complex.exp (-((rho p : ℂ) + x) * u t)) =
        (1 + (x : ℂ)) * Complex.exp (-((rho p : ℂ) + x) * mu p) /
          ((1 - (rho p : ℂ)) * ((x : ℂ) ^ 2 - 1))

private theorem initialGapContinuation_eq_real (p : Parameters) {u : ℝ → ℝ}
    (hu : Measurable u) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hEq : SatisfiesGapEquation p u) {s : ℝ} (hs : 1 < s) :
    initialGapContinuation p u s = gapTransform u 1 s := by
  let x := Real.sqrt s
  have hx : 1 < x := (Real.lt_sqrt (by norm_num)).2 (by simpa using hs)
  have hsx : (x : ℂ) ^ 2 = (s : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (show 0 ≤ s by linarith))
  have hxs : Complex.sqrt (s : ℂ) = (x : ℂ) := complexSqrt_ofReal_nonneg (zero_lt_one.trans hs).le
  have hρ : (1 - (rho p : ℂ)) ≠ 0 := by exact_mod_cast (one_sub_rho_pos p).ne'
  have ha : (rho p : ℂ) + (x : ℂ) ≠ 0 := by
    have hr : 0 < rho p + x := by linarith [(rho_mem_Ioo p).1]
    exact_mod_cast hr.ne'
  have hbound (t : ℝ) (ht : 0 < t) : |u t| ≤ M :=
    (hdecay t ht).trans (mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr (by linarith)))
  have htaylor := gapTransform_eq_finite_expansion hu M hbound
    (show 1 < ((x : ℂ) ^ 2).re by simpa only [hsx, ofReal_re])
    ha hρ 1 (hEq x hx)
  have hx1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx.ne'
  unfold initialGapContinuation
  rw [hxs, continuedElementaryTransform_eq p hx1, continuedGapRemainder_eq u le_rfl ha]
  rw [← hsx]
  simpa using htaylor.symm

/-- The first continuation agrees with the gap transform throughout its
initial open half-plane. -/
theorem initialGapContinuation_eqOn (p : Parameters) {u : ℝ → ℝ}
    (humeas : Measurable u) (hu : ContinuousOn u (Ici 0)) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, |u t| ≤ M * Real.exp (-t))
    (hEq : SatisfiesGapEquation p u) :
    EqOn (initialGapContinuation p u) (gapTransform u 1) {s | 0 < s.re} := by
  let U := {s : ℂ | 0 < s.re}
  have h₀ : (2 : ℂ) ∈ U := by change 0 < (2 : ℂ).re; norm_num
  have hsub : U ⊆ slitHalfPlane 1 := by
    intro s hs
    exact ⟨by change (-1 : ℝ) < s.re; linarith [show 0 < s.re from hs], Or.inl hs⟩
  have hF := (analyticOnNhd_initialGapContinuation p hu hM hdecay).mono hsub
  have hG : AnalyticOnNhd ℂ (gapTransform u 1) U := by
    simpa [U] using analyticOnNhd_gapTransform humeas hM hdecay 1
  have hU : IsPreconnected U :=
    ((convex_Ioi (0 : ℝ)).linear_preimage reCLM.toLinearMap).isPreconnected
  exact eqOn_of_analyticOnNhd_of_eq_real_tail hF hG hU (a := 2) (by simp)
    (fun _ ht ↦ initialGapContinuation_eq_real p humeas hM hdecay hEq
      ((by norm_num : (1 : ℝ) < 2).trans ht))

end AmericanPut
