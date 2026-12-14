import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! # One-dimensional calculus for the weak pricing equation -/

namespace AmericanPut.Stochastic

open MeasureTheory Set
open scoped Interval

/-- A single exceptional point does not change the fundamental theorem of calculus
when the function is continuous and its derivative is interval integrable. -/
theorem integral_deriv_of_differentiable_off_point {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ≠ c → DifferentiableAt ℝ f x)
    (hint : IntervalIntegrable (deriv f) volume a b) :
    ∫ x in a..b, deriv f x = f b - f a := by
  by_cases hc : c ∈ Icc a b
  · have hsub₁ : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2
    have hsub₂ : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1
    have hi₁ : IntervalIntegrable (deriv f) volume a c :=
      hint.mono_set (by simpa only [uIcc_of_le hc.1, uIcc_of_le hab] using hsub₁)
    have hi₂ : IntervalIntegrable (deriv f) volume c b :=
      hint.mono_set (by simpa only [uIcc_of_le hc.2, uIcc_of_le hab] using hsub₂)
    have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.1 (hcont.mono hsub₁)
      (fun x hx ↦ (hd x ⟨hx.1, hx.2.trans_le hc.2⟩ hx.2.ne).hasDerivAt) hi₁
    have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.2 (hcont.mono hsub₂)
      (fun x hx ↦ (hd x ⟨hc.1.trans_lt hx.1, hx.2⟩ hx.1.ne').hasDerivAt) hi₂
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, h₁, h₂]
    ring
  · apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont _ hint
    intro x hx
    exact (hd x hx fun h ↦ hc (h ▸ Ioo_subset_Icc_self hx)).hasDerivAt

/-- Integrability of the derivative fills a single point of possible
nondifferentiability in a continuous slice. -/
theorem absolutelyContinuousOnInterval_of_differentiable_off_point
    {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ≠ c → DifferentiableAt ℝ f x)
    (hint : IntervalIntegrable (deriv f) volume a b) :
    AbsolutelyContinuousOnInterval f a b := by
  have hprim := hint.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ f a) a b :=
    (LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval
  apply (hconst.add hprim).congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
  have hintx : IntervalIntegrable (deriv f) volume a x :=
    hint.mono_set (by simpa only [uIcc_of_le hx.1, uIcc_of_le hab] using hsub)
  have heq := integral_deriv_of_differentiable_off_point (c := c) hx.1 (hcont.mono hsub)
    (fun y hy ↦ hd y ⟨hy.1, hy.2.trans_le hx.2⟩) hintx
  change f a + (∫ t in a..x, deriv f t) = f x
  rw [heq]
  ring

/-- A continuous monotone slice with at most one exceptional point is
absolutely continuous. -/
theorem absolutelyContinuousOnInterval_of_monotoneOn_of_differentiable_off_point
    {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hmono : MonotoneOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ≠ c → DifferentiableAt ℝ f x) :
    AbsolutelyContinuousOnInterval f a b := by
  have hint : IntervalIntegrable (deriv f) volume a b :=
    (show MonotoneOn f (uIcc a b) by simpa [uIcc_of_le hab] using hmono).intervalIntegrable_deriv
  exact absolutelyContinuousOnInterval_of_differentiable_off_point hab hcont hd hint

/-- A monotone slice that is differentiable once it leaves its initial value is
absolutely continuous. Its contact times form an initial interval. -/
theorem absolutelyContinuousOnInterval_of_monotoneOn_of_initial_plateau
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hmono : MonotoneOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, f a < f x → DifferentiableAt ℝ f x) :
    AbsolutelyContinuousOnInterval f a b := by
  let contact := Icc a b ∩ {x | f x = f a}
  have hclosed : IsClosed contact := hcont.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := f a))
  have hcontactA : a ∈ contact := ⟨⟨le_rfl, hab⟩, rfl⟩
  have hcontactB : BddAbove contact := ⟨b, fun _ hx ↦ hx.1.2⟩
  let c := sSup contact
  have hc : c ∈ contact := hclosed.csSup_mem ⟨a, hcontactA⟩ hcontactB
  have hf' (x : ℝ) (hx : x ∈ Ioo a b) (hne : x ≠ c) : DifferentiableAt ℝ f x := by
    rcases lt_or_gt_of_ne hne with hxc | hcx
    · have heq : f =ᶠ[nhds x] fun _ ↦ f a := by
        filter_upwards [Ioo_mem_nhds hx.1 hxc] with y hy
        have hy' : y ∈ Icc a b := ⟨hy.1.le, hy.2.le.trans hc.1.2⟩
        exact le_antisymm ((hmono hy' hc.1 hy.2.le).trans_eq hc.2)
          (hmono ⟨le_rfl, hab⟩ hy' hy.1.le)
      have hconst : DifferentiableAt ℝ (fun _ : ℝ ↦ f a) x := differentiableAt_const _
      exact hconst.congr_of_eventuallyEq heq
    · have hfx := hmono ⟨le_rfl, hab⟩ (Ioo_subset_Icc_self hx) hx.1.le
      exact hd x hx (lt_of_le_of_ne hfx fun heq ↦
        hcx.not_ge (le_csSup hcontactB ⟨Ioo_subset_Icc_self hx, heq.symm⟩))
  exact absolutelyContinuousOnInterval_of_monotoneOn_of_differentiable_off_point hab hcont hmono hf'

/-- The first spatial derivative transfers to a test function that vanishes at
the endpoints of the integration interval. -/
theorem integral_deriv_mul_of_zero_endpoints {f φ : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hφ : AbsolutelyContinuousOnInterval φ a b) (hφa : φ a = 0) (hφb : φ b = 0) :
    (∫ x in a..b, deriv f x * φ x) = -(∫ x in a..b, f x * deriv φ x) := by
  have he := hf.integral_mul_deriv_eq_deriv_mul hφ
  rw [hφa, hφb, mul_zero, mul_zero, sub_self, zero_sub] at he
  linarith

/-- Both spatial derivatives transfer to a test whose value and derivative
vanish at the endpoints. -/
theorem integral_secondDeriv_mul_of_zero_endpoints {f φ : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hdf : AbsolutelyContinuousOnInterval (deriv f) a b)
    (hφ : AbsolutelyContinuousOnInterval φ a b)
    (hdφ : AbsolutelyContinuousOnInterval (deriv φ) a b)
    (hφa : φ a = 0) (hφb : φ b = 0) (hdφa : deriv φ a = 0) (hdφb : deriv φ b = 0) :
    (∫ x in a..b, deriv (deriv f) x * φ x) = ∫ x in a..b, f x * deriv (deriv φ) x := by
  rw [integral_deriv_mul_of_zero_endpoints hdf hφ hφa hφb,
    integral_deriv_mul_of_zero_endpoints hf hdφ hdφa hdφb, neg_neg]

end AmericanPut.Stochastic
