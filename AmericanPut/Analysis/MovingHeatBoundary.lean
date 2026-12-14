import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness for the heat equation to the right of a moving boundary

A barrier growing faster than the solution reduces the unbounded spatial
domain to a compact one. At a terminal maximum in the compact domain,
the sign of the time derivative follows from the left limit.
-/

namespace AmericanPut.Analysis

open Filter Set
open scoped Topology

private theorem deriv_deriv_nonpos_of_localMax {f : ℝ → ℝ} {x : ℝ}
    (h : IsLocalMax f x) (hd : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hh
  have hpos := deriv_pos_right_of_sign_deriv
    (nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_pos hh h.deriv_eq_zero))
  have hnear : ∀ᶠ y in 𝓝[>] x, f y ≤ f x := nhdsWithin_le_nhds h
  obtain ⟨b, hxb, hb⟩ := (nhdsGT_basis x).eventually_iff.mp (hpos.and hnear)
  let y := (x + b) / 2
  have hxy : x < y := by dsimp [y]; linarith
  have hyb : y < b := by dsimp [y]; linarith
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope f hxy
    (fun s hs ↦ by
      rcases hs.1.eq_or_lt with rfl | hs'
      · exact hd.continuousWithinAt
      · exact (differentiableAt_of_deriv_ne_zero
          (hb ⟨hs', hs.2.trans_lt hyb⟩).1.ne').continuousAt.continuousWithinAt)
    (fun s hs ↦ (differentiableAt_of_deriv_ne_zero
      (hb ⟨hs.1, hs.2.trans hyb⟩).1.ne').differentiableWithinAt)
  have hc' := (hb ⟨hc.1, hc.2.trans hyb⟩).1
  have hy' := (hb ⟨hxy, hyb⟩).2
  rw [hderiv] at hc'
  exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy') (sub_nonneg.mpr hxy.le)).not_gt hc'

/-- Closed spatial region to the right of a moving boundary, at nonnegative times. -/
def movingHeatDomain (a : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ a z.1 ≤ z.2}

private def heatSlab (a : ℝ → ℝ) (T R : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc 0 T ∧ z.2 ∈ Icc (a z.1) R}

private theorem isCompact_heatSlab {a : ℝ → ℝ} {T R : ℝ}
    (ha : ContinuousOn a (Ici 0)) (ha₀ : ∀ t ≥ 0, 0 ≤ a t) :
    IsCompact (heatSlab a T R) := by
  let S := Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) R
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hmax : Continuous (fun z : ℝ × ℝ ↦ max z.1 0) :=
    continuous_fst.max continuous_const
  have hleft : Continuous (fun z : ℝ × ℝ ↦ a (max z.1 0)) :=
    continuousOn_univ.mp (ha.comp hmax.continuousOn fun z _ ↦ mem_Ici.mpr (le_max_right z.1 0))
  have he : heatSlab a T R = S ∩ {z | a (max z.1 0) ≤ z.2} := by
    ext z
    constructor
    · intro hz
      refine ⟨⟨hz.1, (ha₀ z.1 hz.1.1).trans hz.2.1, hz.2.2⟩, ?_⟩
      simpa only [mem_ofPred, max_eq_left hz.1.1] using hz.2.1
    · intro hz
      refine ⟨hz.1.1, ?_, hz.1.2.2⟩
      simpa only [mem_ofPred, max_eq_left hz.1.1.1] using hz.2
  rw [he]
  exact hS.inter_right (isClosed_le hleft continuous_snd)

/-- A strict subsolution attains its upper bound on the initial line or on
a spatial boundary. -/
private theorem heatSlab_nonpos {a : ℝ → ℝ} {u : ℝ × ℝ → ℝ} {T R : ℝ}
    (ha : ContinuousOn a (Ici 0)) (ha₀ : ∀ t ≥ 0, 0 ≤ a t)
    (hu : ContinuousOn u (heatSlab a T R))
    (htime : ∀ x ∈ Icc (a 0) R, u (0, x) ≤ 0)
    (hleft : ∀ t ∈ Icc 0 T, a t ≤ R → u (t, a t) ≤ 0)
    (hright : ∀ t ∈ Icc 0 T, a t ≤ R → u (t, R) ≤ 0)
    (hsub : ∀ (t x : ℝ), 0 < t → t ≤ T → a t < x → x < R →
      DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
      deriv (fun s ↦ u (s, x)) t < deriv (deriv (fun y ↦ u (t, y))) x)
    {z : ℝ × ℝ} (hz : z ∈ heatSlab a T R) : u z ≤ 0 := by
  by_contra! hz'
  obtain ⟨⟨t, x⟩, hm, hmax⟩ := (isCompact_heatSlab (T := T) (R := R) ha ha₀).exists_isMaxOn
    ⟨z, hz⟩ hu
  have hpos : 0 < u (t, x) := lt_of_lt_of_le hz' (hmax hz)
  obtain ⟨⟨ht₀, htT⟩, hx₀, hxR⟩ := hm
  have ht : 0 < t := lt_of_le_of_ne ht₀ fun he ↦ by
    subst t
    exact (htime x ⟨hx₀, hxR⟩).not_gt hpos
  have hx : a t < x := lt_of_le_of_ne hx₀ fun he ↦ by
    rw [← he] at hpos
    exact (hleft t ⟨ht₀, htT⟩ (hx₀.trans hxR)).not_gt hpos
  have hx' : x < R := lt_of_le_of_ne hxR fun he ↦ by
    rw [he] at hpos
    exact (hright t ⟨ht₀, htT⟩ (hx₀.trans hxR)).not_gt hpos
  obtain ⟨hdt, hstrict⟩ := hsub t x ht htT hx hx'
  have hspace : ContinuousAt (fun y ↦ u (t, y)) x := by
    refine ((hu _ ⟨⟨ht₀, htT⟩, hx₀, hxR⟩).comp
      (continuous_const.prodMk continuous_id).continuousWithinAt
      (s := Ioo (a t) R) ?_).continuousAt (Ioo_mem_nhds hx hx')
    exact fun _ hy ↦ ⟨⟨ht₀, htT⟩, hy.1.le, hy.2.le⟩
  have hmax_x : IsLocalMax (fun y ↦ u (t, y)) x := by
    filter_upwards [Ioo_mem_nhds hx hx'] with y hy
    exact hmax (show (t, y) ∈ heatSlab a T R from ⟨⟨ht₀, htT⟩, hy.1.le, hy.2.le⟩)
  have hx'' := deriv_deriv_nonpos_of_localMax hmax_x hspace
  have ha_left : ∀ᶠ s in 𝓝[<] t, a s < x := by
    have hh := (ha t ht₀).continuousAt (Ici_mem_nhds ht)
    exact nhdsWithin_le_nhds (hh.eventually_lt continuousAt_const hx)
  have ht' : 0 ≤ deriv (fun s ↦ u (s, x)) t := by
    refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hdt.hasDerivAt).1 ?_
    filter_upwards [self_mem_nhdsWithin (s := Iio t), ha_left,
      nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s hs hax hs₀
    have hu' := hmax (show (s, x) ∈ heatSlab a T R from
      ⟨⟨hs₀.le, hs.le.trans htT⟩, hax.le, hxR⟩)
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hu') (sub_nonpos.mpr hs.le)
  exact (hstrict.trans_le hx'').not_ge ht'

private noncomputable def heatBarrier (t x : ℝ) : ℝ := Real.exp (2 * x + 5 * t)

private theorem hasDerivAt_heatBarrier_time (t x : ℝ) :
    HasDerivAt (fun s ↦ heatBarrier s x) (5 * heatBarrier t x) t := by
  have h : HasDerivAt (fun s : ℝ ↦ 2 * x + 5 * s) 5 t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul 5).const_add (2 * x)
  simpa only [heatBarrier, mul_comm (Real.exp _) 5] using h.exp

private theorem hasDerivAt_heatBarrier_space (t x : ℝ) :
    HasDerivAt (fun y ↦ heatBarrier t y) (2 * heatBarrier t x) x := by
  have h : HasDerivAt (fun y : ℝ ↦ 2 * y + 5 * t) 2 x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul 2).add_const (5 * t)
  simpa only [heatBarrier, mul_comm (Real.exp _) 2] using h.exp

private theorem hasDerivAt_heatBarrier_space_second (t x : ℝ) :
    HasDerivAt (deriv (fun y ↦ heatBarrier t y)) (4 * heatBarrier t x) x := by
  have he : deriv (fun y ↦ heatBarrier t y) = fun y ↦ 2 * heatBarrier t y :=
    funext fun y ↦ (hasDerivAt_heatBarrier_space t y).deriv
  rw [he]
  convert (hasDerivAt_heatBarrier_space t x).const_mul 2 using 1
  ring

/-- The maximum principle on the right of a moving boundary. An upper
bound by an exponential on each time slab controls the spatial end. -/
theorem heat_nonpos_of_moving_boundary_until {a : ℝ → ℝ} {u : ℝ × ℝ → ℝ} {T : ℝ}
    (ha : ContinuousOn a (Ici 0)) (ha₀ : ∀ t ≥ 0, 0 ≤ a t)
    (hu : ContinuousOn u (movingHeatDomain a))
    (htime : ∀ x ≥ a 0, u (0, x) ≤ 0)
    (hboundary : ∀ t ∈ Icc 0 T, u (t, a t) ≤ 0)
    (hgrowth : ∀ T ≥ 0, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x ≥ a t, u (t, x) ≤ C * Real.exp x)
    (hheat : ∀ t > 0, ∀ x > a t, ∃ A B : ℝ,
      HasDerivAt (fun s ↦ u (s, x)) B t ∧
      HasDerivAt (fun y ↦ u (t, y)) A x ∧
      HasDerivAt (deriv (fun y ↦ u (t, y))) B x)
    {t x : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hx : a t ≤ x) : u (t, x) ≤ 0 := by
  by_contra! hpos
  let ε := u (t, x) / (2 * heatBarrier t x)
  have hbar (s y : ℝ) : 0 < heatBarrier s y := Real.exp_pos _
  have hε : 0 < ε := div_pos hpos (mul_pos (by norm_num) (hbar t x))
  have hεeq : ε * heatBarrier t x = u (t, x) / 2 := by
    dsimp [ε]
    field_simp [(hbar t x).ne']
  obtain ⟨C, hC⟩ := hgrowth t ht
  obtain ⟨R, hR⟩ := exists_gt (max x (C / ε))
  have hxR := (le_max_left x (C / ε)).trans_lt hR
  have hCR := (le_max_right x (C / ε)).trans_lt hR
  let v : ℝ × ℝ → ℝ := fun z ↦ u z - ε * heatBarrier z.1 z.2
  have hv : ContinuousOn v (heatSlab a t R) := by
    have hp : Continuous (fun z : ℝ × ℝ ↦ ε * heatBarrier z.1 z.2) := by
      unfold heatBarrier
      fun_prop
    have hsub : heatSlab a t R ⊆ movingHeatDomain a :=
      fun _ hz ↦ ⟨hz.1.1, hz.2.1⟩
    exact (hu.mono hsub).sub hp.continuousOn
  have hbound s y (h : u (s, y) ≤ 0) : v (s, y) ≤ 0 :=
    sub_nonpos.mpr (h.trans (mul_pos hε (hbar s y)).le)
  have hright s (hs : s ∈ Icc 0 t) (hsR : a s ≤ R) : v (s, R) ≤ 0 := by
    apply sub_nonpos.mpr
    refine (hC s hs R hsR).trans ?_
    have he : C ≤ ε * Real.exp (R + 5 * s) := by
      have hh := (div_lt_iff₀ hε).mp hCR
      apply hh.le.trans
      rw [mul_comm R ε]
      apply mul_le_mul_of_nonneg_left _ hε.le
      linarith [Real.add_one_le_exp (R + 5 * s), hs.1]
    have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos R).le
    simpa only [mul_assoc, ← Real.exp_add, heatBarrier, show R + 5 * s + R = 2 * R + 5 * s by ring]
      using hh
  have hsub s y (hs : 0 < s) (_ : s ≤ t) (hy : a s < y) (_ : y < R) :
      DifferentiableAt ℝ (fun r ↦ v (r, y)) s ∧
      deriv (fun r ↦ v (r, y)) s < deriv (deriv (fun r ↦ v (s, r))) y := by
    obtain ⟨A, B, hB, _, hBB⟩ := hheat s hs y hy
    have hvt : HasDerivAt (fun r ↦ v (r, y)) (B - ε * (5 * heatBarrier s y)) s :=
      hB.sub ((hasDerivAt_heatBarrier_time s y).const_mul ε)
    have he : deriv (fun r ↦ v (s, r)) =ᶠ[𝓝 y]
        fun r ↦ deriv (fun q ↦ u (s, q)) r - ε * deriv (fun q ↦ heatBarrier s q) r := by
      filter_upwards [Ioi_mem_nhds hy] with r hr
      obtain ⟨_, _, _, hux, _⟩ := hheat s hs r hr
      exact (hux.sub ((hasDerivAt_heatBarrier_space s r).const_mul ε)).deriv.trans
        (by rw [hux.deriv, (hasDerivAt_heatBarrier_space s r).deriv])
    have hvxx := he.hasDerivAt_iff.mpr
      (hBB.sub ((hasDerivAt_heatBarrier_space_second s y).const_mul ε))
    refine ⟨hvt.differentiableAt, ?_⟩
    rw [hvxx.deriv, hvt.deriv]
    nlinarith [mul_pos hε (hbar s y)]
  have h := heatSlab_nonpos ha ha₀ hv (fun y hy ↦ hbound 0 y (htime y hy.1))
    (fun s hs _ ↦ hbound s (a s) (hboundary s ⟨hs.1, hs.2.trans htT⟩)) hright hsub
    (z := (t, x)) ⟨⟨ht, le_rfl⟩, hx, hxR.le⟩
  change u (t, x) - ε * heatBarrier t x ≤ 0 at h
  rw [hεeq] at h
  linarith

/-- The maximum principle with nonpositive lateral data at all
nonnegative times. -/
theorem heat_nonpos_of_moving_boundary {a : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (ha : ContinuousOn a (Ici 0)) (ha₀ : ∀ t ≥ 0, 0 ≤ a t)
    (hu : ContinuousOn u (movingHeatDomain a))
    (htime : ∀ x ≥ a 0, u (0, x) ≤ 0)
    (hboundary : ∀ t ≥ 0, u (t, a t) ≤ 0)
    (hgrowth : ∀ T ≥ 0, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x ≥ a t, u (t, x) ≤ C * Real.exp x)
    (hheat : ∀ t > 0, ∀ x > a t, ∃ A B : ℝ,
      HasDerivAt (fun s ↦ u (s, x)) B t ∧
      HasDerivAt (fun y ↦ u (t, y)) A x ∧
      HasDerivAt (deriv (fun y ↦ u (t, y))) B x)
    {t x : ℝ} (ht : 0 ≤ t) (hx : a t ≤ x) : u (t, x) ≤ 0 :=
  heat_nonpos_of_moving_boundary_until ha ha₀ hu htime
    (fun s hs ↦ hboundary s hs.1) hgrowth hheat ht le_rfl hx

/-- Zero initial and boundary data determine the zero solution on the
right of a continuous moving boundary. -/
theorem heat_eq_zero_of_moving_boundary {a : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (ha : ContinuousOn a (Ici 0)) (ha₀ : ∀ t ≥ 0, 0 ≤ a t)
    (hu : ContinuousOn u (movingHeatDomain a))
    (htime : ∀ x ≥ a 0, u (0, x) = 0)
    (hboundary : ∀ t ≥ 0, u (t, a t) = 0)
    (hgrowth : ∀ T ≥ 0, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x ≥ a t, |u (t, x)| ≤ C * Real.exp x)
    (hheat : ∀ t > 0, ∀ x > a t, ∃ A B : ℝ,
      HasDerivAt (fun s ↦ u (s, x)) B t ∧
      HasDerivAt (fun y ↦ u (t, y)) A x ∧
      HasDerivAt (deriv (fun y ↦ u (t, y))) B x)
    {t x : ℝ} (ht : 0 ≤ t) (hx : a t ≤ x) : u (t, x) = 0 := by
  apply le_antisymm
  · refine heat_nonpos_of_moving_boundary ha ha₀ hu
      (fun x hx ↦ (htime x hx).le) (fun s hs ↦ (hboundary s hs).le) ?_ hheat ht hx
    intro T hT
    obtain ⟨C, hC⟩ := hgrowth T hT
    exact ⟨C, fun s hs y hy ↦ (le_abs_self _).trans (hC s hs y hy)⟩
  · apply neg_nonpos.mp
    refine heat_nonpos_of_moving_boundary (u := -u) ha ha₀ hu.neg ?_ ?_ ?_ ?_ ht hx
    · exact fun x hx ↦ by simp [htime x hx]
    · exact fun s hs ↦ by simp [hboundary s hs]
    · intro T hT
      obtain ⟨C, hC⟩ := hgrowth T hT
      exact ⟨C, fun s hs y hy ↦ (neg_le_abs _).trans (hC s hs y hy)⟩
    · intro s hs y hy
      obtain ⟨A, B, hB, hA, hBB⟩ := hheat s hs y hy
      refine ⟨-A, -B, hB.neg, hA.neg, ?_⟩
      have he : deriv (fun r ↦ (-u) (s, r)) = fun r ↦ -deriv (fun q ↦ u (s, q)) r := by
        funext r
        exact deriv.neg
      rw [he]
      exact hBB.neg

end AmericanPut.Analysis
