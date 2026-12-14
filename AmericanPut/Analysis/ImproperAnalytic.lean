import AmericanPut.Analysis.SegmentConvolution
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Holomorphic parameter integrals on the half-line

A compact-uniform integrable majorant makes the truncations converge
locally uniformly. This separates holomorphy from differentiation bounds.
-/

namespace AmericanPut

open Filter MeasureTheory Set

theorem analyticOnNhd_integral_Ioi_of_local_bound {U : Set ℂ} {F : ℂ → ℝ → ℂ}
    (hU : IsOpen U)
    (hcont : ContinuousOn (Function.uncurry F) (U ×ˢ Ici (0 : ℝ)))
    (han : ∀ t ≥ 0, AnalyticOnNhd ℂ (fun z ↦ F z t) U)
    (hbound : ∀ K ⊆ U, IsCompact K →
      ∃ g : ℝ → ℝ, IntegrableOn g (Ioi (0 : ℝ)) ∧
        ∀ z ∈ K, ∀ t > 0, ‖F z t‖ ≤ g t) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ t in Ioi (0 : ℝ), F z t) U := by
  let trunc := fun (b : ℝ) (z : ℂ) ↦ ∫ t in (0 : ℝ)..b, F z t
  have htrunc : ∀ᶠ b : ℝ in atTop, DifferentiableOn ℂ (trunc b) U := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    have hsub : uIcc (0 : ℝ) b ⊆ Ici 0 := by
      rw [uIcc_of_le hb]
      exact Icc_subset_Ici_self
    exact (analyticOnNhd_intervalIntegral hU (hcont.mono (prod_mono_right hsub))
      (fun t ht z hz ↦ han t (hsub ht) z hz)).differentiableOn
  have hlim : TendstoLocallyUniformlyOn trunc (fun z ↦ ∫ t in Ioi (0 : ℝ), F z t) atTop U := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2
    intro K hKU hK
    obtain ⟨g, hg, hnorm⟩ := hbound K hKU hK
    have htend : Tendsto (fun b : ℝ ↦ ∫ t in Ioi b, g t) atTop (nhds 0) :=
      tendsto_integral_Ioi_zero (μ := volume) (f := g) tendsto_id
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    have hlt := (tendsto_order.1 htend).2 ε hε
    filter_upwards [eventually_ge_atTop (0 : ℝ), hlt] with b hb htail z hz
    have hzU := hKU hz
    have hMeas : AEStronglyMeasurable (F z) (volume.restrict (Ioi (0 : ℝ))) :=
      ((hcont.uncurry_left z hzU).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    have hF : IntegrableOn (F z) (Ioi (0 : ℝ)) := by
      apply hg.mono' hMeas
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hnorm z hz t ht
    have hsub : Ioi b ⊆ Ioi 0 := Ioi_subset_Ioi hb
    have hsplit := intervalIntegral.integral_interval_add_Ioi hF (hF.mono_set hsub)
    have hle : ‖∫ t in Ioi b, F z t‖ ≤ ∫ t in Ioi b, g t := by
      apply norm_integral_le_of_norm_le (hg.mono_set hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hnorm z hz t (hsub ht)
    rw [dist_eq_norm]
    change ‖(∫ t in Ioi (0 : ℝ), F z t) - (∫ t in (0 : ℝ)..b, F z t)‖ < ε
    rw [← hsplit, add_sub_cancel_left]
    exact hle.trans_lt htail
  exact (hlim.differentiableOn htrunc hU).analyticOnNhd hU

end AmericanPut
