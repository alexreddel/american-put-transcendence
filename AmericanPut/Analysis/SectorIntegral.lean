import AmericanPut.Analysis.SegmentConvolution
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Banach-valued holomorphy of segment integrals with endpoint singularities

The joint continuity and holomorphy assumptions are imposed on the open
unit interval. A compact-uniform integrable majorant controls the excluded
endpoints.
-/

namespace AmericanPut.Analysis

open Filter MeasureTheory Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private noncomputable def trim (n : ℕ) : ℝ := (1 : ℝ) / (n + 3)

private theorem trim_pos (n : ℕ) : 0 < trim n := by
  unfold trim
  positivity

private theorem trim_le_half (n : ℕ) : trim n ≤ 1 / 2 := by
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem antitone_trim : Antitone trim := by
  intro n m h
  unfold trim
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add_left (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ)) _

private theorem tendsto_trim : Tendsto trim atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 2)
  convert h using 1
  funext n
  norm_num [trim, Function.comp_def, Nat.cast_add, add_assoc]

private theorem iUnion_trimmed :
    ⋃ n : ℕ, Ioc (trim n) (1 - trim n) = Ioo (0 : ℝ) 1 := by
  ext t
  constructor
  · rintro ⟨_, ⟨⟨n, rfl⟩, hn⟩⟩
    exact ⟨(trim_pos n).trans hn.1, hn.2.trans_lt (by linarith [trim_pos n])⟩
  · intro ht
    have hε : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
    obtain ⟨n, hn⟩ := ((tendsto_order.1 tendsto_trim).2 _ hε).exists
    exact mem_iUnion.mpr ⟨n, hn.trans_le (min_le_left _ _),
      by linarith [hn.trans_le (min_le_right t (1 - t))]⟩

/-- An integrable majorant on each compact parameter set permits
holomorphic integration over the open unit interval. -/
theorem analyticOnNhd_integral_unit_of_local_bound {U : Set ℂ} {F : ℂ → ℝ → E}
    (hU : IsOpen U)
    (hcont : ContinuousOn (Function.uncurry F) (U ×ˢ Ioo (0 : ℝ) 1))
    (han : ∀ t ∈ Ioo (0 : ℝ) 1, AnalyticOnNhd ℂ (fun z ↦ F z t) U)
    (hbound : ∀ K ⊆ U, IsCompact K →
      ∃ g : ℝ → ℝ, IntegrableOn g (Ioo (0 : ℝ) 1) ∧
        ∀ z ∈ K, ∀ t ∈ Ioo (0 : ℝ) 1, ‖F z t‖ ≤ g t) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ t in Ioo (0 : ℝ) 1, F z t) U := by
  let s : ℕ → Set ℝ := fun n ↦ Ioc (trim n) (1 - trim n)
  have hsub (n : ℕ) : uIcc (trim n) (1 - trim n) ⊆ Ioo (0 : ℝ) 1 := by
    rw [uIcc_of_le (by linarith [trim_le_half n])]
    exact fun _ ht ↦ ⟨(trim_pos n).trans_le ht.1, ht.2.trans_lt (by linarith [trim_pos n])⟩
  have hmono : Monotone s := by
    intro n m h
    exact Ioc_subset_Ioc (antitone_trim h) (sub_le_sub_left (antitone_trim h) _)
  have hsub' (n : ℕ) : s n ⊆ Ioo 0 1 := by
    change Ioc (trim n) (1 - trim n) ⊆ Ioo 0 1
    have hh := hsub n
    rw [uIcc_of_le (by linarith [trim_le_half n])] at hh
    exact Ioc_subset_Icc_self.trans hh
  let trunc := fun (n : ℕ) (z : ℂ) ↦ ∫ t in trim n..1 - trim n, F z t
  have htrunc (n : ℕ) : DifferentiableOn ℂ (trunc n) U :=
    (analyticOnNhd_intervalIntegral hU (hcont.mono (prod_mono_right (hsub n)))
      (fun t ht ↦ han t (hsub n ht))).differentiableOn
  have hlim : TendstoLocallyUniformlyOn trunc (fun z ↦ ∫ t in Ioo (0 : ℝ) 1, F z t) atTop U := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2
    intro K hKU hK
    obtain ⟨g, hg, hnorm⟩ := hbound K hKU hK
    have htend := tendsto_setIntegral_of_monotone
      (μ := volume) (f := g) (s := s) (fun _ ↦ measurableSet_Ioc) hmono
      (iUnion_trimmed ▸ hg)
    change Tendsto (fun n ↦ ∫ t in s n, g t) atTop (𝓝 (∫ t in ⋃ n, s n, g t)) at htend
    rw [show ⋃ n, s n = Ioo (0 : ℝ) 1 from iUnion_trimmed] at htend
    have hsdiff (n : ℕ) :
        (∫ t in Ioo (0 : ℝ) 1 \ s n, g t) =
          (∫ t in Ioo (0 : ℝ) 1, g t) - ∫ t in s n, g t :=
      setIntegral_sdiff (t := s n) measurableSet_Ioc hg (hsub' n)
    have htail : Tendsto (fun n ↦ ∫ t in Ioo (0 : ℝ) 1 \ s n, g t) atTop (𝓝 0) := by
      simp_rw [hsdiff]
      simpa only [sub_self] using (tendsto_const_nhds
        (x := ∫ t in Ioo (0 : ℝ) 1, g t) (f := (atTop : Filter ℕ))).sub htend
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    filter_upwards [(tendsto_order.1 htail).2 ε hε] with n hn z hz
    have hF : IntegrableOn (F z) (Ioo (0 : ℝ) 1) := by
      apply hg.mono' ((hcont.uncurry_left z (hKU hz)).aestronglyMeasurable measurableSet_Ioo)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hnorm z hz t ht
    have hle : ‖∫ t in Ioo (0 : ℝ) 1 \ s n, F z t‖ ≤ ∫ t in Ioo (0 : ℝ) 1 \ s n, g t := by
      apply norm_integral_le_of_norm_le (hg.mono_set sdiff_subset)
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.diff measurableSet_Ioc)] with t ht
      exact hnorm z hz t ht.1
    rw [dist_eq_norm]
    change ‖(∫ t in Ioo (0 : ℝ) 1, F z t) - (∫ t in trim n..1 - trim n, F z t)‖ < ε
    rw [intervalIntegral.integral_of_le (by linarith [trim_le_half n]),
      ← setIntegral_sdiff (t := s n) measurableSet_Ioc hF (hsub' n)]
    exact hle.trans_lt hn
  exact (hlim.differentiableOn (Eventually.of_forall htrunc) hU).analyticOnNhd hU

end AmericanPut.Analysis
