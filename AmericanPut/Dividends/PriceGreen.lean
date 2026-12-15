import AmericanPut.Analysis.FiniteCutTail
import AmericanPut.Analysis.HeatSourceLaplace
import AmericanPut.Analysis.LaplaceAnalytic
import AmericanPut.Analysis.NormalizationTransfer
import AmericanPut.Analysis.PriceStripLaplace
import AmericanPut.Dividends.InitialHeat
import AmericanPut.Dividends.MildHeatBalance
import AmericanPut.Dividends.SlitContinuation

/-! # The fixed-price resolvent in dividend heat coordinates

The half-line Green kernel vanishes to first order at the perpetual exercise
level. With an exponentially shrinking exercise strip this gives holomorphic
continuation and bounds up to the two banks of the first cut.
-/

namespace AmericanPut.Dividends

open Analysis Complex Filter MeasureTheory Set
open scoped ContDiff Topology

private theorem continuous_heatSourceWeight (p : Parameters) :
    Continuous (heatSourceWeight p) := by
  unfold heatSourceWeight
  fun_prop

private theorem exists_heatSourceWeight_bound (p : Parameters) (U : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ y ∈ Icc 0 U, ‖heatSourceWeight p y‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_heatSourceWeight p).continuousOn
  exact ⟨max 0 C, le_max_left _ _, fun y hy ↦ (hC y hy).trans (le_max_right _ _)⟩

private noncomputable def greenExerciseKernel (p : Parameters) (d : ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  (heatSourceWeight p y : ℂ) * priceDirichletGreen d y z

private theorem continuous_greenExerciseKernel (p : Parameters) (d : ℝ) :
    Continuous (Function.uncurry (greenExerciseKernel p d)) :=
  (Complex.continuous_ofReal.comp ((continuous_heatSourceWeight p).comp continuous_snd)).mul
    (continuous_priceDirichletGreen d)

private theorem analyticOnNhd_greenExerciseKernel (p : Parameters) (d y : ℝ) :
    AnalyticOnNhd ℂ (fun z ↦ greenExerciseKernel p d z y) univ :=
  analyticOnNhd_const.mul (analyticOnNhd_priceDirichletGreen d y)

private theorem norm_greenExerciseKernel_le (p : Parameters) {d U C R : ℝ}
    (hd : 0 ≤ d) (hC : 0 ≤ C) (hR : 0 ≤ R) {z : ℂ} (hz : -R ≤ z.re)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) U) (hω : ‖heatSourceWeight p y‖ ≤ C) :
    ‖greenExerciseKernel p d z y‖ ≤ (C * Real.exp (R * (d + U))) * y := by
  rw [greenExerciseKernel, norm_mul, Complex.norm_real]
  have hGreen := norm_priceDirichletGreen_le_exp hd hy.1 hR hz
  calc
    _ ≤ C * (min d y * Real.exp (R * (d + y))) :=
      mul_le_mul hω hGreen (norm_nonneg _) hC
    _ ≤ C * (y * Real.exp (R * (d + U))) := by
      refine mul_le_mul_of_nonneg_left ?_ hC
      exact mul_le_mul (min_le_right _ _) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [hy.2] : d + y ≤ d + U) hR))
        (Real.exp_pos _).le hy.1
    _ = _ := by ring

private noncomputable def greenInitialIntegrand (p : Parameters) (d : ℝ) (z : ℂ)
    (y : ℝ) : ℂ :=
  priceDirichletGreen d y z * (initialHeatProfile p y : ℂ)

private noncomputable def greenInitialTransform (p : Parameters) (d : ℝ) (z : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), greenInitialIntegrand p d z y

private theorem initialHeatBound_nonneg (p : Parameters) : 0 ≤ initialHeatBound p := by
  simpa only [neg_zero, Real.exp_zero, mul_one] using
    (initialHeatProfile_nonneg p 0).trans (initialHeatProfile_le p le_rfl)

private theorem norm_greenInitialIntegrand_le (p : Parameters) {d R : ℝ} (hd : 0 ≤ d)
    (hR : 0 ≤ R) {z : ℂ} (hz : -R ≤ z.re) {y : ℝ} (hy : 0 ≤ y) :
    ‖greenInitialIntegrand p d z y‖ ≤
      (d * initialHeatBound p * Real.exp (R * d)) * Real.exp (-(1 - R) * y) := by
  rw [greenInitialIntegrand, norm_mul, Complex.norm_real, Real.norm_of_nonneg (initialHeatProfile_nonneg p y)]
  have hGreen := (norm_priceDirichletGreen_le_exp hd hy hR hz).trans
    (mul_le_mul_of_nonneg_right (min_le_left d y) (Real.exp_pos _).le)
  calc
    _ ≤ (d * Real.exp (R * (d + y))) * (initialHeatBound p * Real.exp (-y)) :=
      mul_le_mul hGreen (initialHeatProfile_le p hy) (initialHeatProfile_nonneg p y) (by positivity)
    _ = _ := by
      rw [mul_add, Real.exp_add, show -(1 - R) * y = R * y + -y by ring, Real.exp_add]
      ring

private theorem analyticOnNhd_greenInitialTransform (p : Parameters) {d : ℝ} (hd : 0 ≤ d) :
    AnalyticOnNhd ℂ (greenInitialTransform p d) {z | -(1 / 2 : ℝ) < z.re} := by
  let V := {z : ℂ | -(1 / 2 : ℝ) < z.re}
  have hV : IsOpen V := isOpen_lt continuous_const continuous_re
  apply analyticOnNhd_integral_Ioi_of_local_bound (F := greenInitialIntegrand p d) hV
  · exact (continuous_priceDirichletGreen d).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_initialHeatProfile p).comp continuous_snd.continuousOn (fun _ hz ↦ hz.2)))
  · intro y _ z _
    exact (analyticOnNhd_priceDirichletGreen d y z (mem_univ _)).mul analyticAt_const
  · intro Q hQV _
    refine ⟨fun y ↦ (d * initialHeatBound p * Real.exp (d / 2)) * Real.exp (-(1 / 2 : ℝ) * y),
      (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0).const_mul _, ?_⟩
    intro z hz y hy
    simpa only [show (1 / 2 : ℝ) * d = d / 2 by ring, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      using norm_greenInitialIntegrand_le p hd (R := 1 / 2) (by norm_num) (le_of_lt (hQV hz)) hy.le

/-- The dividend-adjusted fixed-price resolvent in the square-root parameter. -/
noncomputable def priceGreenInRoot (p : Parameters) (u : ℝ → ℝ) (d : ℝ) (z : ℂ) : ℂ :=
  greenInitialTransform p d z - priceStripLaplace u (greenExerciseKernel p d) z

theorem analyticOnNhd_priceGreenInRoot (p : Parameters) {u : ℝ → ℝ} (hu : Continuous u)
    {d U M : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M) (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U)
    (hdecay : ∀ t > 0, u t ≤ M * Real.exp (-t)) :
    AnalyticOnNhd ℂ (priceGreenInRoot p u d)
      ({z | -(1 / 2 : ℝ) < z.re} ∩ {z | -1 < (z ^ 2).re}) := by
  obtain ⟨C, hC, hω⟩ := exists_heatSourceWeight_bound p U
  have hS := analyticOnNhd_priceStripLaplace hu (continuous_greenExerciseKernel p d)
    (analyticOnNhd_greenExerciseKernel p d) hM huU hdecay (by
      intro Q hQ
      obtain ⟨A, hA⟩ := hQ.exists_bound_of_continuousOn (f := id) continuousOn_id
      let R := max 0 A
      have hR : 0 ≤ R := le_max_left _ _
      refine ⟨C * Real.exp (R * (d + U)), mul_nonneg hC (Real.exp_pos _).le, fun z hz y hy ↦ ?_⟩
      have hnorm : ‖z‖ ≤ R := (hA z hz).trans (le_max_right _ _)
      have hre : -R ≤ z.re :=
        (neg_le_neg ((abs_re_le_norm z).trans hnorm)).trans (neg_abs_le _)
      exact norm_greenExerciseKernel_le p hd hC hR hre hy (hω y hy))
  exact ((analyticOnNhd_greenInitialTransform p hd).mono inter_subset_left).sub
    (hS.mono inter_subset_right)

/-- The analytic continuation off the real cut in the Laplace variable. -/
noncomputable def priceGreenContinuation (p : Parameters) (u : ℝ → ℝ) (d : ℝ) (s : ℂ) : ℂ :=
  priceGreenInRoot p u d (Complex.sqrt s)

/-- The upper and lower banks in unrotated coordinates. -/
noncomputable def priceGreenBank (p : Parameters) (u : ℝ → ℝ) (d : ℝ) (upper : Bool)
    (s : ℂ) : ℂ := priceGreenInRoot p u d (bankSqrt upper s)

theorem analyticOnNhd_priceGreenContinuation (p : Parameters) {u : ℝ → ℝ} (hu : Continuous u)
    {d U M : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M) (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U)
    (hdecay : ∀ t > 0, u t ≤ M * Real.exp (-t)) :
    AnalyticOnNhd ℂ (priceGreenContinuation p u d) (slitHalfPlane 1) := by
  intro s hs
  have hroot : Complex.sqrt s ∈ ({z | -(1 / 2 : ℝ) < z.re} ∩ {z | -1 < (z ^ 2).re}) := by
    change -(1 / 2 : ℝ) < (Complex.sqrt s).re ∧ -1 < ((Complex.sqrt s) ^ 2).re
    exact ⟨by linarith [complexSqrt_re_pos hs.2], by rw [complexSqrt_sq]; exact hs.1⟩
  exact ((analyticOnNhd_priceGreenInRoot p hu hd hM huU hdecay) _ hroot).comp
    (analyticAt_complexSqrt hs.2)

private theorem norm_greenInitialTransform_le (p : Parameters) {d : ℝ} (hd : 0 ≤ d)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖greenInitialTransform p d z‖ ≤ d * initialHeatBound p := by
  have hi := (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul (d * initialHeatBound p)
  calc
    _ ≤ ∫ y in Ioi (0 : ℝ), (d * initialHeatBound p) * Real.exp (-1 * y) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with y hy
      simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one, sub_zero, neg_mul, one_mul]
        using norm_greenInitialIntegrand_le p hd (R := 0) le_rfl (by simpa only [neg_zero] using hz) hy.le
    _ = _ := by rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0)]; norm_num

private theorem integrableOn_initialProfile_mul (p : Parameters) {K : ℝ → ℂ}
    (hK : Continuous K) {B : ℝ} (hKb : ∀ y ≥ 0, ‖K y‖ ≤ B) :
    IntegrableOn (fun y ↦ K y * (initialHeatProfile p y : ℂ)) (Ioi 0) := by
  have hi := (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul
    (B * initialHeatBound p)
  apply hi.mono'
  · exact (hK.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_initialHeatProfile p).mono Ioi_subset_Ici_self))).aestronglyMeasurable
        measurableSet_Ioi
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with y hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (initialHeatProfile_nonneg p y)]
    exact (mul_le_mul (hKb y hy.le) (initialHeatProfile_le p hy.le)
      (initialHeatProfile_nonneg p y) ((norm_nonneg _).trans (hKb y hy.le))).trans_eq
        (by simp only [neg_mul, one_mul]; ring)

private theorem greenInitialTransform_sub (p : Parameters) {d : ℝ} (hd : 0 ≤ d)
    {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hz₀ : 0 ≤ z.re) (hw₀ : 0 ≤ w.re)
    (hsq : w ^ 2 = z ^ 2) :
    greenInitialTransform p d z - greenInitialTransform p d w =
      priceSpatialKernel d (z ^ 2) * (initialHeatTransform p z - initialHeatTransform p w) := by
  have hG (a : ℂ) (ha : 0 ≤ a.re) :
      IntegrableOn (greenInitialIntegrand p d a) (Ioi 0) := by
    have hcont : Continuous (fun y : ℝ ↦ priceDirichletGreen d y a) := by
      change Continuous ((fun w : ℂ × ℝ ↦ priceDirichletGreen d w.2 w.1) ∘ (fun y : ℝ ↦ (a, y)))
      exact (continuous_priceDirichletGreen d).comp (by fun_prop)
    exact integrableOn_initialProfile_mul p hcont (B := d)
      (fun y hy ↦ (norm_priceDirichletGreen_le hd hy ha).trans (min_le_left _ _))
  have hE (a : ℂ) (ha : 0 ≤ a.re) :=
    integrableOn_initialProfile_mul p (K := fun y ↦ exp (-a * (y : ℂ))) (by fun_prop) (B := 1) (by
      intro y hy
      rw [norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hy))
  change (∫ y in Ioi (0 : ℝ), greenInitialIntegrand p d z y) -
      (∫ y in Ioi (0 : ℝ), greenInitialIntegrand p d w y) =
    priceSpatialKernel d (z ^ 2) * ((∫ y in Ioi (0 : ℝ), exp (-z * (y : ℂ)) *
        (initialHeatProfile p y : ℂ)) -
      (∫ y in Ioi (0 : ℝ), exp (-w * (y : ℂ)) * (initialHeatProfile p y : ℂ)))
  rw [← integral_sub (hG z hz₀) (hG w hw₀), ← integral_sub (hE z hz₀) (hE w hw₀),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  dsimp only [greenInitialIntegrand]
  rw [← sub_mul, ← sub_mul, priceDirichletGreen_sub_of_sq_eq d y hz hw hsq, mul_assoc]

private noncomputable def heatStrip (p : Parameters) (u : ℝ → ℝ) (t : ℝ) : ℝ → ℝ :=
  (Ioc 0 (u t)).indicator (fun y ↦ Real.exp t * heatSourceWeight p y)

/-- The heat potential of the initial gap and the shrinking exercise strip,
with zero boundary value at the perpetual threshold. -/
noncomputable def dirichletPriceGap (p : Parameters) (u : ℝ → ℝ) (d t : ℝ) : ℝ :=
  let h := (Ioi (0 : ℝ)).indicator (initialHeatProfile p)
  (heatFlow t h d - heatFlow t h (-d)) -
    ((∫ v in Ioo (0 : ℝ) t, heatFlow (t - v) (heatStrip p u v) d) -
      (∫ v in Ioo (0 : ℝ) t, heatFlow (t - v) (heatStrip p u v) (-d)))

/-- A whole-line mild heat solution vanishing on the exercise half-line
agrees with the reflected Dirichlet potential on the continuation side. -/
theorem SatisfiesDividendMildHeat.eq_dirichletPriceGap
    {p : Parameters} {u : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (hmild : SatisfiesDividendMildHeat p u ((Ioi (0 : ℝ)).indicator (initialHeatProfile p)) H)
    (hzero : ∀ t > 0, ∀ y ≤ 0, H y t = 0) {d : ℝ} (hd : 0 ≤ d) :
    EqOn (H d) (dirichletPriceGap p u d) (Ioi 0) := by
  intro t ht
  have he := congrArg₂ (· - ·) (hmild.2 t ht d) (hmild.2 t ht (-d))
  rw [hzero t ht (-d) (neg_nonpos.mpr hd), sub_zero] at he
  unfold dirichletPriceGap heatStrip
  unfold dividendHeatStripSource at he
  linear_combination he

private theorem measurable_heatStrip (p : Parameters) {u : ℝ → ℝ} (hu : Continuous u) :
    Measurable (Function.uncurry (heatStrip p u)) := by
  have hS : MeasurableSet {a : ℝ × ℝ | 0 < a.2 ∧ a.2 ≤ u a.1} := by
    change MeasurableSet ({a : ℝ × ℝ | (0 : ℝ) < a.2} ∩ {a : ℝ × ℝ | a.2 ≤ (u ∘ Prod.fst) a})
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hu.measurable.comp measurable_fst))
  convert ((Real.continuous_exp.measurable.comp measurable_fst).mul
    ((continuous_heatSourceWeight p).measurable.comp measurable_snd)).indicator hS using 1
  ext a
  simp only [heatStrip, Function.uncurry, indicator, mem_Ioc, mem_ofPred_eq, Pi.mul_apply,
    Function.comp_apply]

private theorem integrable_heatStrip (p : Parameters) {u : ℝ → ℝ} {U C : ℝ}
    (hC : 0 ≤ C) (hω : ∀ y ∈ Icc (0 : ℝ) U, ‖heatSourceWeight p y‖ ≤ C)
    {t : ℝ} (ht : u t ∈ Icc (0 : ℝ) U) :
    Integrable (heatStrip p u t) := by
  have hi : IntegrableOn (fun _ : ℝ ↦ Real.exp t * C) (Icc 0 U) :=
    integrableOn_const (ne_of_lt measure_Icc_lt_top)
  apply (hi.integrable_indicator measurableSet_Icc).mono'
  · exact (((continuous_const.mul (continuous_heatSourceWeight p)).measurable).indicator
      measurableSet_Ioc).aestronglyMeasurable
  · filter_upwards with y
    by_cases hy : y ∈ Ioc 0 (u t)
    · have hyU : y ∈ Icc (0 : ℝ) U := ⟨hy.1.le, hy.2.trans ht.2⟩
      rw [heatStrip, indicator_of_mem hy, indicator_of_mem hyU, norm_mul, Real.norm_of_nonneg
        (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hω y hyU) (Real.exp_nonneg _)
    · rw [heatStrip, indicator_of_notMem hy, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) hC) y

private theorem integrableOn_weighted_heatStrip_mass (p : Parameters) {u : ℝ → ℝ}
    (hu : Continuous u) {U C : ℝ} (hU : 0 ≤ U) (hC : 0 ≤ C)
    (hω : ∀ y ∈ Icc (0 : ℝ) U, ‖heatSourceWeight p y‖ ≤ C)
    (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U) (hn : ∀ t y, 0 ≤ heatStrip p u t y)
    {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * ∫ y, heatStrip p u t y) (Ioi 0) := by
  have hi := (integrableOn_exp_mul_Ioi (show 1 - s < 0 by linarith) 0).const_mul (U * C)
  apply hi.mono'
  · exact ((by fun_prop : Measurable (fun t : ℝ ↦ Real.exp (-s * t))).mul
      (measurable_heatStrip p hu).stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have hIcc : IntegrableOn (fun _ : ℝ ↦ Real.exp t * C) (Icc 0 U) :=
      integrableOn_const (ne_of_lt measure_Icc_lt_top)
    have hpoint (y : ℝ) : heatStrip p u t y ≤
        (Icc 0 U).indicator (fun _ : ℝ ↦ Real.exp t * C) y := by
      by_cases hy : y ∈ Ioc 0 (u t)
      · have hyU : y ∈ Icc (0 : ℝ) U := ⟨hy.1.le, hy.2.trans (huU t ht).2⟩
        rw [heatStrip, indicator_of_mem hy, indicator_of_mem hyU]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hω y hyU)) (Real.exp_nonneg _)
      · rw [heatStrip, indicator_of_notMem hy]
        exact indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) hC) y
    have hb := integral_mono (integrable_heatStrip p hC hω (huU t ht))
      (hIcc.integrable_indicator measurableSet_Icc) hpoint
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le hU,
      sub_zero, smul_eq_mul] at hb
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (integral_nonneg (hn t)))]
    calc
      _ ≤ Real.exp (-s * t) * (U * (Real.exp t * C)) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
      _ = _ := by
        change _ = U * C * Real.exp ((1 - s) * t)
        rw [show (1 - s) * t = -s * t + t by ring, Real.exp_add]
        ring

private noncomputable def heatLineResolvent (s d y : ℝ) : ℝ :=
  Real.exp (-(Real.sqrt s * |d - y|)) / (2 * Real.sqrt s)

private theorem norm_heatLineResolvent_le {s : ℝ} (hs : 0 < s) (d y : ℝ) :
    ‖heatLineResolvent s d y‖ ≤ (2 * Real.sqrt s)⁻¹ := by
  rw [Real.norm_of_nonneg (by unfold heatLineResolvent; positivity), heatLineResolvent, ← one_div]
  exact (div_le_div_iff_of_pos_right (by positivity)).mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

private theorem priceDirichletGreen_real (d y a : ℝ) :
    ((priceDirichletGreen d y (a : ℂ)).re : ℂ) = priceDirichletGreen d y a := by
  have he : priceDirichletGreen d y (a : ℂ) =
      ((∫ v in |d - y|..d + y, Real.exp (-(a * v))) / 2 : ℝ) := by
    simp only [priceDirichletGreen, ofReal_div, ofReal_ofNat, ← ofReal_neg, ← ofReal_mul,
      ← ofReal_exp, intervalIntegral.integral_ofReal, neg_mul]
  rw [he, ofReal_re]

private theorem integral_heatLineResolvent_sub {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d)
    {g : ℝ → ℝ} (hgm : Measurable g) (hgi : Integrable g) (hg₀ : ∀ y < 0, g y = 0) :
    (∫ y, heatLineResolvent s d y * g y) - (∫ y, heatLineResolvent s (-d) y * g y) =
      ∫ y, (priceDirichletGreen d y (Real.sqrt s : ℂ)).re * g y := by
  have hki (d' : ℝ) : Integrable (fun y ↦ heatLineResolvent s d' y * g y) := by
    refine (hgi.norm.const_mul (2 * Real.sqrt s)⁻¹).mono'
      ((by unfold heatLineResolvent; fun_prop : Measurable (heatLineResolvent s d')).mul
        hgm).aestronglyMeasurable ?_
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_heatLineResolvent_le hs d' y) (norm_nonneg _)
  rw [← integral_sub (hki d) (hki (-d))]
  apply integral_congr_ae
  filter_upwards with y
  change _ - _ = (priceDirichletGreen d y (Real.sqrt s : ℂ)).re * g y
  rcases le_or_gt 0 y with hy | hy
  · rw [← sub_mul, priceDirichletGreen_eq _ _
      (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne')]
    simp only [heatLineResolvent, ← ofReal_neg, ← ofReal_mul, ← ofReal_exp,
      ← ofReal_sub, ← ofReal_ofNat, ← ofReal_div, ofReal_re,
      show -d - y = -(d + y) by ring, abs_neg, abs_of_nonneg (add_nonneg hd hy), sub_div, neg_mul]
  · simp [hg₀ y hy]

set_option maxHeartbeats 800000 in
/-- The Laplace transform of the Dirichlet heat potential is the Green
resolvent on the real Laplace ray. -/
theorem priceGreenContinuation_eq_laplace_dirichletPriceGap (p : Parameters) {u : ℝ → ℝ}
    (hu : Continuous u) {d U s : ℝ} (hd : 0 ≤ d) (hs : 1 < s)
    (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U)
    (hω : ∀ t y, y ∈ Ioc 0 (u t) → 0 ≤ heatSourceWeight p y) :
    priceGreenContinuation p u d (s : ℂ) =
      oneSidedLaplace (fun t ↦ (dirichletPriceGap p u d t : ℂ)) (s : ℂ) := by
  let h := (Ioi (0 : ℝ)).indicator (initialHeatProfile p)
  let g := heatStrip p u
  let k := heatLineResolvent s
  let B (t : ℝ) := (priceDirichletGreen d t (Real.sqrt s : ℂ)).re
  have hs₀ := zero_lt_one.trans hs
  have hU : 0 ≤ U := (huU 1 zero_lt_one).1.trans (huU 1 zero_lt_one).2
  obtain ⟨C, hC, hw⟩ := exists_heatSourceWeight_bound p U
  have hgm := measurable_heatStrip p hu
  have hgn (t y : ℝ) : 0 ≤ g t y := indicator_nonneg
    (fun y hy ↦ mul_nonneg (Real.exp_nonneg _) (hω t y hy)) y
  have hgi (t : ℝ) (ht : 0 < t) : Integrable (g t) := integrable_heatStrip p hC hw (huU t ht)
  have hm := integrableOn_weighted_heatStrip_mass p hu hU hC hw huU hgn hs
  have hhm : Measurable h := ((continuousOn_initialHeatProfile p).mono Ioi_subset_Ici_self
    ).measurable_piecewise (g := fun _ ↦ 0) continuousOn_const measurableSet_Ioi
  have hhi : Integrable h := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    apply ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul (initialHeatBound p)).mono'
    · exact ((continuousOn_initialHeatProfile p).mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with y hy
      simpa only [neg_mul, one_mul, Real.norm_of_nonneg (initialHeatProfile_nonneg p y)]
        using initialHeatProfile_le p hy.le
  have hhZero (y : ℝ) (hy : y < 0) : h y = 0 := indicator_of_notMem (not_lt_of_ge hy.le) _
  have hgZero (t y : ℝ) (hy : y < 0) : g t y = 0 := by
    exact indicator_of_notMem (s := Ioc 0 (u t)) (fun hy' ↦ (not_lt_of_ge hy.le) hy'.1) _
  obtain ⟨hIpos, eIpos⟩ := laplace_heatFlow hs₀ hhm hhi d
  obtain ⟨hIneg, eIneg⟩ := laplace_heatFlow hs₀ hhm hhi (-d)
  obtain ⟨hSpos, eSpos⟩ := laplace_heatFlow_timeIntegral hs₀ hgm hgn hgi hm d
  obtain ⟨hSneg, eSneg⟩ := laplace_heatFlow_timeIntegral hs₀ hgm hgn hgi hm (-d)
  have hI : IntegrableOn (fun t ↦ Real.exp (-s * t) * heatFlow t h d -
      Real.exp (-s * t) * heatFlow t h (-d)) (Ioi 0) := hIpos.sub hIneg
  have hS : IntegrableOn (fun t ↦ (Real.exp (-s * t) *
      ∫ v in Ioo (0 : ℝ) t, heatFlow (t - v) (g v) d) -
        (Real.exp (-s * t) * ∫ v in Ioo (0 : ℝ) t, heatFlow (t - v) (g v) (-d))) (Ioi 0) :=
    hSpos.sub hSneg
  have hSi (d' : ℝ) : IntegrableOn (fun t ↦ Real.exp (-s * t) * ∫ y, k d' y * g t y) (Ioi 0) := by
    have hk : Measurable (k d') := by unfold k heatLineResolvent; fun_prop
    apply (hm.const_mul (2 * Real.sqrt s)⁻¹).mono'
    · have hG : Measurable (fun a : ℝ × ℝ ↦ k d' a.2 * g a.1 a.2) :=
        (hk.comp measurable_snd).mul hgm
      exact ((by fun_prop : Measurable (fun t : ℝ ↦ Real.exp (-s * t))).mul
        hG.stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_left_comm (2 * Real.sqrt s)⁻¹,
        ← integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply norm_integral_le_of_norm_le ((hgi t ht).const_mul _)
      filter_upwards with y
      rw [norm_mul, Real.norm_of_nonneg (hgn t y)]
      exact mul_le_mul_of_nonneg_right (norm_heatLineResolvent_le hs₀ d' y) (hgn t y)
  have hR :
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * dirichletPriceGap p u d t) =
        (∫ y in Ioi (0 : ℝ), B y * initialHeatProfile p y) -
          ∫ t in Ioi (0 : ℝ), Real.exp (-(s - 1) * t) *
            ∫ y in (0 : ℝ)..u t, heatSourceWeight p y * B y := by
    change (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
      ((heatFlow t h d - heatFlow t h (-d)) -
        ((∫ v in Ioo (0 : ℝ) t, heatFlow (t - v) (g v) d) -
          (∫ v in Ioo (0 : ℝ) t, heatFlow (t - v) (g v) (-d))))) = _
    simp only [mul_sub]
    rw [integral_sub hI hS, integral_sub hIpos hIneg, eIpos, eIneg]
    dsimp only [g]
    rw [integral_sub hSpos hSneg, eSpos, eSneg]
    change (∫ y, k d y * h y) - (∫ y, k (-d) y * h y) -
      ((∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * ∫ y, k d y * g t y) -
        (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * ∫ y, k (-d) y * g t y)) = _
    rw [integral_heatLineResolvent_sub hs₀ hd hhm hhi hhZero]
    have eInit : (∫ y, B y * h y) = ∫ y in Ioi (0 : ℝ), B y * initialHeatProfile p y := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [h, hy]
    rw [eInit]
    congr 1
    rw [← integral_sub (hSi d) (hSi (-d))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change Real.exp (-s * t) * (∫ y, k d y * g t y) -
      Real.exp (-s * t) * (∫ y, k (-d) y * g t y) = _
    have hgmt : Measurable (g t) :=
      (continuous_const.mul (continuous_heatSourceWeight p)).measurable.indicator measurableSet_Ioc
    dsimp only [k]
    rw [← mul_sub, integral_heatLineResolvent_sub hs₀ hd hgmt (hgi t ht) (hgZero t)]
    have eStrip : (∫ y, B y * g t y) =
        Real.exp t * ∫ y in (0 : ℝ)..u t, heatSourceWeight p y * B y := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (huU t ht).1,
        ← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ Ioc 0 (u t)
      · simp only [g, heatStrip, indicator_of_mem hy]
        ring
      · simp [g, heatStrip, hy]
    rw [eStrip, ← mul_assoc, ← Real.exp_add, show -s * t + t = -(s - 1) * t by ring]
  have h := congrArg Complex.ofReal hR
  have hSq : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by rw [← ofReal_pow, Real.sq_sqrt hs₀.le]
  simp only [ofReal_sub, ofReal_mul, ← integral_complex_ofReal, ofReal_exp, ofReal_neg,
    ← intervalIntegral.integral_ofReal, B, priceDirichletGreen_real, ofReal_one, neg_mul] at h
  simpa only [oneSidedLaplace, priceGreenContinuation, complexSqrt_ofReal_nonneg hs₀.le,
    priceGreenInRoot, greenInitialTransform, greenInitialIntegrand, priceStripLaplace,
    priceStripLaplaceIntegrand, greenExerciseKernel, laplaceWeight, hSq, ofReal_sub, ofReal_mul,
    ofReal_exp, ofReal_one, neg_mul] using h.symm

theorem priceGreenContinuation_eq_laplace_of_mild_heat (p : Parameters) {u f : ℝ → ℝ}
    (hu : Continuous u) {d U s : ℝ} (hd : 0 ≤ d) (hs : 1 < s)
    (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U)
    (hω : ∀ t y, y ∈ Ioc 0 (u t) → 0 ≤ heatSourceWeight p y)
    (hEq : EqOn f (dirichletPriceGap p u d) (Ioi 0)) :
    priceGreenContinuation p u d (s : ℂ) =
      oneSidedLaplace (fun t ↦ (f t : ℂ)) (s : ℂ) := by
  rw [priceGreenContinuation_eq_laplace_dirichletPriceGap p hu hd hs huU hω, oneSidedLaplace,
    oneSidedLaplace]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [hEq ht]

private noncomputable def expMomentKernel (a z : ℂ) (y : ℝ) : ℂ :=
  exp (-(a + z) * (y : ℂ)) - 1

private noncomputable def weightedMomentKernel (p : Parameters) (z : ℂ) (y : ℝ) : ℂ :=
  (cashSourceAmplitude p : ℂ) * expMomentKernel (heatDrift p) z y -
    (stockSourceAmplitude p : ℂ) * expMomentKernel (heatDrift p - heatLengthScale p) z y

private theorem weightedMomentKernel_eq (p : Parameters) (z : ℂ) (y : ℝ) :
    weightedMomentKernel p z y =
      (heatSourceWeight p y : ℂ) * exp (-z * (y : ℂ)) - 1 := by
  have hAD : (cashSourceAmplitude p : ℂ) - stockSourceAmplitude p = 1 := by
    exact_mod_cast cashSourceAmplitude_sub_stockSourceAmplitude p
  have he (r : ℝ) :
      (Real.exp (-r * y) : ℂ) * exp (-z * (y : ℂ)) = exp (-(r + z) * (y : ℂ)) := by
    rw [ofReal_exp, ← exp_add, ofReal_mul, ofReal_neg]
    congr 1
    ring
  unfold weightedMomentKernel expMomentKernel
  rw [heatSourceWeight_eq_exponentials, ofReal_sub, ofReal_mul, ofReal_mul, sub_mul,
    mul_assoc, mul_assoc, he, he, ofReal_sub]
  linear_combination -hAD

private theorem norm_expMomentKernel_le (a z : ℂ) {y U : ℝ} (hy : y ∈ Icc (0 : ℝ) U) :
    ‖expMomentKernel a z y‖ ≤ (‖a + z‖ * Real.exp (‖a + z‖ * U)) * y := by
  let c := -(a + z) * (y : ℂ)
  have hc : ‖c‖ = ‖a + z‖ * y := by
    simp only [c, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hy.1]
  have hre : max 0 c.re ≤ ‖a + z‖ * U := by
    have h := mul_le_mul_of_nonneg_left hy.2 (norm_nonneg (a + z))
    exact max_le (mul_nonneg (norm_nonneg _) (hy.1.trans hy.2)) ((re_le_norm _).trans (hc ▸ h))
  have h := norm_cexp_sub_partialSum_le c 0
  simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _)).trans_eq
    (by rw [hc]; ring))

private theorem integrableOn_expMomentStrip {u : ℝ → ℝ} (hu : Continuous u) (a : ℂ)
    {U M : ℝ} (hM : 0 ≤ M) (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U)
    (hdecay : ∀ t > 0, u t ≤ M * Real.exp (-t)) {z : ℂ} (hz : -1 < (z ^ 2).re) :
    IntegrableOn (priceStripLaplaceIntegrand u (expMomentKernel a) z) (Ioi 0) :=
  integrableOn_priceStripLaplaceIntegrand hu (by unfold expMomentKernel Function.uncurry; fun_prop)
    hM (by positivity) huU hdecay hz (fun _ hy ↦ norm_expMomentKernel_le a z hy)

private theorem integrableOn_weightedMomentStrip (p : Parameters) {u : ℝ → ℝ} (hu : Continuous u)
    {U M : ℝ} (hM : 0 ≤ M) (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U)
    (hdecay : ∀ t > 0, u t ≤ M * Real.exp (-t)) {z : ℂ} (hz : -1 < (z ^ 2).re) :
    IntegrableOn (priceStripLaplaceIntegrand u (weightedMomentKernel p) z) (Ioi 0) := by
  let C (a : ℂ) := ‖a + z‖ * Real.exp (‖a + z‖ * U)
  let B := ‖(cashSourceAmplitude p : ℂ)‖ * C (heatDrift p) +
    ‖(stockSourceAmplitude p : ℂ)‖ * C (heatDrift p - heatLengthScale p)
  have hB : 0 ≤ B := by unfold B C; positivity
  refine integrableOn_priceStripLaplaceIntegrand hu
    (by unfold weightedMomentKernel expMomentKernel Function.uncurry; fun_prop)
    hM hB huU hdecay hz (fun y hy ↦ ?_)
  unfold weightedMomentKernel
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (norm_expMomentKernel_le (heatDrift p) z hy) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left
      (norm_expMomentKernel_le (heatDrift p - heatLengthScale p) z hy) (norm_nonneg _))).trans_eq
      (by unfold B C; ring)

private theorem priceStripLaplace_weightedMoment (p : Parameters) {u : ℝ → ℝ} (hu : Continuous u)
    {U M : ℝ} (hM : 0 ≤ M) (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U)
    (hdecay : ∀ t > 0, u t ≤ M * Real.exp (-t)) {z : ℂ} (hz : -1 < (z ^ 2).re) :
    priceStripLaplace u (weightedMomentKernel p) z =
      (cashSourceAmplitude p : ℂ) * priceStripLaplace u (expMomentKernel (heatDrift p)) z -
        (stockSourceAmplitude p : ℂ) *
          priceStripLaplace u (expMomentKernel (heatDrift p - heatLengthScale p)) z := by
  unfold priceStripLaplace
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
    ((integrableOn_expMomentStrip hu (heatDrift p) hM huU hdecay hz).const_mul _)
    ((integrableOn_expMomentStrip hu (heatDrift p - heatLengthScale p) hM huU hdecay hz).const_mul _)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  unfold priceStripLaplaceIntegrand weightedMomentKernel
  rw [intervalIntegral.integral_sub ((by unfold expMomentKernel; fun_prop : Continuous
    (expMomentKernel (heatDrift p) z)).intervalIntegrable _ _ |>.const_mul _)
    ((by unfold expMomentKernel; fun_prop : Continuous
      (expMomentKernel (heatDrift p - heatLengthScale p) z)).intervalIntegrable _ _ |>.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private theorem priceStripLaplace_expMoment (u : ℝ → ℝ) (a : ℂ) {z : ℂ} (ha : a + z ≠ 0) :
    priceStripLaplace u (expMomentKernel a) z = -continuedGapRemainder u 1 a z := by
  rw [continuedGapRemainder_eq u (J := 1) le_rfl ha]
  unfold priceStripLaplace gapTaylorRemainder
  rw [← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  unfold priceStripLaplaceIntegrand expMomentKernel
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous
      (fun y : ℝ ↦ exp (-(a + z) * (y : ℂ)))).intervalIntegrable _ _)
    intervalIntegrable_const, integral_exp_mul_complex (neg_ne_zero.mpr ha)]
  simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one, ofReal_zero,
    mul_zero, exp_zero, show Finset.Icc (2 : ℕ) 1 = ∅ by decide, Finset.sum_empty]
  field_simp [ha]
  ring

private noncomputable def greenMomentInRoot (p : Parameters) (u : ℝ → ℝ) (z : ℂ) : ℂ :=
  initialHeatTransform p z - priceStripLaplace u (weightedMomentKernel p) z

private theorem greenMomentInRoot_eq (p : Parameters) {u : ℝ → ℝ} (hu : Continuous u)
    {U M : ℝ} (hM : 0 ≤ M) (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U)
    (hdecay : ∀ t > 0, u t ≤ M * Real.exp (-t)) {z : ℂ} (hz : -1 < (z ^ 2).re)
    (hρ : (heatDrift p : ℂ) + z ≠ 0) (hℓ : (heatDrift p : ℂ) - heatLengthScale p + z ≠ 0) :
    greenMomentInRoot p u z =
      gapSquareRootBranch u (initialHeatTransform p) (cashSourceAmplitude p) (stockSourceAmplitude p)
        (heatDrift p) (heatLengthScale p) z := by
  rw [greenMomentInRoot, priceStripLaplace_weightedMoment p hu hM huU hdecay hz,
    priceStripLaplace_expMoment u _ hρ, priceStripLaplace_expMoment u _ hℓ,
    gapSquareRootBranch, dividendGapRemainder]
  ring

private theorem greenExerciseStrip_sub (p : Parameters) {u : ℝ → ℝ} (hu : Continuous u)
    {d U M : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M) (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U)
    (hdecay : ∀ t > 0, u t ≤ M * Real.exp (-t))
    {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hz₀ : 0 ≤ z.re) (hw₀ : 0 ≤ w.re)
    (hsq : w ^ 2 = z ^ 2) (hV : -1 < (z ^ 2).re) :
    priceStripLaplace u (greenExerciseKernel p d) z -
        priceStripLaplace u (greenExerciseKernel p d) w =
      priceSpatialKernel d (z ^ 2) *
        (priceStripLaplace u (weightedMomentKernel p) z -
          priceStripLaplace u (weightedMomentKernel p) w) := by
  let G := greenExerciseKernel p d
  let W := weightedMomentKernel p
  let k := priceSpatialKernel d (z ^ 2)
  obtain ⟨C, hC, hω⟩ := exists_heatSourceWeight_bound p U
  have hG (a : ℂ) (ha₀ : 0 ≤ a.re) (haV : -1 < (a ^ 2).re) :
      IntegrableOn (priceStripLaplaceIntegrand u G a) (Ioi 0) :=
    integrableOn_priceStripLaplaceIntegrand hu (continuous_greenExerciseKernel p d)
      hM hC huU hdecay haV (fun y hy ↦ by
        simpa only [zero_mul, Real.exp_zero, mul_one] using
          norm_greenExerciseKernel_le p hd hC (R := 0) le_rfl
            (by simpa only [neg_zero] using ha₀) hy (hω y hy))
  have hVw : -1 < (w ^ 2).re := hsq.symm ▸ hV
  have hWz := integrableOn_weightedMomentStrip p hu hM huU hdecay hV
  have hWw := integrableOn_weightedMomentStrip p hu hM huU hdecay hVw
  change priceStripLaplace u G z - priceStripLaplace u G w =
    k * (priceStripLaplace u W z - priceStripLaplace u W w)
  unfold priceStripLaplace
  rw [← integral_sub (hG z hz₀ hV) (hG w hw₀ hVw), ← integral_sub hWz hWw, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  have hGi (a : ℂ) : IntervalIntegrable (G a) volume 0 (u t) :=
    ((continuous_greenExerciseKernel p d).comp
      (by fun_prop : Continuous (fun y : ℝ ↦ (a, y)))).intervalIntegrable _ _
  have hWi (a : ℂ) : IntervalIntegrable (W a) volume 0 (u t) :=
    (show Continuous (W a) by unfold W weightedMomentKernel expMomentKernel; fun_prop
      ).intervalIntegrable _ _
  have he :
      ((∫ y in (0 : ℝ)..u t, G z y) - ∫ y in (0 : ℝ)..u t, G w y) =
        k * ((∫ y in (0 : ℝ)..u t, W z y) - ∫ y in (0 : ℝ)..u t, W w y) := by
    rw [← intervalIntegral.integral_sub (hGi z) (hGi w), ← intervalIntegral.integral_sub (hWi z) (hWi w),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    change G z y - G w y = k * (W z y - W w y)
    dsimp only [G, W, k, greenExerciseKernel]
    rw [← mul_sub, priceDirichletGreen_sub_of_sq_eq d y hz hw hsq,
      weightedMomentKernel_eq, weightedMomentKernel_eq]
    ring
  change priceStripLaplaceIntegrand u G z t - priceStripLaplaceIntegrand u G w t =
    k * (priceStripLaplaceIntegrand u W z t - priceStripLaplaceIntegrand u W w t)
  rw [priceStripLaplaceIntegrand, priceStripLaplaceIntegrand, priceStripLaplaceIntegrand,
    priceStripLaplaceIntegrand, hsq, ← mul_sub, ← mul_sub, he]
  ring

/-- The first cut of the fixed-price Green transform is the sine multiplier
times the dividend boundary density. -/
theorem priceGreenBank_jump (p : Parameters) {u : ℝ → ℝ} (hu : Continuous u)
    {d U M : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M) (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U)
    (hdecay : ∀ t > 0, u t ≤ M * Real.exp (-t)) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    priceGreenBank p u d false (-(x : ℂ)) - priceGreenBank p u d true (-(x : ℂ)) =
      (2 * Real.pi * I) * (priceJumpMultiplier d (x : ℂ) *
        dividendJumpPullback u (initialHeatTransform p) (cashSourceAmplitude p) (stockSourceAmplitude p)
          (heatDrift p) (heatLengthScale p) (Real.sqrt x)) := by
  rcases hx.1.eq_or_lt with he | hx₀
  · subst x
    have hEq : bankSqrt false (0 : ℂ) = bankSqrt true (0 : ℂ) := by
      simpa only [ofReal_zero] using ((bankSqrt_ofReal_nonneg false (x := 0) le_rfl).trans
        (bankSqrt_ofReal_nonneg true (x := 0) le_rfl).symm)
    simp [priceGreenBank, hEq, dividendJumpPullback]
  let z := bankSqrt false (-(x : ℂ))
  let w := bankSqrt true (-(x : ℂ))
  have hzsq : z ^ 2 = -(x : ℂ) := by
    simpa only [z, gapBankArgument, Bool.false_eq_true, ite_false] using
      bankSqrt_gapBankArgument_sq false (s := (x : ℂ)) (by simp)
  have hwsq : w ^ 2 = -(x : ℂ) := by
    simpa only [w, gapBankArgument, ite_true] using
      bankSqrt_gapBankArgument_sq true (s := -(x : ℂ)) (by simp)
  have hz' : z = -I * (Real.sqrt x : ℂ) := by
    dsimp [z]
    rw [bankSqrt_neg_real false hx.1]
    norm_num
    ring
  have hw' : w = I * (Real.sqrt x : ℂ) := by
    dsimp [w]
    rw [bankSqrt_neg_real true hx.1]
    norm_num
    ring
  have hsz := (Real.sqrt_pos.mpr hx₀).ne'
  have haz (a : ℝ) : (a : ℂ) + z ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp [hz', mul_im, hsz] at hi
  have haw (a : ℝ) : (a : ℂ) + w ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp [hw', mul_im, hsz] at hi
  have hz : z ≠ 0 := by simpa using haz 0
  have hw : w ≠ 0 := by simpa using haw 0
  have hz₀ : 0 ≤ z.re := bankSqrt_re_nonneg _ _
  have hw₀ : 0 ≤ w.re := bankSqrt_re_nonneg _ _
  have hsq : w ^ 2 = z ^ 2 := hwsq.trans hzsq.symm
  have hV : -1 < (z ^ 2).re := by rw [hzsq, neg_re, ofReal_re]; linarith [hx.2]
  have hDiff : priceGreenInRoot p u d z - priceGreenInRoot p u d w =
      priceSpatialKernel d (z ^ 2) * (greenMomentInRoot p u z - greenMomentInRoot p u w) := by
    unfold priceGreenInRoot greenMomentInRoot
    rw [show ∀ a b c e : ℂ, (a - b) - (c - e) = (a - c) - (b - e) by intros; ring,
      greenInitialTransform_sub p hd hz hw hz₀ hw₀ hsq,
      greenExerciseStrip_sub p hu hd hM huU hdecay hz hw hz₀ hw₀ hsq hV]
    ring
  change priceGreenInRoot p u d z - priceGreenInRoot p u d w = _
  rw [hDiff, hzsq, greenMomentInRoot_eq p hu hM huU hdecay hV (haz (heatDrift p))
    (by exact_mod_cast haz (heatDrift p - heatLengthScale p)),
    greenMomentInRoot_eq p hu hM huU hdecay (hsq.symm ▸ hV) (haw (heatDrift p))
      (by exact_mod_cast haw (heatDrift p - heatLengthScale p)),
    hz', hw', priceJumpMultiplier, dividendJumpPullback]
  have hπ : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  field_simp [hπ]

/-- The resolvent is uniformly bounded in the closed right root half-plane
on each narrower vertical strip of the Laplace plane. -/
theorem norm_priceGreenInRoot_le (p : Parameters) {u : ℝ → ℝ} {d U M L : ℝ}
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hL : L < 1) (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U)
    (hdecay : ∀ t > 0, u t ≤ M * Real.exp (-t)) :
    ∃ A ≥ (0 : ℝ), ∀ z : ℂ, 0 ≤ z.re → -L ≤ (z ^ 2).re →
      ‖priceGreenInRoot p u d z‖ ≤ A := by
  obtain ⟨C, hC, hω⟩ := exists_heatSourceWeight_bound p U
  refine ⟨d * initialHeatBound p + C * M ^ 2 / (1 - L), ?_, fun z hre hz ↦ ?_⟩
  · exact add_nonneg (mul_nonneg hd (initialHeatBound_nonneg p))
      (div_nonneg (mul_nonneg hC (sq_nonneg _)) (sub_pos.mpr hL).le)
  · exact (norm_sub_le _ _).trans (add_le_add (norm_greenInitialTransform_le p hd hre)
      (norm_priceStripLaplace_le hM hC hL huU hdecay hz (fun y hy ↦ by
        simpa only [zero_mul, Real.exp_zero, mul_one] using
          norm_greenExerciseKernel_le p hd hC (R := 0) le_rfl
            (by simpa only [neg_zero] using hre) hy (hω y hy))))

private theorem priceBankSqrt_sq (upper : Bool) {z : ℂ}
    (hz : 0 ≤ (gapBankArgument upper z).im) : bankSqrt upper z ^ (2 : ℕ) = z := by
  simpa only [gapBankArgument_involutive] using bankSqrt_gapBankArgument_sq upper hz

theorem continuousOn_priceGreenBank (p : Parameters) {u : ℝ → ℝ} (hu : Continuous u)
    {d U M : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M) (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U)
    (hdecay : ∀ t > 0, u t ≤ M * Real.exp (-t)) (upper : Bool) :
    ContinuousOn (priceGreenBank p u d upper)
      {z | 0 ≤ (gapBankArgument upper z).im ∧ -1 < z.re} := by
  refine (analyticOnNhd_priceGreenInRoot p hu hd hM huU hdecay).continuousOn.comp
    (continuous_bankSqrt upper).continuousOn ?_
  intro z hz
  change -(1 / 2 : ℝ) < (bankSqrt upper z).re ∧ -1 < ((bankSqrt upper z) ^ 2).re
  exact ⟨by linarith [bankSqrt_re_nonneg upper z], by
    rw [priceBankSqrt_sq upper hz.1]
    exact hz.2⟩

/-- Real-axis agreement with a Laplace transform suffices for agreement on its
full half-plane of convergence. -/
theorem priceGreenContinuation_eqOn_laplace (p : Parameters) {u f : ℝ → ℝ} (hu : Continuous u)
    {d U M C : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M) (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U)
    (hdecay : ∀ t > 0, u t ≤ M * Real.exp (-t))
    (hf : Measurable f) (hC : 0 ≤ C) (hfbound : ∀ t > 0, ‖f t‖ ≤ C * Real.exp t)
    (hreal : ∀ s : ℝ, 1 < s → priceGreenContinuation p u d (s : ℂ) =
      oneSidedLaplace (fun t ↦ (f t : ℂ)) (s : ℂ)) :
    EqOn (priceGreenContinuation p u d) (oneSidedLaplace (fun t ↦ (f t : ℂ))) {s | 1 < s.re} := by
  have hsub : {s : ℂ | 1 < s.re} ⊆ slitHalfPlane 1 := by
    intro s hs
    have hs' : 1 < s.re := hs
    exact ⟨by change (-1 : ℝ) < s.re; linarith, Or.inl (zero_lt_one.trans hs')⟩
  have hF := (analyticOnNhd_priceGreenContinuation p hu hd hM huU hdecay).mono hsub
  have hG := analyticOnNhd_oneSidedLaplace (f := fun t ↦ (f t : ℂ)) («ω» := 1)
    (Complex.continuous_ofReal.measurable.comp hf) hC
    (fun t ht ↦ by simpa only [Complex.norm_real, one_mul] using hfbound t ht)
  have hU : IsPreconnected {s : ℂ | 1 < s.re} :=
    ((convex_Ioi (1 : ℝ)).linear_preimage reCLM.toLinearMap).isPreconnected
  exact eqOn_of_analyticOnNhd_of_eq_real_tail hF hG hU (a := 2) (by simp)
    (fun s hs ↦ hreal s ((by norm_num : (1 : ℝ) < 2).trans hs))

set_option maxHeartbeats 800000 in
/-- The dividend resolvent gives the fixed-price derivative estimates
once it is identified with the Laplace transform and its jump is known. -/
theorem finiteCut_inversion_of_priceGreen (p : Parameters) {u f : ℝ → ℝ} (hu : Continuous u)
    {d U M : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M) (huU : ∀ t > 0, u t ∈ Icc (0 : ℝ) U)
    (hdecay : ∀ t > 0, u t ≤ M * Real.exp (-t)) {D : ℝ → ℂ}
    (hLaplace : ∀ y : ℝ, priceGreenContinuation p u d (2 + y * I) =
      oneSidedLaplace (fun t ↦ (f t : ℂ)) (2 + y * I))
    (hJump : ∀ x ∈ Ico (0 : ℝ) 1,
      priceGreenBank p u d false (-(x : ℂ)) - priceGreenBank p u d true (-(x : ℂ)) =
        (2 * Real.pi * I) * D x)
    (hf : Measurable f) (hfc : ContinuousOn f (Ici 0))
    (hfi : Integrable (dampedPositive (fun t ↦ (f t : ℂ)) 2))
    (hTa : ∀ᶠ t : ℝ in atTop, AnalyticAt ℝ f t)
    (hDeriv : ∀ j : ℕ, ∃ N ≥ (0 : ℝ), ∀ᶠ t : ℝ in atTop,
      ‖iteratedDeriv j f t‖ ≤ N * Real.exp t)
    (L : ℝ) (hL : L ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t : ℝ in atTop,
      ‖Complex.ofReal (iteratedDeriv j f t) - finiteCutIntegral D j L t‖ ≤
        C * Real.exp (-(L / 2) * t) := by
  let upper := priceGreenBank p u d true
  let lower := priceGreenBank p u d false
  let F := priceGreenContinuation p u d
  let g (t : ℝ) := (f t : ℂ)
  have hF := analyticOnNhd_priceGreenContinuation p hu hd hM huU hdecay
  have hUeq (z : ℂ) (hz : 0 ≤ z.im) : upper z = F z := by
    simp only [upper, F, priceGreenBank, priceGreenContinuation, bankSqrt_true_eq hz]
  have hLeq (z : ℂ) (hz : z.im < 0) : lower z = F z := by
    simp only [lower, F, priceGreenBank, priceGreenContinuation, bankSqrt_false_eq hz]
  have hzero (upper : Bool) {x : ℝ} (hx : 0 ≤ x) : priceGreenBank p u d upper (x : ℂ) = F x :=
    congrArg (priceGreenInRoot p u d)
      ((bankSqrt_ofReal_nonneg upper hx).trans (complexSqrt_ofReal_nonneg hx).symm)
  have hUc : ContinuousOn upper (Icc (-L) 2 ×ℂ Ici 0) :=
    (continuousOn_priceGreenBank p hu hd hM huU hdecay true).mono fun z hz ↦ by
      obtain ⟨hre, him⟩ := mem_reProdIm.mp hz
      exact ⟨by simpa only [gapBankArgument, ite_true] using (mem_Ici.mp him),
        (neg_lt_neg hL.2).trans_le hre.1⟩
  have hLc : ContinuousOn lower (Icc (-L) 2 ×ℂ Iic 0) :=
    (continuousOn_priceGreenBank p hu hd hM huU hdecay false).mono fun z hz ↦ by
      obtain ⟨hre, him⟩ := mem_reProdIm.mp hz
      exact ⟨by simpa only [gapBankArgument, Bool.false_eq_true, ite_false, neg_im, neg_nonneg]
          using (mem_Iic.mp him),
        (neg_lt_neg hL.2).trans_le hre.1⟩
  have hUd (z : ℂ) (hz : z ∈ Ioo (-L) 2 ×ℂ Ioi 0) : DifferentiableAt ℂ upper z := by
    obtain ⟨hre, him⟩ := mem_reProdIm.mp hz
    have hs : z ∈ slitHalfPlane 1 := ⟨(neg_lt_neg hL.2).trans hre.1, Or.inr him.ne'⟩
    apply (hF z hs).differentiableAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_im).mem_nhds him]
      with s hs
    exact hUeq s hs.le
  have hLd (z : ℂ) (hz : z ∈ Ioo (-L) 2 ×ℂ Iio 0) : DifferentiableAt ℂ lower z := by
    obtain ⟨hre, him⟩ := mem_reProdIm.mp hz
    have hs : z ∈ slitHalfPlane 1 := ⟨(neg_lt_neg hL.2).trans hre.1, Or.inr him.ne⟩
    apply (hF z hs).differentiableAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_im (continuous_const (y := (0 : ℝ)))).mem_nhds him]
      with s hs
    exact hLeq s hs
  obtain ⟨A, hA, hbound⟩ := norm_priceGreenInRoot_le p hd hM hL.2 huU hdecay
  have hGrowth (upper : Bool) {z : ℂ} (hz : -L ≤ z.re)
      (hbank : 0 ≤ (gapBankArgument upper z).im) :
      ‖priceGreenBank p u d upper z‖ ≤ A * (1 + |z.im|) ^ (0 : ℕ) := by
    rw [pow_zero, mul_one]
    exact hbound _ (bankSqrt_re_nonneg upper z) (by rwa [priceBankSqrt_sq upper hbank])
  have hAgree (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) : lower (x : ℂ) = upper (x : ℂ) :=
    (hzero false hx.1).trans (hzero true hx.1).symm
  have hULaplace (y : ℝ) (hy : 0 ≤ y) : upper (2 + y * I) = oneSidedLaplace g (2 + y * I) :=
    (hUeq _ (by simpa [mul_im] using hy)).trans (hLaplace y)
  have hLLaplace (y : ℝ) (hy : y ≤ 0) : lower (2 + y * I) = oneSidedLaplace g (2 + y * I) := by
    rcases hy.lt_or_eq with hy | rfl
    · exact (hLeq _ (by simpa [mul_im] using hy)).trans (hLaplace y)
    · simpa using (hzero false (by norm_num : (0 : ℝ) ≤ 2)).trans (by simpa using hLaplace 0)
  have hGreg : ∀ᶠ t : ℝ in atTop, ContDiffAt ℝ ∞ g t :=
    hTa.mono fun t ht ↦ ((Complex.ofRealCLM.analyticAt _).comp ht).contDiffAt
  have hGderiv (n : ℕ) : ∃ N ≥ (0 : ℝ), ∀ᶠ t : ℝ in atTop,
      ‖iteratedDeriv n g t‖ ≤ N * Real.exp t := by
    obtain ⟨N, hN, h⟩ := hDeriv n
    refine ⟨N, hN, ?_⟩
    filter_upwards [hTa, h] with t ht hb
    simpa only [g, iteratedDeriv_ofReal_at ht, Complex.norm_real] using hb
  obtain ⟨C, hC, herr⟩ := finiteCut_inversion_of_banks_on_tail hL.1.le (c := 2)
    (by norm_num) hA 0 hUc hLc hUd hLd
    (fun _ hz ↦ by
      obtain ⟨hre, him⟩ := mem_reProdIm.mp hz
      exact hGrowth true hre.1 (by simpa only [gapBankArgument, ite_true] using (mem_Ici.mp him)))
    (fun _ hz ↦ by
      obtain ⟨hre, him⟩ := mem_reProdIm.mp hz
      exact hGrowth false hre.1 (by
        simpa only [gapBankArgument, Bool.false_eq_true, ite_false, neg_im, neg_nonneg]
          using (mem_Iic.mp him)))
    (fun x hx ↦ hJump x ⟨hx.1, hx.2.trans_lt hL.2⟩) hAgree hULaplace hLLaplace
    (Complex.continuous_ofReal.measurable.comp hf) (Complex.continuous_ofReal.comp_continuousOn hfc)
    hfi hGreg hGderiv (half_pos hL.1) j
  refine ⟨C, hC, ?_⟩
  filter_upwards [hTa, herr] with t ht h
  simpa only [g, iteratedDeriv_ofReal_at ht, show L - L / 2 = L / 2 by ring] using h

end AmericanPut.Dividends
