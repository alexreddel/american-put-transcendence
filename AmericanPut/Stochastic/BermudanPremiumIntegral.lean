import AmericanPut.Stochastic.BermudanPremium
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Time integrals of the finite Bermudan premium
-/

namespace AmericanPut.Stochastic

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Interval Topology

/-- The index of the grid date immediately to the left of a nonnegative time. -/
noncomputable def floorGridIndex (δ : ℝ≥0) (s : ℝ) : ℕ :=
  ⌊s / (δ : ℝ)⌋₊

theorem measurable_floorGridIndex (δ : ℝ≥0) : Measurable (floorGridIndex δ) :=
  (measurable_id.div_const (δ : ℝ)).nat_floor

/-- Equal steps whose (N)-th exercise date is the prescribed maturity. -/
noncomputable def uniformGridStep (T : ℝ≥0) (N : ℕ) : ℝ≥0 :=
  T / N

theorem uniformGridStep_pos {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : N ≠ 0) :
    0 < uniformGridStep T N :=
  div_pos hT (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))

theorem gridDate_uniformGridStep (T : ℝ≥0) {N : ℕ} (hN : N ≠ 0) :
    gridDate (uniformGridStep T N) N = T := by
  rw [gridDate, uniformGridStep, mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]

theorem gridDate_succ_eq_add (δ : ℝ≥0) (n : ℕ) :
    gridDate δ (n + 1) = gridDate δ n + δ := by
  simp [gridDate, add_mul]

private theorem gridDate_coe (δ : ℝ≥0) (n : ℕ) : (gridDate δ n : ℝ) = (n : ℝ) * δ := by
  simp [gridDate]

/-- Each half-open grid cell has its left endpoint as floor index. -/
theorem floorGridIndex_eq_of_mem_Ico {δ : ℝ≥0} (hδ : 0 < δ) {n : ℕ} {s : ℝ}
    (hs : s ∈ Ico (gridDate δ n : ℝ) (gridDate δ (n + 1) : ℝ)) :
    floorGridIndex δ s = n := by
  have hδ' : 0 < (δ : ℝ) := hδ
  have hs₀ : 0 ≤ s := (gridDate δ n).2.trans hs.1
  apply (Nat.floor_eq_iff (div_nonneg hs₀ hδ'.le)).mpr
  constructor
  · apply (le_div_iff₀ hδ').mpr
    simpa only [gridDate_coe] using hs.1
  · apply (div_lt_iff₀ hδ').mpr
    simpa only [gridDate_coe, Nat.cast_succ] using hs.2

/-- A floor grid date is within one step of the original time. -/
theorem floorGridDate_bounds {δ : ℝ≥0} (hδ : 0 < δ) {s : ℝ} (hs : 0 ≤ s) :
    (gridDate δ (floorGridIndex δ s) : ℝ) ≤ s ∧
      s < (gridDate δ (floorGridIndex δ s + 1) : ℝ) := by
  have hδ' : 0 < (δ : ℝ) := hδ
  have hlo := (le_div_iff₀ hδ').mp (Nat.floor_le (div_nonneg hs hδ'.le))
  have hhi := (div_lt_iff₀ hδ').mp (Nat.lt_floor_add_one (s / (δ : ℝ)))
  exact ⟨by simpa only [gridDate_coe, floorGridIndex] using hlo,
    by simpa only [gridDate_coe, Nat.cast_succ, floorGridIndex] using hhi⟩

/-- Strictly before the final grid date the floor index is a source index. -/
theorem floorGridIndex_lt {δ : ℝ≥0} (hδ : 0 < δ) {s : ℝ} (hs : 0 ≤ s) {N : ℕ}
    (hT : s < (gridDate δ N : ℝ)) : floorGridIndex δ s < N := by
  have hδ' : 0 < (δ : ℝ) := hδ
  apply (Nat.floor_lt (div_nonneg hs hδ'.le)).mpr
  exact (div_lt_iff₀ hδ').mpr (by simpa only [gridDate_coe] using hT)

/-- Left grid dates converge to the evaluation time as the mesh tends to zero. -/
theorem tendsto_floorGridDate {ι : Type*} {l : Filter ι} {δ : ι → ℝ≥0}
    (hδ : ∀ᶠ i in l, 0 < δ i) (hlim : Tendsto δ l (𝓝 0)) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun i ↦ (gridDate (δ i) (floorGridIndex (δ i) s) : ℝ)) l (𝓝 s) := by
  have hr : Tendsto (fun i ↦ (δ i : ℝ)) l (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hlim
  have hlo : Tendsto (fun i ↦ s - (δ i : ℝ)) l (𝓝 s) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hδ] with i hi
    have h := (floorGridDate_bounds hi hs).2
    rw [gridDate_succ_eq_add, NNReal.coe_add] at h
    linarith
  · exact hδ.mono fun i hi ↦ (floorGridDate_bounds hi hs).1

/-- A uniform mesh with a fixed terminal maturity vanishes as the number
of intervals tends to infinity. -/
theorem tendsto_uniformGridStep (T : ℝ≥0) : Tendsto (uniformGridStep T) atTop (𝓝 0) := by
  apply NNReal.tendsto_coe.mp
  have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)).const_mul (T : ℝ)
  simpa only [mul_zero, div_eq_mul_inv, uniformGridStep, NNReal.coe_mul, NNReal.coe_inv,
    NNReal.coe_natCast, NNReal.coe_zero, Function.comp_apply] using h

/-- The grid correction comes from the previous remaining horizon, which
is at most the remaining continuous maturity at the evaluation time. -/
theorem gridDate_sub_floorGridIndex_succ_le {δ : ℝ≥0} (hδ : 0 < δ) {s : ℝ}
    (hs : 0 ≤ s) {N : ℕ} (hT : s < (gridDate δ N : ℝ)) :
    gridDate δ (N - (floorGridIndex δ s + 1)) ≤ gridDate δ N - s.toNNReal := by
  have hn := Nat.succ_le_iff.mpr (floorGridIndex_lt hδ hs hT)
  have hst : s.toNNReal ≤ gridDate δ N := NNReal.coe_le_coe.mp (by
    simpa only [Real.coe_toNNReal _ hs] using hT.le)
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_sub hst, Real.coe_toNNReal _ hs]
  have hu := (floorGridDate_bounds hδ hs).2
  simp only [gridDate_coe, Nat.cast_sub hn, sub_mul] at hu ⊢
  linarith

/-- The residual grid horizon after the next exercise date has the correct
continuous-time limit. -/
theorem tendsto_gridDate_sub_floorGridIndex_succ {ι : Type*} {l : Filter ι}
    {δ : ι → ℝ≥0} {N : ι → ℕ} (hδ : ∀ᶠ i in l, 0 < δ i)
    (hlim : Tendsto δ l (𝓝 0)) {T : ℝ≥0}
    (hN : Tendsto (fun i ↦ gridDate (δ i) (N i)) l (𝓝 T)) {s : ℝ}
    (hs : 0 ≤ s) (hsT : s < (T : ℝ)) :
    Tendsto (fun i ↦ gridDate (δ i) (N i - (floorGridIndex (δ i) s + 1))) l
      (𝓝 (T - s.toNNReal)) := by
  apply NNReal.tendsto_coe.mp
  have hr : Tendsto (fun i ↦ (δ i : ℝ)) l (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hlim
  have hT : Tendsto (fun i ↦ (gridDate (δ i) (N i) : ℝ)) l (𝓝 (T : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hN
  have hnext : Tendsto (fun i ↦ (gridDate (δ i) (floorGridIndex (δ i) s + 1) : ℝ)) l (𝓝 s) := by
    simpa only [gridDate_succ_eq_add, NNReal.coe_add, add_zero] using (tendsto_floorGridDate hδ hlim hs).add hr
  have hdiff := hT.sub hnext
  have hsT' : s.toNNReal ≤ T := NNReal.coe_le_coe.mp (by
    simpa only [Real.coe_toNNReal _ hs] using hsT.le)
  rw [NNReal.coe_sub hsT', Real.coe_toNNReal _ hs]
  apply hdiff.congr'
  filter_upwards [hδ, tendsto_const_nhds.eventually_lt hT hsT] with i hi hiT
  have hn := Nat.succ_le_iff.mpr (floorGridIndex_lt hi hs hiT)
  simp only [gridDate_coe, Nat.cast_sub hn, sub_mul]

private theorem intervalIntegrable_floorGridIndex_cell {E : Type*} [NormedAddCommGroup E]
    {δ : ℝ≥0} (hδ : 0 < δ) (f : ℕ → E) (n : ℕ) :
    IntervalIntegrable (fun s ↦ f (floorGridIndex δ s)) volume
      (gridDate δ n : ℝ) (gridDate δ (n + 1) : ℝ) := by
  refine (intervalIntegrable_const (c := f n)).congr_uIoo ?_
  have hmono : (gridDate δ n : ℝ) ≤ (gridDate δ (n + 1) : ℝ) :=
    gridDate_mono δ n.le_succ
  rw [uIoo_of_le hmono]
  exact fun s h ↦ (congrArg f (floorGridIndex_eq_of_mem_Ico hδ ⟨h.1.le, h.2⟩)).symm

/-- Floor step functions are integrable on the finite grid. -/
theorem integrableOn_floorGridIndex {E : Type*} [NormedAddCommGroup E]
    {δ : ℝ≥0} (hδ : 0 < δ) (N : ℕ) (f : ℕ → E) :
    IntegrableOn (fun s ↦ f (floorGridIndex δ s)) (Ioo (0 : ℝ) (gridDate δ N : ℝ)) := by
  have hi := IntervalIntegrable.trans_iterate (a := fun n ↦ (gridDate δ n : ℝ)) (n := N)
    (fun n _ ↦ intervalIntegrable_floorGridIndex_cell hδ f n)
  have hzero : (gridDate δ 0 : ℝ) = 0 := by simp [gridDate]
  rw [hzero] at hi
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume)
    (show (0 : ℝ) ≤ (gridDate δ N : ℝ) from (gridDate δ N).2)).mp hi).mono_set
      Ioo_subset_Ioc_self

/-- Integrating a piecewise constant floor step over the grid gives its finite sum
weighted by the grid spacing. -/
theorem integral_floorGridIndex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {δ : ℝ≥0} (hδ : 0 < δ) (N : ℕ) (f : ℕ → E) :
    (∫ s in Ioo (0 : ℝ) (gridDate δ N : ℝ), f (floorGridIndex δ s)) =
        ∑ j ∈ Finset.range N, (δ : ℝ) • f j := by
  let a (n : ℕ) := (gridDate δ n : ℝ)
  have hmono : Monotone a := fun _ _ h ↦ gridDate_mono δ h
  have hcell n : ∀ s ∈ Ioo (a n) (a (n + 1)), f (floorGridIndex δ s) = f n :=
    fun s h ↦ congrArg f (floorGridIndex_eq_of_mem_Ico hδ ⟨h.1.le, h.2⟩)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N)
    (fun n _ ↦ intervalIntegrable_floorGridIndex_cell hδ f n)
  have hzero : a 0 = 0 := by simp [a, gridDate]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (μ := volume) (f := fun s ↦ f (floorGridIndex δ s))
      (show (0 : ℝ) ≤ (gridDate δ N : ℝ) from (gridDate δ N).2),
    show (gridDate δ N : ℝ) = a N from rfl, ← hzero, ← hsum]
  apply Finset.sum_congr rfl
  intro n _
  have hd : a (n + 1) - a n = δ := by
    simp only [a, gridDate_succ_eq_add, NNReal.coe_add, add_sub_cancel_left]
  rw [intervalIntegral.integral_congr_Ioo_of_le (hmono n.le_succ) (hcell n),
    intervalIntegral.integral_const, hd]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A countable family of measurable slices gives a jointly measurable step function. -/
theorem measurable_floorGridIndex_prod {E : Type*} [MeasurableSpace E] (δ : ℝ≥0)
    {f : ℕ → Ω → E} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun q : ℝ × Ω ↦ f (floorGridIndex δ q.1) q.2) := by
  have hM : Measurable (fun q : ℕ × Ω ↦ f q.1 q.2) :=
    measurable_from_prod_countable_right hf
  exact hM.comp (((measurable_floorGridIndex δ).comp measurable_fst).prodMk measurable_snd)

/-- Integrable source slices give an integrable step function for the product measure. -/
theorem integrable_floorGridIndex_prod {μ : Measure Ω} [SFinite μ]
    {δ : ℝ≥0} (hδ : 0 < δ) (N : ℕ) {f : ℕ → Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) μ) :
    Integrable (fun q : ℝ × Ω ↦ f (floorGridIndex δ q.1) q.2)
      ((volume.restrict (Ioo (0 : ℝ) (gridDate δ N : ℝ))).prod μ) := by
  refine (integrable_prod_iff (measurable_floorGridIndex_prod δ hf).aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact Eventually.of_forall fun s ↦ hi (floorGridIndex δ s)
  · exact integrableOn_floorGridIndex hδ N (fun n ↦ ∫ ω, ‖f n ω‖ ∂μ)

/-- The finite-premium density on the grid cell with index (n). -/
noncomputable def bermudanPremiumAtIndex (p : Dividends.Parameters) (W : ℝ≥0 → Ω → ℝ)
    (stock : ℝ) (δ : ℝ≥0) (N n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (-p.rate * (gridDate δ n : ℝ)) *
    bermudanCorrection p δ (N - (n + 1)) (stockProcess p W stock (gridDate δ n) ω) / δ

/-- The piecewise constant premium density on a uniform exercise grid. -/
noncomputable def bermudanPremiumStep (p : Dividends.Parameters) (W : ℝ≥0 → Ω → ℝ)
    (stock : ℝ) (δ : ℝ≥0) (N : ℕ) (s : ℝ) (ω : Ω) : ℝ :=
  bermudanPremiumAtIndex p W stock δ N (floorGridIndex δ s) ω

private theorem measurable_bermudanPremiumAtIndex (p : Dividends.Parameters) (W : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, StronglyMeasurable (W t)) (stock : ℝ) (δ : ℝ≥0) (N n : ℕ) :
    Measurable (bermudanPremiumAtIndex p W stock δ N n) := by
  have hW := (hm (gridDate δ n)).measurable
  have hp : Measurable (bermudanPayoff p) := by unfold bermudanPayoff; fun_prop
  have hg := measurable_gaussianStockStep p δ (measurable_bermudanPrice p δ (N - (n + 1)))
  unfold bermudanPremiumAtIndex bermudanCorrection stockProcess
  fun_prop

theorem measurable_bermudanPremiumStep (p : Dividends.Parameters) (W : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, StronglyMeasurable (W t)) (stock : ℝ) (δ : ℝ≥0) (N : ℕ) :
    Measurable (Function.uncurry (bermudanPremiumStep p W stock δ N)) :=
  measurable_floorGridIndex_prod δ (measurable_bermudanPremiumAtIndex p W hm stock δ N)

theorem bermudanPremiumAtIndex_bounds (p : Dividends.Parameters) (W : ℝ≥0 → Ω → ℝ)
    {stock : ℝ} (hs : 0 ≤ stock) (δ : ℝ≥0) (N n : ℕ) (ω : Ω) :
    0 ≤ bermudanPremiumAtIndex p W stock δ N n ω ∧
      bermudanPremiumAtIndex p W stock δ N n ω ≤ p.strike * p.rate := by
  let D := Real.exp (-p.rate * (gridDate δ n : ℝ))
  have hD : D ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.rate_pos.le) (gridDate δ n).2)
  have hs' : 0 ≤ stockProcess p W stock (gridDate δ n) ω := mul_nonneg hs (Real.exp_nonneg _)
  obtain ⟨hlo, hhi⟩ := bermudanCorrection_bounds p δ (N - (n + 1)) hs'
  unfold bermudanPremiumAtIndex
  refine ⟨div_nonneg (mul_nonneg (Real.exp_nonneg _) hlo) δ.2, ?_⟩
  rcases eq_or_lt_of_le δ.2 with hz | hp
  · have hz' : (δ : ℝ) = 0 := hz.symm
    simp only [hz', div_zero]
    exact mul_nonneg p.strike_pos.le p.rate_pos.le
  · apply (div_le_iff₀ hp).mpr
    exact (mul_le_of_le_one_left hlo hD).trans hhi

theorem bermudanPremiumStep_bounds (p : Dividends.Parameters) (W : ℝ≥0 → Ω → ℝ)
    {stock : ℝ} (hs : 0 ≤ stock) (δ : ℝ≥0) (N : ℕ) (s : ℝ) (ω : Ω) :
    0 ≤ bermudanPremiumStep p W stock δ N s ω ∧
      bermudanPremiumStep p W stock δ N s ω ≤ p.strike * p.rate :=
  bermudanPremiumAtIndex_bounds p W hs δ N (floorGridIndex δ s) ω

private theorem integrable_bermudanPremiumAtIndex (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, StronglyMeasurable (W t))
    {stock : ℝ} (hs : 0 ≤ stock) (δ : ℝ≥0) (N n : ℕ) :
    Integrable (bermudanPremiumAtIndex p W stock δ N n) μ := by
  refine (integrable_const (p.strike * p.rate)).mono'
    (measurable_bermudanPremiumAtIndex p W hm stock δ N n).aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω ↦
    (Real.norm_of_nonneg (bermudanPremiumAtIndex_bounds p W hs δ N n ω).1).trans_le
      (bermudanPremiumAtIndex_bounds p W hs δ N n ω).2

/-- The Bermudan step density is integrable for the joint law of time and paths. -/
theorem integrable_bermudanPremiumStep (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, StronglyMeasurable (W t))
    {stock : ℝ} (hs : 0 ≤ stock) {δ : ℝ≥0} (hδ : 0 < δ) (N : ℕ) :
    Integrable (Function.uncurry (bermudanPremiumStep p W stock δ N))
      ((volume.restrict (Ioo (0 : ℝ) (gridDate δ N : ℝ))).prod μ) :=
  integrable_floorGridIndex_prod hδ N (measurable_bermudanPremiumAtIndex p W hm stock δ N)
    (integrable_bermudanPremiumAtIndex p μ W hm hs δ N)

/-- The discrete early-exercise premium as a product-measure integral. -/
theorem bermudanPrice_eq_european_add_premiumStep (p : Dividends.Parameters) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ)
    (hm : ∀ t, StronglyMeasurable (W t)) {stock : ℝ} (hs : 0 ≤ stock)
    {δ : ℝ≥0} (hδ : 0 < δ) (N : ℕ) :
    bermudanPrice p δ N stock =
      (∫ ω, discountedPutPayoff p W stock (fun _ ↦ gridDate δ N) ω ∂μ) +
      ∫ q, Function.uncurry (bermudanPremiumStep p W stock δ N) q
        ∂((volume.restrict (Ioo (0 : ℝ) (gridDate δ N : ℝ))).prod μ) := by
  rw [integral_prod _ (integrable_bermudanPremiumStep p μ W hm hs hδ N)]
  change bermudanPrice p δ N stock = _ + ∫ s in Ioo (0 : ℝ) (gridDate δ N : ℝ),
    (∫ ω, bermudanPremiumAtIndex p W stock δ N (floorGridIndex δ s) ω ∂μ)
  have hstep := integral_floorGridIndex hδ N
    (fun n ↦ ∫ ω, bermudanPremiumAtIndex p W stock δ N n ω ∂μ)
  rw [hstep, bermudanPrice_eq_european_add_corrections p μ W hW hm hs]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω ↦ by
    unfold bermudanPremiumAtIndex
    field_simp [show (δ : ℝ) ≠ 0 from (show 0 < (δ : ℝ) from hδ).ne']

/-- Convergence of expectations at each interior time gives convergence of
the full premium integral. The discrete correction bound dominates the time integral. -/
theorem tendsto_integral_bermudanPremiumStep_of_rows
    (p : Dividends.Parameters) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, StronglyMeasurable (W t))
    {stock : ℝ} (hs : 0 ≤ stock) {δ : ℕ → ℝ≥0} {N : ℕ → ℕ} {T : ℝ≥0}
    (hδ : ∀ n, 0 < δ n) (hN : ∀ n, gridDate (δ n) (N n) = T) {g : ℝ → ℝ}
    (hrow : ∀ s ∈ Ioo (0 : ℝ) (T : ℝ),
      Tendsto (fun n ↦ ∫ ω, bermudanPremiumStep p W stock (δ n) (N n) s ω ∂μ)
        atTop (𝓝 (g s))) :
    Tendsto (fun n ↦ ∫ q, Function.uncurry (bermudanPremiumStep p W stock (δ n) (N n)) q
      ∂((volume.restrict (Ioo (0 : ℝ) (T : ℝ))).prod μ))
      atTop (𝓝 (∫ s in Ioo (0 : ℝ) (T : ℝ), g s)) := by
  let ν := volume.restrict (Ioo (0 : ℝ) (T : ℝ))
  let f (n : ℕ) (s : ℝ) := ∫ ω, bermudanPremiumStep p W stock (δ n) (N n) s ω ∂μ
  have hM n : Measurable (f n) :=
    (measurable_bermudanPremiumStep p W hm stock (δ n) (N n)).stronglyMeasurable.integral_prod_right'.measurable
  have hB n s : ‖f n s‖ ≤ p.strike * p.rate := by
    calc
      _ ≤ ∫ ω, ‖bermudanPremiumStep p W stock (δ n) (N n) s ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω, p.strike * p.rate ∂μ := by
        refine integral_mono (integrable_bermudanPremiumAtIndex p μ W hm hs (δ n) (N n)
          (floorGridIndex (δ n) s)).norm (integrable_const _) ?_
        intro ω
        obtain ⟨hlo, hhi⟩ := bermudanPremiumStep_bounds p W hs (δ n) (N n) s ω
        exact (Real.norm_of_nonneg hlo).trans_le hhi
      _ = _ := by simp
  have hi : Integrable (fun _ : ℝ ↦ p.strike * p.rate) ν :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hdct := tendsto_integral_of_dominated_convergence (μ := ν) (F := f)
    (fun _ ↦ p.strike * p.rate) (fun n ↦ (hM n).aestronglyMeasurable) hi
    (fun n ↦ Eventually.of_forall (hB n)) (ae_restrict_of_forall_mem measurableSet_Ioo hrow)
  have hEq n : (∫ q, Function.uncurry (bermudanPremiumStep p W stock (δ n) (N n)) q ∂ν.prod μ) =
      ∫ s, f n s ∂ν := by
    have hn := integrable_bermudanPremiumStep p μ W hm hs (hδ n) (N n)
    rw [hN n] at hn
    exact integral_prod _ hn
  change Tendsto (fun n ↦ ∫ q, Function.uncurry (bermudanPremiumStep p W stock (δ n) (N n)) q
    ∂ν.prod μ) atTop (𝓝 (∫ s, g s ∂ν))
  exact hdct.congr' (Eventually.of_forall fun n ↦ (hEq n).symm)

/-- A limit of the row expectations identifies the limit of the finite-grid
price as the European payoff plus the limiting continuous premium. -/
theorem tendsto_bermudanPrice_of_premiumStep_rows
    (p : Dividends.Parameters) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) (hm : ∀ t, StronglyMeasurable (W t))
    {stock : ℝ} (hs : 0 ≤ stock) {δ : ℕ → ℝ≥0} {N : ℕ → ℕ} {T : ℝ≥0}
    (hδ : ∀ n, 0 < δ n) (hN : ∀ n, gridDate (δ n) (N n) = T) {g : ℝ → ℝ}
    (hrow : ∀ s ∈ Ioo (0 : ℝ) (T : ℝ),
      Tendsto (fun n ↦ ∫ ω, bermudanPremiumStep p W stock (δ n) (N n) s ω ∂μ)
        atTop (𝓝 (g s))) :
    Tendsto (fun n ↦ bermudanPrice p (δ n) (N n) stock) atTop
      (𝓝 ((∫ ω, discountedPutPayoff p W stock (fun _ ↦ T) ω ∂μ) +
        ∫ s in Ioo (0 : ℝ) (T : ℝ), g s)) := by
  refine (tendsto_const_nhds.add (tendsto_integral_bermudanPremiumStep_of_rows
    p μ W hm hs hδ hN hrow)).congr' (Eventually.of_forall fun n ↦ ?_)
  have he := bermudanPrice_eq_european_add_premiumStep p μ W hW hm hs (hδ n) (N n)
  rw [hN n] at he
  exact he.symm

end AmericanPut.Stochastic
