import AmericanPut.Analysis.HalfPowerRemainder
import AmericanPut.Analysis.PowerSeriesTransfer
import AmericanPut.Analysis.SmoothedCut
import AmericanPut.Analysis.TimeSubstitution
import AmericanPut.Analysis.WatsonEstimate
import AmericanPut.Formal.Asymptotic

/-!
# Watson's lemma for a convergent half-power kernel

Integrate the Taylor polynomial on a finite cut and use the first omitted
power to bound the remainder. Replacing each finite monomial integral by its
Gamma multiple contributes only an exponentially small tail.
-/

open Asymptotics Filter Finset MeasureTheory PowerSeries Set
open scoped Interval PowerSeries Topology

namespace AmericanPut.Formal

/-- Laplace integration on a finite cut. -/
noncomputable def finiteCutLaplace (f : ℝ → ℂ) (L t : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..L, Complex.exp (-(t : ℂ) * x) * f x

/-- A finite-cut jet is the Laplace integral of the corresponding shifted kernel. -/
theorem finiteCutIntegral_eq_shiftJet_laplace (D : ℝ → ℂ) (m : ℕ) (L t : ℝ) :
    finiteCutIntegral D m L t = finiteCutLaplace (AmericanPut.shiftJet m 0 D) L t := by
  unfold finiteCutIntegral finiteCutLaplace
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [shiftJet, Nat.cast_zero, sub_zero]
  rw [show -(t : ℂ) * x = -(x : ℂ) * t by ring]
  ring

private theorem sqrt_pow_eq_rpow (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x) ^ j = x ^ ((j : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx, show (1 / 2 : ℝ) * j = j / 2 by ring]

/-- The infinite-ray Laplace moment of a term at half-power index `j + 2`. -/
noncomputable def halfPowerMoment (a : ℂ⟦X⟧) (j : ℕ) (t : ℝ) : ℂ :=
  coeff (j + 2) a * ((t ^ (-((j : ℝ) / 2 + 1)) * Real.Gamma ((j : ℝ) / 2 + 1) : ℝ) : ℂ)

/-- The tail bound for one half-power monomial when its cut is removed. -/
noncomputable def halfPowerMomentTail (a : ℂ⟦X⟧) (j : ℕ) (L t : ℝ) : ℝ :=
  ‖coeff (j + 2) a‖ * (Real.exp (-(t / 2) * L) *
    ((t / 2) ^ (-((j : ℝ) / 2 + 1)) * Real.Gamma ((j : ℝ) / 2 + 1)))

/-- A finite truncation of the Laplace integral has the expected Gamma coefficients
and a quantitative power error, plus the finite sum of exponentially small monomial
tails. -/
theorem HasHalfPowerExpansion.finiteCutLaplace_error {f : ℝ → ℂ} {a : ℂ⟦X⟧} {r L : ℝ}
    (h : HasHalfPowerExpansion f a r) (hL : L ∈ Ioo 0 r) (hf : ContinuousOn f (Icc 0 L)) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t > 0,
      ‖finiteCutLaplace f L t - ∑ j ∈ range (N + 1), halfPowerMoment a j t‖ ≤
      C * (t ^ (-(((N + 1 : ℕ) : ℝ) / 2 + 1)) * Real.Gamma (((N + 1 : ℕ) : ℝ) / 2 + 1)) +
        ∑ j ∈ range (N + 1), halfPowerMomentTail a j L t := by
  obtain ⟨C, hC, hrem⟩ := h.truncation_remainder hL N
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  let e (x : ℝ) := Complex.exp (-(t : ℂ) * x)
  let term (j : ℕ) (x : ℝ) := coeff (j + 2) a * (Real.sqrt x : ℂ) ^ j
  let cutTerm (j : ℕ) := ∫ x in (0 : ℝ)..L, e x * term j x
  let g (x : ℝ) := f x - ∑ j ∈ range (N + 1), term j x
  have hF : IntervalIntegrable (fun x ↦ e x * f x) volume 0 L :=
    ((show Continuous e by unfold e; fun_prop).continuousOn.mul hf).intervalIntegrable_of_Icc hL.1.le
  have hterm (j : ℕ) : IntervalIntegrable (fun x ↦ e x * term j x) volume 0 L := by
    exact (show Continuous (fun x ↦ e x * term j x) by unfold e term; fun_prop).intervalIntegrable _ _
  have hsumI : IntervalIntegrable (fun x ↦ ∑ j ∈ range (N + 1), e x * term j x) volume 0 L :=
    by
      have heq : (∑ j ∈ range (N + 1), fun x ↦ e x * term j x) =
          fun x ↦ ∑ j ∈ range (N + 1), e x * term j x := by
        funext x
        exact Finset.sum_apply x _ _
      rw [← heq]
      exact IntervalIntegrable.sum (range (N + 1)) (fun j _ ↦ hterm j)
  have hcut : (∫ x in (0 : ℝ)..L, e x * g x) = finiteCutLaplace f L t - ∑ j ∈ range (N + 1), cutTerm j := by
    unfold cutTerm finiteCutLaplace
    rw [← intervalIntegral.integral_finsetSum (fun j _ ↦ hterm j), ← intervalIntegral.integral_sub hF hsumI]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [g, mul_sub, mul_sum, e]
  have hsplit : finiteCutLaplace f L t - ∑ j ∈ range (N + 1), halfPowerMoment a j t =
      (∫ x in (0 : ℝ)..L, e x * g x) + ∑ j ∈ range (N + 1), (cutTerm j - halfPowerMoment a j t) := by
    rw [hcut, sum_sub_distrib]
    ring
  have hG : ‖∫ x in (0 : ℝ)..L, e x * g x‖ ≤ C *
      (t ^ (-(((N + 1 : ℕ) : ℝ) / 2 + 1)) * Real.Gamma (((N + 1 : ℕ) : ℝ) / 2 + 1)) := by
    exact norm_laplace_cut_error_le (a := ((N + 1 : ℕ) : ℝ) / 2)
      ((neg_lt_zero.mpr zero_lt_one).trans_le (by positivity))
      hL.1.le ht hC (fun x hx ↦ hrem x ⟨hx.1.le, hx.2⟩)
  have hTail (j : ℕ) : ‖cutTerm j - halfPowerMoment a j t‖ ≤ halfPowerMomentTail a j L t := by
    unfold cutTerm term halfPowerMoment halfPowerMomentTail e
    have hEq : (∫ x in (0 : ℝ)..L, Complex.exp (-(t : ℂ) * x) * (coeff (j + 2) a * (Real.sqrt x : ℂ) ^ j)) =
        ∫ x in (0 : ℝ)..L, Complex.exp (-(t : ℂ) * x) * (coeff (j + 2) a * (x ^ ((j : ℝ) / 2) : ℝ)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hL.1.le] at hx
      rw [← Complex.ofReal_pow, sqrt_pow_eq_rpow j hx.1]
    rw [hEq]
    exact norm_finite_laplaceMonomial_sub_le _ (a := (j : ℝ) / 2)
      ((neg_lt_zero.mpr zero_lt_one).trans_le (by positivity)) hL.1.le ht
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hG
    ((norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ hTail j)))

private theorem halfPowerMomentTail_isBigO (a : ℂ⟦X⟧) (j : ℕ) {L : ℝ} (hL : 0 < L) (s : ℝ) :
    (fun t ↦ halfPowerMomentTail a j L t) =O[atTop] fun t ↦ t ^ s := by
  let C := ‖coeff (j + 2) a‖ * Real.Gamma ((j : ℝ) / 2 + 1)
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (Real.Gamma_pos_of_pos (by positivity)).le
  have hExp := (isLittleO_exp_neg_mul_rpow_atTop (show 0 < L / 2 by positivity) s).isBigO
      |>.const_mul_left C
  refine (IsBigO.of_bound 1 ?_).trans hExp
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  have ht' : 1 ≤ t / 2 := by linarith
  have ht₀ : 0 ≤ t / 2 := zero_le_one.trans ht'
  have hpow : (t / 2) ^ (-((j : ℝ) / 2 + 1)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht' (neg_nonpos.mpr (by positivity))
  have htail : halfPowerMomentTail a j L t =
      (C * Real.exp (-(L / 2) * t)) * (t / 2) ^ (-((j : ℝ) / 2 + 1)) := by
    unfold halfPowerMomentTail C
    rw [show -(t / 2) * L = -(L / 2) * t by ring]
    ring
  have hcExp : 0 ≤ C * Real.exp (-(L / 2) * t) := mul_nonneg hC (Real.exp_nonneg _)
  rw [htail, Real.norm_of_nonneg (mul_nonneg hcExp (Real.rpow_nonneg ht₀ _)),
    Real.norm_of_nonneg hcExp, one_mul]
  exact mul_le_of_le_one_right hcExp hpow

/-- The finite-cut Watson error after retaining `N + 1` half-power terms. -/
theorem HasHalfPowerExpansion.finiteCutLaplace_isBigO {f : ℝ → ℂ} {a : ℂ⟦X⟧} {r L : ℝ}
    (h : HasHalfPowerExpansion f a r) (hL : L ∈ Ioo 0 r) (hf : ContinuousOn f (Icc 0 L)) (N : ℕ) :
    (fun t ↦ finiteCutLaplace f L t - ∑ j ∈ range (N + 1), halfPowerMoment a j t)
      =O[atTop] fun t ↦ t ^ (-(((N + 1 : ℕ) : ℝ) / 2 + 1)) := by
  obtain ⟨C, hC, hbound⟩ := h.finiteCutLaplace_error hL hf N
  let b : ℝ := (((N + 1 : ℕ) : ℝ) / 2 + 1)
  have hb : 0 < b := by dsimp [b]; positivity
  let B (t : ℝ) := C * (t ^ (-b) * Real.Gamma b)
  let T (t : ℝ) := ∑ j ∈ range (N + 1), halfPowerMomentTail a j L t
  have hB : B =O[atTop] fun t ↦ t ^ (-b) := by
    refine ((isBigO_refl (fun t : ℝ ↦ t ^ (-b)) atTop).const_mul_left (C * Real.Gamma b)).congr_left
      (fun t ↦ ?_)
    dsimp only [B]
    ring
  have hsum (s : Finset ℕ) : (fun t ↦ ∑ j ∈ s, halfPowerMomentTail a j L t) =O[atTop]
      fun t ↦ t ^ (-b) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [sum_empty] using (isBigO_zero (fun t : ℝ ↦ t ^ (-b)) atTop)
    | insert j s hj ih =>
      simpa only [sum_insert hj] using (halfPowerMomentTail_isBigO a j hL.1 (-b)).add ih
  refine (IsBigO.of_bound 1 ?_).trans (hB.add (hsum (range (N + 1))))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hT : 0 ≤ T t := by
    refine sum_nonneg fun j _ ↦ ?_
    unfold halfPowerMomentTail
    positivity
  have hB₀ : 0 ≤ B t := mul_nonneg hC
    (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.Gamma_pos_of_pos hb).le)
  rw [Real.norm_of_nonneg (add_nonneg hB₀ hT), one_mul]
  exact hbound t ht

private theorem inv_sq_rpow_neg (h s : ℝ) (hh : 0 < h) :
    ((h ^ 2)⁻¹ : ℝ) ^ (-s) = h ^ (2 * s) := by
  rw [Real.inv_rpow (sq_nonneg _), Real.rpow_neg (sq_nonneg _), inv_inv,
    ← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le, Nat.cast_ofNat]

private theorem halfPowerMoment_inv_sq (a : ℂ⟦X⟧) (j : ℕ) {h : ℝ} (hh : 0 < h) :
    halfPowerMoment a j ((h ^ 2)⁻¹) = coeff (j + 2) (formalLaplace a) * (h : ℂ) ^ (j + 2) := by
  have he : halfExponent (j + 2) = (((j : ℝ) / 2 + 1 : ℝ) : ℂ) := by
    simp only [halfExponent, Nat.cast_add, Nat.cast_ofNat, Complex.ofReal_add, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
    ring
  rw [halfPowerMoment, inv_sq_rpow_neg _ _ hh, show 2 * ((j : ℝ) / 2 + 1) = (j + 2 : ℕ) by push_cast; ring,
    Real.rpow_natCast, coeff_formalLaplace, gammaWeight, he, Complex.Gamma_ofReal, Complex.ofReal_mul,
    Complex.ofReal_pow]
  ring

private theorem truncEval_eq_sum (a : ℂ⟦X⟧) (n : ℕ) (h : ℝ) :
    truncEval n a h = ∑ j ∈ range (n + 1), coeff j a * (h : ℂ) ^ j := by
  change (trunc (n + 1) a).eval₂ (RingHom.id ℂ) (h : ℂ) = _
  rw [eval₂_trunc_eq_sum_range]
  rfl

private theorem truncEval_formalLaplace_shift (a : ℂ⟦X⟧) (ha₁ : coeff 1 a = 0) (N : ℕ) {h : ℝ} (hh : 0 < h) :
    truncEval (N + 2) (formalLaplace a) h = ∑ j ∈ range (N + 1), halfPowerMoment a j ((h ^ 2)⁻¹) := by
  rw [truncEval_eq_sum, show N + 2 + 1 = 2 + (N + 1) by omega, sum_range_add]
  have hinit : (∑ j ∈ range 2, coeff j (formalLaplace a) * (h : ℂ) ^ j) = 0 := by
    simp [sum_range_succ, ha₁]
  rw [hinit, zero_add]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [halfPowerMoment_inv_sq a j hh, add_comm 2 j]

/-- Watson's lemma for an ordinary half-power kernel on a finite cut, expressed as
an asymptotic series in the inverse square root of time. -/
theorem HasHalfPowerExpansion.finiteCutLaplace_hasAsymptoticSeries {f : ℝ → ℂ} {a : ℂ⟦X⟧} {r L : ℝ}
    (h : HasHalfPowerExpansion f a r) (hL : L ∈ Ioo 0 r) (hf : ContinuousOn f (Icc 0 L)) :
    HasAsymptoticSeries (fun u ↦ finiteCutLaplace f L ((u ^ 2)⁻¹)) (formalLaplace a) := by
  have ha₁ : coeff 1 a = 0 := h.1 1 (by decide)
  have hbig (n : ℕ) :
      (fun u ↦ finiteCutLaplace f L ((u ^ 2)⁻¹) - truncEval (n + 2) (formalLaplace a) u)
        =O[𝓝[>] (0 : ℝ)] fun u ↦ (u : ℂ) ^ (n + 2 + 1) := by
    have hbig' := (h.finiteCutLaplace_isBigO hL hf n).comp_tendsto Analysis.tendsto_inverse_square_time
    simp only [← Complex.ofReal_pow, Complex.isBigO_ofReal_right]
    refine hbig'.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
      simp only [Function.comp_apply, truncEval_formalLaplace_shift a ha₁ n hu]
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
      simp only [Function.comp_apply]
      rw [inv_sq_rpow_neg _ _ hu, ← Real.rpow_natCast,
        show 2 * (((n + 1 : ℕ) : ℝ) / 2 + 1) = (n + 2 + 1 : ℕ) by push_cast; ring]
  refine HasAsymptoticSeries.of_isBigO_succ fun N ↦ ?_
  rcases Nat.lt_or_ge N 2 with hN | hN
  · have hz : ∀ u, truncEval N (formalLaplace a) u = 0 := by
      intro u
      rw [truncEval_eq_sum]
      refine sum_eq_zero fun j hj ↦ ?_
      have hj' := mem_range.mp hj
      have hj'' : j = 0 ∨ j = 1 := by omega
      rcases hj'' with rfl | rfl <;> simp [ha₁]
    have htwo (u : ℝ) : truncEval 2 (formalLaplace a) u =
        coeff 2 (formalLaplace a) * (u : ℂ) ^ 2 := by
      rw [truncEval_eq_sum]
      simp [sum_range_succ, ha₁]
    have hpoly : (fun u : ℝ ↦ truncEval 2 (formalLaplace a) u) =O[𝓝[>] (0 : ℝ)]
        fun u ↦ (u : ℂ) ^ 2 := by
      simpa only [htwo] using (isBigO_refl (fun u : ℝ ↦ (u : ℂ) ^ 2) (𝓝[>] (0 : ℝ)))
        |>.const_mul_left (coeff 2 (formalLaplace a))
    have ho (j : ℕ) (hj : N + 1 ≤ j) : (fun u : ℝ ↦ (u : ℂ) ^ j) =O[𝓝[>] (0 : ℝ)]
        fun u ↦ (u : ℂ) ^ (N + 1) := by
      have hzero : Tendsto (fun u : ℝ ↦ (u : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      rcases lt_or_eq_of_le hj with hj' | rfl
      · exact ((isLittleO_pow_pow (𝕜 := ℂ) hj').comp_tendsto hzero).isBigO
      · exact isBigO_refl _ _
    have hadd := ((hbig 0).trans (ho 3 (by omega))).add (hpoly.trans (ho 2 (by omega)))
    refine hadd.congr (fun u ↦ ?_) (fun _ ↦ rfl)
    rw [hz, sub_zero, sub_add_cancel]
  · simpa only [Nat.sub_add_cancel hN] using hbig (N - 2)

/-- Adding an exponentially small error to the cut integral preserves its complete
Watson expansion. -/
theorem HasHalfPowerExpansion.hasAsymptoticSeries_of_finiteCut_exp_error
    {f g : ℝ → ℂ} {a : ℂ⟦X⟧} {r L δ C : ℝ}
    (h : HasHalfPowerExpansion f a r) (hL : L ∈ Ioo 0 r) (hf : ContinuousOn f (Icc 0 L))
    (hδ : 0 < δ) (herr : ∀ t ≥ 2, ‖g t - finiteCutLaplace f L t‖ ≤ C * Real.exp (-δ * t)) :
    HasAsymptoticSeries (fun u ↦ g ((u ^ 2)⁻¹)) (formalLaplace a) := by
  have hbig : (fun t ↦ g t - finiteCutLaplace f L t) =O[atTop] fun t ↦ Real.exp (-δ * t) := by
    refine IsBigO.of_bound C ((eventually_ge_atTop (2 : ℝ)).mono fun t ht ↦ ?_)
    simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using herr t ht
  intro N
  have hsmall' := (hbig.trans_isLittleO (isLittleO_exp_neg_mul_rpow_atTop hδ (-((N : ℝ) / 2))))
    |>.comp_tendsto Analysis.tendsto_inverse_square_time
  have hsmall : (fun u ↦ g ((u ^ 2)⁻¹) - finiteCutLaplace f L ((u ^ 2)⁻¹)) =o[𝓝[>] (0 : ℝ)]
      fun u ↦ (u : ℂ) ^ N := by
    simp only [← Complex.ofReal_pow, Complex.isLittleO_ofReal_right]
    refine hsmall'.congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
    simp only [Function.comp_apply]
    rw [inv_sq_rpow_neg _ _ hu, show 2 * ((N : ℝ) / 2) = N by ring, Real.rpow_natCast]
  refine (hsmall.add (h.finiteCutLaplace_hasAsymptoticSeries hL hf N)).congr_left ?_
  intro u
  ring

/-- Applying Watson's lemma to the cut kernel `(-x)^m D(x)` gives the `m`th raw
derivative of the common zeroth sector. -/
theorem HasHalfPowerExpansion.derivative_series_of_finiteCut_exp_error
    {D g : ℝ → ℂ} {a : ℂ⟦X⟧} {r L δ C : ℝ}
    (h : HasHalfPowerExpansion D a r) (hL : L ∈ Ioo 0 r) (hD : ContinuousOn D (Icc 0 L))
    (m : ℕ) (hδ : 0 < δ)
    (herr : ∀ t ≥ 2, ‖g t - finiteCutLaplace (AmericanPut.shiftJet m 0 D) L t‖ ≤ C * Real.exp (-δ * t)) :
    HasAsymptoticSeries (fun u ↦ g ((u ^ 2)⁻¹)) ((rawSectorDeriv 0)^[m] (formalLaplace a)) := by
  have hcont : ContinuousOn (AmericanPut.shiftJet m 0 D) (Icc 0 L) := by
    unfold AmericanPut.shiftJet
    have hpoly : Continuous (fun x : ℝ ↦ (-(x : ℂ) - (0 : ℕ)) ^ m) := by fun_prop
    exact hpoly.continuousOn.mul hD
  rw [← formalLaplace_shifted_monomial 0 m a (h.1 0 (by decide))]
  exact (h.shiftJet m 0).hasAsymptoticSeries_of_finiteCut_exp_error hL hcont hδ herr

/-- Exponentially accurate finite-cut inversion for every derivative yields the
full formal derivative jet of the initial sector. -/
theorem HasHalfPowerExpansion.iteratedDeriv_series_of_finiteCut_error
    {D f : ℝ → ℂ} {a : ℂ⟦X⟧} {r L δ : ℝ} (h : HasHalfPowerExpansion D a r)
    (hL : L ∈ Ioo 0 r) (hD : ContinuousOn D (Icc 0 L)) (hδ : 0 < δ)
    (herr : ∀ m : ℕ, ∃ C : ℝ, ∀ t ≥ 2,
      ‖iteratedDeriv m f t - finiteCutIntegral D m L t‖ ≤ C * Real.exp (-δ * t)) (m : ℕ) :
    HasAsymptoticSeries (fun u ↦ iteratedDeriv m f ((u ^ 2)⁻¹))
      ((rawSectorDeriv 0)^[m] (formalLaplace a)) := by
  obtain ⟨C, hC⟩ := herr m
  refine h.derivative_series_of_finiteCut_exp_error hL hD m hδ (C := C) fun t ht ↦ ?_
  have he : finiteCutLaplace (AmericanPut.shiftJet m 0 D) L t = finiteCutIntegral D m L t := by
    unfold finiteCutLaplace finiteCutIntegral
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [AmericanPut.shiftJet, Nat.cast_zero, sub_zero]
    rw [show -(t : ℂ) * x = -(x : ℂ) * t by ring]
    ring
  rw [he]
  exact hC t ht

end AmericanPut.Formal
