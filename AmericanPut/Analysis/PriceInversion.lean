import AmericanPut.Analysis.FiniteCutTail
import AmericanPut.Analysis.PriceCutTransfer
import AmericanPut.Analysis.PriceGreenAgreement
import AmericanPut.Analysis.PriceGreenBounds
import AmericanPut.Analysis.PriceGreenJump
import AmericanPut.Analysis.PriceTailRegularity

/-! # Finite-cut inversion of the fixed-stock price transform -/

namespace AmericanPut

open Analysis Complex Filter MeasureTheory Set
open scoped ContDiff Topology

private theorem priceUpperBank_continuousOn {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {d L M : ℝ} (hd : 0 ≤ d) (hL : L < 1) (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t)) :
    ContinuousOn (priceInversionBank p b d true) (Icc (-L) 2 ×ℂ Ici 0) := by
  refine ((continuousOn_priceGreenBank hb hd hM hdecay true).mono ?_).congr fun z _ ↦ ?_
  · intro z hz
    exact ⟨hz.2, by change -1 < z.re; linarith [hz.1.1]⟩
  · exact priceInversionBank_eq_rotated p b d true z

private theorem priceLowerBank_continuousOn {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {d L M : ℝ} (hd : 0 ≤ d) (hL : L < 1) (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t)) :
    ContinuousOn (priceInversionBank p b d false) (Icc (-L) 2 ×ℂ Iic 0) := by
  refine ((continuousOn_priceGreenBank hb hd hM hdecay false).comp continuous_neg.continuousOn
    (fun z hz ↦ ?_)).congr fun z _ ↦ priceInversionBank_eq_rotated p b d false z
  refine ⟨by simpa using hz.2, ?_⟩
  change -1 < (-(-z)).re
  rw [neg_neg]
  linarith [hz.1.1]

private theorem priceUpperBank_differentiableAt {p : Parameters} {b : ℝ → ℝ} {d : ℝ}
    (hF : AnalyticOnNhd ℂ (priceGreenContinuation p b d) (slitHalfPlane 1))
    {z : ℂ} (hz : -1 < z.re) (hi : 0 < z.im) : DifferentiableAt ℂ (priceInversionBank p b d true) z := by
  apply (hF z ⟨hz, Or.inr hi.ne'⟩).differentiableAt.congr_of_eventuallyEq
  have h : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_im).mem_nhds hi
  exact h.mono fun _ hw ↦ priceInversionBank_eq_of_pos_im p b d hw

private theorem priceLowerBank_differentiableAt {p : Parameters} {b : ℝ → ℝ} {d : ℝ}
    (hF : AnalyticOnNhd ℂ (priceGreenContinuation p b d) (slitHalfPlane 1))
    {z : ℂ} (hz : -1 < z.re) (hi : z.im < 0) : DifferentiableAt ℂ (priceInversionBank p b d false) z := by
  apply (hF z ⟨hz, Or.inr hi.ne⟩).differentiableAt.congr_of_eventuallyEq
  have h : ∀ᶠ w : ℂ in 𝓝 z, w.im < 0 :=
    (isOpen_lt continuous_im (continuous_const (y := (0 : ℝ)))).mem_nhds hi
  exact h.mono fun _ hw ↦ priceInversionBank_eq_of_neg_im p b d hw

set_option maxHeartbeats 800000 in
/-- The price jump and the Green continuation give derivative estimates for
the normalized fixed-stock price. -/
theorem hasPriceCutInversion_of_greenJump {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hA : AnalyticOnNhd ℝ b (Ioi 0))
    {X M : ℝ} (hX : X < mu p) (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t))
    (hJump : ∀ x ∈ Ico (0 : ℝ) 1,
      priceGreenBank p b (mu p - X) false (x : ℂ) - priceGreenBank p b (mu p - X) true (-(x : ℂ)) =
        (2 * Real.pi * I) * priceCutDensity p b X x) :
    HasPriceCutInversion p b X := by
  intro L hL n
  let d := mu p - X
  let upper := priceInversionBank p b d true
  let lower := priceInversionBank p b d false
  let F := priceGreenContinuation p b d
  let f (t : ℝ) := (heatPremiumDifference p b t X : ℂ)
  have hd : 0 ≤ d := sub_nonneg.mpr hX.le
  have hF := analyticOnNhd_priceGreenContinuation hb hd hM hdecay
  have hLap := priceGreenContinuation_eqOn_laplace hb hX hM hdecay
  obtain ⟨A, hA₀, hAb⟩ := norm_priceGreenBank_le hb hd hL.2 hM hdecay
  have hUg (z : ℂ) (hz : z ∈ Icc (-L) 2 ×ℂ Ici 0) : ‖upper z‖ ≤ A * (1 + |z.im|) ^ 0 := by
    rw [pow_zero, mul_one, show upper z = _ from priceInversionBank_eq_rotated p b d true z]
    exact hAb true z hz.2 hz.1.1
  have hLg (z : ℂ) (hz : z ∈ Icc (-L) 2 ×ℂ Iic 0) : ‖lower z‖ ≤ A * (1 + |z.im|) ^ 0 := by
    rw [pow_zero, mul_one, show lower z = _ from priceInversionBank_eq_rotated p b d false z]
    exact hAb false (-z) (by simpa using hz.2) (by simpa [gapBankArgument] using hz.1.1)
  have hJ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) L) :
      lower (-(x : ℂ)) - upper (-(x : ℂ)) = (2 * Real.pi * I) * priceCutDensity p b X x := by
    have hrot := priceInversionBank_eq_rotated p b d false (-(x : ℂ))
    have hl : lower (-(x : ℂ)) = priceGreenBank p b d false (x : ℂ) := by
      simpa only [gapBankArgument, Bool.false_eq_true, ite_false, neg_neg] using hrot
    rw [hl, show upper (-(x : ℂ)) = priceGreenBank p b d true (-(x : ℂ)) from
      priceInversionBank_eq_rotated p b d true _]
    exact hJump x ⟨hx.1, hx.2.trans_lt hL.2⟩
  have hAgree (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) : lower (x : ℂ) = upper (x : ℂ) :=
    (priceInversionBank_eq_ofReal p b d false hx.1).trans (priceInversionBank_eq_ofReal p b d true hx.1).symm
  have hLine (y : ℝ) : F ((2 : ℂ) + y * I) = oneSidedLaplace f (2 + y * I) :=
    hLap (show (2 : ℂ) + y * I ∈ {s : ℂ | 1 < s.re} from by
      change 1 < ((2 : ℂ) + y * I).re
      norm_num [mul_re])
  have hUeq (y : ℝ) (hy : 0 ≤ y) : upper ((2 : ℂ) + y * I) = oneSidedLaplace f (2 + y * I) := by
    refine Eq.trans ?_ (hLine y)
    rcases eq_or_lt_of_le hy with h | hy
    · subst y
      simpa using priceInversionBank_eq_ofReal p b d true (s := 2) (by norm_num)
    · exact priceInversionBank_eq_of_pos_im p b d (by simpa using hy)
  have hLeq (y : ℝ) (hy : y ≤ 0) : lower ((2 : ℂ) + y * I) = oneSidedLaplace f (2 + y * I) := by
    refine Eq.trans ?_ (hLine y)
    rcases lt_or_eq_of_le hy with hy | h
    · exact priceInversionBank_eq_of_neg_im p b d (by simpa using hy)
    · subst y
      simpa using priceInversionBank_eq_ofReal p b d false (s := 2) (by norm_num)
  obtain ⟨C, hC, herr⟩ := finiteCut_inversion_of_banks_on_tail hL.1.le (c := 2) (by norm_num) hA₀ 0
    (priceUpperBank_continuousOn hb hd hL.2 hM hdecay)
    (priceLowerBank_continuousOn hb hd hL.2 hM hdecay)
    (fun _ hz ↦ priceUpperBank_differentiableAt hF (by linarith [hz.1.1, hL.2]) hz.2)
    (fun _ hz ↦ priceLowerBank_differentiableAt hF (by linarith [hz.1.1, hL.2]) hz.2)
    hUg hLg hJ hAgree hUeq hLeq
    (Complex.continuous_ofReal.measurable.comp (measurable_heatPremiumDifference_time hb X))
    (continuousOn_heatPremiumDifference_time hb X)
    (integrable_dampedPositive_heatPremiumDifference hb (by norm_num) X)
    (heatPremiumDifference_tail_smooth hb hA hX) (heatPremiumDifference_tail_derivative_bound hb hX)
    (half_pos hL.1) n
  refine ⟨L / 2, half_pos hL.1, C, hC, ?_⟩
  filter_upwards [herr, heatPremiumDifference_tail_analytic hb hA hX] with t ht hAnalytic
  change ‖Complex.ofReal (iteratedDeriv n (fun u ↦ heatPremiumDifference p b u X) t) -
    finiteCutIntegral (priceCutDensity p b X) n L t‖ ≤ C * Real.exp (-(L / 2) * t)
  rw [← iteratedDeriv_ofReal_at hAnalytic n]
  simpa only [show L - L / 2 = L / 2 by ring] using ht

/-- The boundary gap equation gives the finite-cut estimates for the price. -/
theorem hasPriceCutInversion_of_gap_equation {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hA : AnalyticOnNhd ℝ b (Ioi 0))
    {X M : ℝ} (hX : X < mu p) (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t))
    (hEq : SatisfiesGapEquation p (extendedBoundaryGap p b)) : HasPriceCutInversion p b X := by
  refine hasPriceCutInversion_of_greenJump hb hA hX hM hdecay fun x hx ↦ ?_
  have hjump := priceGreenBanks_jump hb (sub_nonneg.mpr hX.le) hM hdecay hEq hx
  rw [gapBanksJump, ite_eq_left hx.1] at hjump
  have hnorm : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [mul_comm]
  exact (div_eq_iff hnorm).mp hjump

end AmericanPut
