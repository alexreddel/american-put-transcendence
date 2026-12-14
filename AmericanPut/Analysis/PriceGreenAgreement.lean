import AmericanPut.Analysis.PriceGreenContinuation
import AmericanPut.Analysis.PriceLaplaceData
import AmericanPut.Analysis.PriceResolventChange

/-! # Agreement of the price continuation with its Laplace transform -/

namespace AmericanPut

open Complex Set

theorem priceGreenContinuation_eqOn_laplace {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {X M : ℝ} (hX : X < mu p) (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t)) :
    EqOn (priceGreenContinuation p b (mu p - X))
      (oneSidedLaplace (fun t ↦ (heatPremiumDifference p b t X : ℂ))) {s | 1 < s.re} := by
  have hsub : {s : ℂ | 1 < s.re} ⊆ slitHalfPlane 1 := by
    intro s hs
    have hs' : 1 < s.re := hs
    exact ⟨by change (-1 : ℝ) < s.re; linarith, Or.inl (zero_lt_one.trans hs')⟩
  refine eqOn_priceLaplace_of_eqOn_real hb X
    ((analyticOnNhd_priceGreenContinuation hb (sub_nonneg.mpr hX.le) hM hdecay).mono hsub)
    (fun s hs ↦ ?_)
  rw [priceGreenContinuation, complexSqrt_ofReal_nonneg (zero_lt_one.trans hs).le,
    laplace_heatPremiumDifference_dirichlet_reflected hb hs hX]
  rfl

/-- The bank traces in the original, unrotated Laplace coordinate. -/
noncomputable def priceInversionBank (p : Parameters) (b : ℝ → ℝ) (d : ℝ) (upper : Bool)
    (s : ℂ) : ℂ := priceGreenInRoot p b d (bankSqrt upper s)

theorem priceInversionBank_eq_rotated (p : Parameters) (b : ℝ → ℝ) (d : ℝ)
    (upper : Bool) (s : ℂ) :
    priceInversionBank p b d upper s = priceGreenBank p b d upper (gapBankArgument upper s) := by
  simp [priceInversionBank, priceGreenBank]

theorem priceInversionBank_eq_of_pos_im (p : Parameters) (b : ℝ → ℝ) (d : ℝ)
    {s : ℂ} (hs : 0 < s.im) :
    priceInversionBank p b d true s = priceGreenContinuation p b d s := by
  rw [priceInversionBank, priceGreenContinuation, bankSqrt_true_eq hs.le]

theorem priceInversionBank_eq_of_neg_im (p : Parameters) (b : ℝ → ℝ) (d : ℝ)
    {s : ℂ} (hs : s.im < 0) :
    priceInversionBank p b d false s = priceGreenContinuation p b d s := by
  rw [priceInversionBank, priceGreenContinuation, bankSqrt_false_eq hs]

theorem priceInversionBank_eq_ofReal (p : Parameters) (b : ℝ → ℝ) (d : ℝ) (upper : Bool)
    {s : ℝ} (hs : 0 ≤ s) : priceInversionBank p b d upper (s : ℂ) =
      priceGreenContinuation p b d (s : ℂ) := by
  rw [priceInversionBank_eq_rotated, priceGreenBank_nonneg_real p b d upper hs,
    priceGreenContinuation, complexSqrt_ofReal_nonneg hs]

end AmericanPut
