import AmericanPut.Analysis.HeatGaussian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Growth bounds for the normalized premium price

The Gaussian price formula is nonnegative and its original stock-unit value
is bounded by the strike. This gives the exponential spatial growth required
to apply the moving-boundary heat maximum principle.
-/

namespace AmericanPut

open MeasureTheory ProbabilityTheory Set

theorem heatPremiumPut_nonneg {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (X : ℝ) :
    0 ≤ heatPremiumPut p b t X := by
  rw [heatPremiumPut_eq_heatPotential hb ht]
  have hk : 0 ≤ 1 - rho p ^ 2 := by
    have h := mul_pos (one_add_rho_pos p) (one_sub_rho_pos p)
    nlinarith only [h]
  apply add_nonneg (integral_nonneg fun _ ↦ mul_nonneg (heatPayoff_nonneg _ _ _) (heatGaussian_nonneg _ _))
  apply mul_nonneg hk
  apply intervalIntegral.integral_nonneg ht.le
  intro s _
  exact mul_nonneg (Real.exp_pos _).le
    (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (heatGaussian_nonneg _ _))

private theorem premiumPut_le_strike {p : Parameters} {b : ℝ → ℝ}
    {stock t : ℝ} (hstock : 0 ≤ stock) (ht : 0 ≤ t) : premiumPut p b stock t ≤ p.strike := by
  have hEu : europeanPut p stock t ≤ p.strike * Real.exp (-p.rate * t) := by
    unfold europeanPut
    have hK : 0 ≤ p.strike * Real.exp (-p.rate * t) := mul_nonneg p.strike_pos.le (Real.exp_pos _).le
    exact (sub_le_self _ (mul_nonneg hstock (cdf_nonneg _ _))).trans
      (mul_le_of_le_one_right hK (cdf_le_one _ _))
  let f := fun τ : ℝ ↦ Real.exp (-p.rate * τ) * normalCDF (-d₂ p stock (b (t - τ)) τ)
  have hF : (∫ τ in (0 : ℝ)..t, f τ) ≤ ∫ τ in (0 : ℝ)..t, Real.exp (-p.rate * τ) := by
    by_cases hi : IntervalIntegrable f volume 0 t
    · have hg : Continuous (fun τ : ℝ ↦ Real.exp (-p.rate * τ)) := by fun_prop
      exact intervalIntegral.integral_mono_on ht hi (hg.intervalIntegrable _ _) fun τ _ ↦
        mul_le_of_le_one_right (Real.exp_pos _).le (cdf_le_one _ _)
    · rw [intervalIntegral.integral_undef hi]
      exact intervalIntegral.integral_nonneg ht fun τ _ ↦ (Real.exp_pos _).le
  have hE : (∫ τ in (0 : ℝ)..t, Real.exp (-p.rate * τ)) = (1 - Real.exp (-p.rate * t)) / p.rate := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_one]
    rw [integral_exp_mul_complex (neg_ne_zero.mpr (by exact_mod_cast p.rate_pos.ne'))]
    simp
    ring
  unfold premiumPut
  calc
    _ ≤ p.strike * Real.exp (-p.rate * t) +
        p.rate * p.strike * ((1 - Real.exp (-p.rate * t)) / p.rate) :=
      add_le_add hEu (mul_le_mul_of_nonneg_left (hF.trans_eq hE) (mul_nonneg p.rate_pos.le p.strike_pos.le))
    _ = p.strike := by
      field_simp [p.rate_pos.ne']
      ring

theorem heatPremiumPut_le_exp {p : Parameters} (b : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (X : ℝ) :
    heatPremiumPut p b t X ≤ Real.exp (t + rho p * X) := by
  unfold heatPremiumPut
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  exact (div_le_one p.strike_pos).2
    (premiumPut_le_strike (heatStock_pos p X).le (div_nonneg ht (timeScale_pos p).le))

theorem heatPayoff_le_exp (p : Parameters) (t X : ℝ) :
    heatPayoff p t X ≤ Real.exp (t + rho p * X) := by
  unfold heatPayoff
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (max_le (sub_le_self _ (Real.exp_pos _).le) zero_le_one)

theorem heatPremiumPut_sub_payoff_growth {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) (X : ℝ) :
    |heatPremiumPut p b t X - heatPayoff p t X| ≤ Real.exp T * Real.exp (|rho p| * |X|) := by
  have hpay := heatPayoff_le_exp p t X
  have hprice := heatPremiumPut_le_exp (p := p) b ht.le X
  have hdiff : |heatPremiumPut p b t X - heatPayoff p t X| ≤ Real.exp (t + rho p * X) :=
    abs_le.mpr ⟨by linarith [heatPremiumPut_nonneg hb ht X], by linarith [heatPayoff_nonneg p t X]⟩
  refine hdiff.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  exact add_le_add htT ((le_abs_self _).trans_eq (abs_mul _ _))

end AmericanPut
