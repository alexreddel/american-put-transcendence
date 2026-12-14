import AmericanPut.Analysis.Normalization
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The real heat kernel and Gaussian pricing integrals

In the normalized space and maturity variables, the heat kernel has variance
`2t`. Completing the square gives its exponential moments and the Gaussian
tail integrals that appear in the exercise premium.
-/

namespace AmericanPut

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- One-dimensional heat kernel, with spatial variance `2t`. -/
noncomputable def heatGaussian (t X : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(X ^ 2) / (4 * t))

theorem heatGaussian_eq_gaussianPDFReal {t : ℝ} (ht : 0 ≤ t) (m X : ℝ) :
    heatGaussian t (X - m) = gaussianPDFReal m (Real.toNNReal (2 * t)) X := by
  rw [heatGaussian, gaussianPDFReal_def, Real.coe_toNNReal _ (mul_nonneg (by norm_num) ht)]
  simp only [neg_div]
  ring_nf

theorem heatGaussian_nonneg (t X : ℝ) : 0 ≤ heatGaussian t X := by
  unfold heatGaussian
  positivity

theorem heatGaussian_neg (t X : ℝ) : heatGaussian t (-X) = heatGaussian t X := by
  simp [heatGaussian]

theorem integral_heatGaussian {t : ℝ} (ht : 0 < t) (m : ℝ) :
    (∫ X : ℝ, heatGaussian t (X - m)) = 1 := by
  simp_rw [heatGaussian_eq_gaussianPDFReal ht.le]
  apply integral_gaussianPDFReal_eq_one
  exact (Real.toNNReal_pos.mpr (by positivity)).ne'

/-- Exponential tilting translates the Gaussian centre by `2zt`. -/
theorem heatGaussian_exp_mul {t : ℝ} (ht : 0 < t) (z X m : ℝ) :
    Real.exp (z * X) * heatGaussian t (X - m) =
      Real.exp (z * m + z ^ 2 * t) * heatGaussian t (X - (m + 2 * z * t)) := by
  unfold heatGaussian
  rw [mul_left_comm (Real.exp (z * X)), mul_left_comm (Real.exp (z * m + z ^ 2 * t)),
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  field_simp [ht.ne']
  ring

theorem integrable_exp_mul_heatGaussian {t : ℝ} (ht : 0 < t) (z m : ℝ) :
    Integrable (fun X ↦ Real.exp (z * X) * heatGaussian t (X - m)) := by
  simp_rw [heatGaussian_exp_mul ht z, heatGaussian_eq_gaussianPDFReal ht.le]
  exact (integrable_gaussianPDFReal _ _).const_mul _

theorem integral_exp_mul_heatGaussian {t : ℝ} (ht : 0 < t) (z m : ℝ) :
    (∫ X : ℝ, Real.exp (z * X) * heatGaussian t (X - m)) = Real.exp (z * m + z ^ 2 * t) := by
  simp_rw [heatGaussian_exp_mul ht z, integral_const_mul, integral_heatGaussian ht, mul_one]

/-- A spatial upper tail of the heat kernel is a standard-normal CDF. -/
theorem integral_heatGaussian_Ici {t : ℝ} (ht : 0 < t) (m c : ℝ) :
    (∫ X in Ici c, heatGaussian t (X - m)) = normalCDF ((m - c) / Real.sqrt (2 * t)) := by
  let s := Real.sqrt (2 * t)
  let v : ℝ≥0 := Real.toNNReal (2 * t)
  have ht' : 0 < 2 * t := by positivity
  have hs : 0 < s := Real.sqrt_pos.mpr ht'
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr ht').ne'
  have hvar : v / NNReal.mk (s ^ 2) (sq_nonneg _) = 1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_one, Real.sq_sqrt ht'.le,
      show (v : ℝ) = 2 * t from Real.coe_toNNReal _ ht'.le]
    exact div_self ht'.ne'
  have hm₁ : Measurable (fun X : ℝ ↦ m - X) := by fun_prop
  have hm₂ : Measurable (fun X : ℝ ↦ X / s) := by fun_prop
  have hmap : (gaussianReal m v).map (fun X : ℝ ↦ (m - X) / s) = gaussianReal 0 1 := by
    rw [show (fun X : ℝ ↦ (m - X) / s) = (fun X ↦ X / s) ∘ (fun X ↦ m - X) from rfl,
      ← Measure.map_map hm₂ hm₁, gaussianReal_map_const_sub, sub_self, gaussianReal_map_div_const,
      zero_div, hvar]
  have hpre : (fun X : ℝ ↦ (m - X) / s) ⁻¹' Iic ((m - c) / s) = Ici c := by
    ext X
    change (m - X) / s ≤ (m - c) / s ↔ c ≤ X
    rw [div_le_div_iff_of_pos_right hs]
    constructor <;> intro hh <;> linarith
  have hm : Measurable (fun X : ℝ ↦ (m - X) / s) := hm₂.comp hm₁
  simp_rw [heatGaussian_eq_gaussianPDFReal ht.le]
  unfold normalCDF
  rw [cdf_eq_real, ← hmap, Measure.real, Measure.map_apply hm measurableSet_Iic,
    hpre, gaussianReal_apply_eq_integral m hv, ENNReal.toReal_ofReal]
  exact integral_nonneg (gaussianPDFReal_nonneg _ _)

theorem integral_exp_mul_heatGaussian_Ici {t : ℝ} (ht : 0 < t) (z m c : ℝ) :
    (∫ X in Ici c, Real.exp (z * X) * heatGaussian t (X - m)) =
      Real.exp (z * m + z ^ 2 * t) * normalCDF ((m + 2 * z * t - c) / Real.sqrt (2 * t)) := by
  simp_rw [heatGaussian_exp_mul ht z, integral_const_mul, integral_heatGaussian_Ici ht]

/-- Stock price expressed in the reflected logarithmic space coordinate. -/
noncomputable def heatStock (p : Parameters) (X : ℝ) : ℝ :=
  p.strike * Real.exp (-(1 + rho p) * X)

theorem heatStock_pos (p : Parameters) (X : ℝ) : 0 < heatStock p X :=
  mul_pos p.strike_pos (Real.exp_pos _)

@[simp] theorem heatStock_zero (p : Parameters) : heatStock p 0 = p.strike := by
  simp [heatStock]

theorem heatStock_logBoundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 ≤ t) :
    heatStock p (logBoundary p b t) = b (t / timeScale p) := by
  have hτ := div_nonneg ht (timeScale_pos p).le
  have hR := div_pos (boundary_pos_of_nonneg hb hτ) p.strike_pos
  have he : -(1 + rho p) * logBoundary p b t = Real.log (b (t / timeScale p) / p.strike) := by
    unfold logBoundary
    field_simp [(one_add_rho_pos p).ne']
  rw [heatStock, he, Real.exp_log hR, mul_comm, div_mul_cancel₀ _ p.strike_pos.ne']

theorem rate_div_timeScale (p : Parameters) : p.rate / timeScale p = 1 - rho p ^ 2 := by
  let D := p.volatility ^ 2 + 2 * p.rate
  have hD : 0 < D := by dsimp [D]; positivity [p.rate_pos]
  change p.rate / (D ^ 2 / (8 * p.volatility ^ 2)) =
    1 - ((p.volatility ^ 2 - 2 * p.rate) / D) ^ 2
  rw [div_div_eq_mul_div]
  field_simp [hD.ne']
  dsimp [D]
  ring

private theorem volatility_mul_sqrt_scaled {p : Parameters} {t : ℝ} (ht : 0 < t) :
    p.volatility * Real.sqrt (t / timeScale p) = (1 + rho p) * Real.sqrt (2 * t) := by
  have hp := p.volatility_pos
  have hD : 0 < p.volatility ^ 2 + 2 * p.rate := by positivity [p.rate_pos]
  have hτ : 0 < t / timeScale p := div_pos ht (timeScale_pos p)
  have ht' : 0 < 2 * t := by positivity
  have hd₁ := mul_pos hp (Real.sqrt_pos.mpr hτ)
  have hd₂ := mul_pos (one_add_rho_pos p) (Real.sqrt_pos.mpr ht')
  have hs : (p.volatility * Real.sqrt (t / timeScale p)) ^ 2 =
      ((1 + rho p) * Real.sqrt (2 * t)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hτ.le, Real.sq_sqrt ht'.le]
    unfold timeScale rho
    field_simp [hD.ne', hp.ne']
    ring
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right (by linarith)

/-- The premium's normal argument in heat coordinates. -/
theorem d₂_heatCoordinates {p : Parameters} {t : ℝ} (ht : 0 < t) (X c : ℝ) :
    -d₂ p (heatStock p X) (heatStock p c) (t / timeScale p) =
      (X + 2 * rho p * t - c) / Real.sqrt (2 * t) := by
  have ht' : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by positivity)
  have hlog : Real.log (heatStock p X / heatStock p c) = -(1 + rho p) * (X - c) := by
    rw [Real.log_div (heatStock_pos p X).ne' (heatStock_pos p c).ne']
    simp only [heatStock, Real.log_mul p.strike_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hshift : (p.rate - p.volatility ^ 2 / 2) * (t / timeScale p) =
      -(1 + rho p) * (2 * rho p * t) := by
    let D := p.volatility ^ 2 + 2 * p.rate
    let N := p.volatility ^ 2 - 2 * p.rate
    have hD : 0 < D := by dsimp [D]; positivity [p.rate_pos]
    change (p.rate - p.volatility ^ 2 / 2) * (t / (D ^ 2 / (8 * p.volatility ^ 2))) =
      -(1 + N / D) * (2 * (N / D) * t)
    rw [div_div_eq_mul_div]
    field_simp [hD.ne']
    dsimp [D, N]
    ring
  rw [d₂, hlog, hshift, volatility_mul_sqrt_scaled ht]
  field_simp [(one_add_rho_pos p).ne', ht'.ne']
  ring

/-- The upper normal argument for the European put, in heat coordinates. -/
theorem d₁_heatCoordinates {p : Parameters} {t : ℝ} (ht : 0 < t) (X c : ℝ) :
    -d₁ p (heatStock p X) (heatStock p c) (t / timeScale p) =
      (X - 2 * t - c) / Real.sqrt (2 * t) := by
  have ht' : 0 < 2 * t := by positivity
  rw [d₁, neg_add, d₂_heatCoordinates ht, volatility_mul_sqrt_scaled ht]
  field_simp [(Real.sqrt_pos.mpr ht').ne']
  rw [Real.sq_sqrt ht'.le]
  ring

/-- The source integral of the heat kernel is the original discounted
exercise probability with the heat gauge factor. -/
theorem heatGaussian_premium {p : Parameters} {t : ℝ} (ht : 0 < t) (X c : ℝ) :
    (∫ Y in Ici c, Real.exp (rho p * Y) * heatGaussian t (X - Y)) =
      Real.exp (t + rho p * X) * Real.exp (-p.rate * (t / timeScale p)) *
        normalCDF (-d₂ p (heatStock p X) (heatStock p c) (t / timeScale p)) := by
  simp_rw [show ∀ Y : ℝ, heatGaussian t (X - Y) = heatGaussian t (Y - X) by
    intro Y
    rw [← neg_sub, heatGaussian_neg]]
  rw [integral_exp_mul_heatGaussian_Ici ht, d₂_heatCoordinates ht, ← Real.exp_add]
  rw [show -p.rate * (t / timeScale p) = -(p.rate / timeScale p) * t by ring,
    rate_div_timeScale]
  congr 2
  ring

/-- The full exercise premium becomes a heat potential of a source on the
exercise side of the normalized moving boundary. -/
theorem heatGaussian_premium_integral {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (X : ℝ) :
    (1 - rho p ^ 2) * (∫ s in (0 : ℝ)..t, Real.exp (t - s) *
      (∫ Y in Ici (logBoundary p b (t - s)), Real.exp (rho p * Y) * heatGaussian s (X - Y))) =
      Real.exp (t + rho p * X) * (p.rate * (∫ τ in (0 : ℝ)..(t / timeScale p),
        Real.exp (-p.rate * τ) * normalCDF (-d₂ p (heatStock p X) (b (t / timeScale p - τ)) τ))) := by
  let F := fun τ ↦ Real.exp (-p.rate * τ) *
    normalCDF (-d₂ p (heatStock p X) (b (t / timeScale p - τ)) τ)
  have he (s : ℝ) (hs : s ∈ Ioo 0 t) : Real.exp (t - s) *
      (∫ Y in Ici (logBoundary p b (t - s)), Real.exp (rho p * Y) * heatGaussian s (X - Y)) =
        Real.exp (t + rho p * X) * F (s / timeScale p) := by
    rw [heatGaussian_premium hs.1, heatStock_logBoundary hb (sub_nonneg.mpr hs.2.le), sub_div]
    dsimp [F]
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add,
      show t - s + (s + rho p * X) = t + rho p * X by ring, mul_assoc]
  rw [intervalIntegral.integral_congr_Ioo_of_le ht.le he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div F (timeScale_pos p).ne', zero_div, smul_eq_mul,
    ← rate_div_timeScale]
  change p.rate / timeScale p * (Real.exp (t + rho p * X) * (timeScale p *
    ∫ τ in (0 : ℝ)..(t / timeScale p), F τ)) =
    Real.exp (t + rho p * X) * (p.rate * ∫ τ in (0 : ℝ)..(t / timeScale p), F τ)
  field_simp [(timeScale_pos p).ne']

/-- Heat evolution of the weighted expiry payoff equals the European put
with the same discount and logarithmic gauge. -/
theorem heatGaussian_europeanPut {p : Parameters} {t : ℝ} (ht : 0 < t) (X : ℝ) :
    (∫ Y in Ici (0 : ℝ), (Real.exp (rho p * Y) - Real.exp (-Y)) * heatGaussian t (X - Y)) =
      Real.exp (t + rho p * X) * (europeanPut p (heatStock p X) (t / timeScale p) / p.strike) := by
  have hG (Y : ℝ) : heatGaussian t (X - Y) = heatGaussian t (Y - X) := by
    rw [← neg_sub, heatGaussian_neg]
  have hI (Y : ℝ) : (Real.exp (rho p * Y) - Real.exp (-Y)) * heatGaussian t (X - Y) =
      Real.exp (rho p * Y) * heatGaussian t (Y - X) -
        Real.exp ((-1 : ℝ) * Y) * heatGaussian t (Y - X) := by
    rw [hG, neg_one_mul, sub_mul]
  simp_rw [hI]
  rw [integral_sub ((integrable_exp_mul_heatGaussian ht (rho p) X).restrict)
    ((integrable_exp_mul_heatGaussian ht (-1) X).restrict), integral_exp_mul_heatGaussian_Ici ht,
    integral_exp_mul_heatGaussian_Ici ht]
  have hd₂ := d₂_heatCoordinates (p := p) ht X 0
  have hd₁ := d₁_heatCoordinates (p := p) ht X 0
  simp only [heatStock_zero, sub_zero] at hd₂ hd₁
  rw [europeanPut, hd₂, hd₁]
  have he₂ : Real.exp (rho p * X + rho p ^ 2 * t) =
      Real.exp (t + rho p * X) * Real.exp (-p.rate * (t / timeScale p)) := by
    rw [← Real.exp_add, show -p.rate * (t / timeScale p) = -(p.rate / timeScale p) * t by ring,
      rate_div_timeScale]
    congr 1
    ring
  have he₁ : Real.exp ((-1 : ℝ) * X + (-1) ^ 2 * t) =
      Real.exp (t + rho p * X) * Real.exp (-(1 + rho p) * X) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he₂, he₁, heatStock]
  simp only [sub_zero]
  rw [show X + 2 * (-1) * t = X - 2 * t by ring]
  field_simp [p.strike_pos.ne']

theorem hasDerivAt_heatGaussian_space (t X : ℝ) :
    HasDerivAt (heatGaussian t) (-(X / (2 * t)) * heatGaussian t X) X := by
  have hshape : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / (4 * t)) (-(2 * X) / (4 * t)) X := by
    simpa only [Pi.neg_apply, Pi.pow_apply, id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one]
      using (((hasDerivAt_id X).pow 2).neg.div_const (4 * t))
  have h := hshape.exp.const_mul (Real.sqrt (4 * Real.pi * t))⁻¹
  have harg : -(2 * X) / (4 * t) = -(X / (2 * t)) := by
    by_cases ht : t = 0
    · simp [ht]
    · field_simp [ht]
      ring
  rw [harg] at h
  convert h using 1
  · rfl
  · unfold heatGaussian
    ring

theorem hasDerivAt_heatGaussian_space₂ (t X : ℝ) :
    HasDerivAt (deriv (heatGaussian t))
      ((X ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatGaussian t X) X := by
  have he : deriv (heatGaussian t) = fun X ↦ -(X / (2 * t)) * heatGaussian t X :=
    funext fun X ↦ (hasDerivAt_heatGaussian_space t X).deriv
  rw [he]
  have h := (((hasDerivAt_id X).div_const (2 * t)).neg).mul (hasDerivAt_heatGaussian_space t X)
  convert h using 1
  · rfl
  · change (X ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatGaussian t X =
      -(1 / (2 * t)) * heatGaussian t X + -(X / (2 * t)) * (-(X / (2 * t)) * heatGaussian t X)
    ring

theorem hasDerivAt_heatGaussian_time {t : ℝ} (ht : 0 < t) (X : ℝ) :
    HasDerivAt (fun s ↦ heatGaussian s X)
      ((X ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatGaussian t X) t := by
  have hpos : 0 < 4 * Real.pi * t := by positivity [Real.pi_pos]
  have hn : Real.sqrt (4 * Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hscale₀ : HasDerivAt (fun s ↦ (Real.sqrt (4 * Real.pi * s))⁻¹)
      (-(4 * Real.pi * 1 / (2 * Real.sqrt (4 * Real.pi * t))) / Real.sqrt (4 * Real.pi * t) ^ 2) t :=
    ((((hasDerivAt_id t).const_mul (4 * Real.pi)).sqrt hpos.ne').inv hn)
  have hscale : HasDerivAt (fun s ↦ (Real.sqrt (4 * Real.pi * s))⁻¹)
      (-(1 / (2 * t)) * (Real.sqrt (4 * Real.pi * t))⁻¹) t := by
    convert hscale₀ using 1
    rw [Real.sq_sqrt hpos.le]
    field_simp [ht.ne', Real.pi_ne_zero, hn]
  have hden : (4 : ℝ) * t ≠ 0 := by positivity
  have hshape₀ : HasDerivAt (fun s ↦ Real.exp (-(X ^ 2) / (4 * s)))
      (Real.exp (-(X ^ 2) / (4 * t)) * ((0 * (4 * t) - -(X ^ 2) * (4 * 1)) / (4 * t) ^ 2)) t :=
    ((hasDerivAt_const t (-(X ^ 2))).div ((hasDerivAt_id t).const_mul 4) hden).exp
  have hshape : HasDerivAt (fun s ↦ Real.exp (-(X ^ 2) / (4 * s)))
      (Real.exp (-(X ^ 2) / (4 * t)) * (X ^ 2 / (4 * t ^ 2))) t := by
    convert hshape₀ using 1
    congr 1
    ring
  have h := hscale.mul hshape
  convert h using 1
  · rfl
  · unfold heatGaussian
    ring

/-- The Gaussian solves the heat equation at every positive time. -/
theorem heatGaussian_heatEquation {t : ℝ} (ht : 0 < t) (X : ℝ) :
    deriv (fun s ↦ heatGaussian s X) t = deriv (deriv (heatGaussian t)) X := by
  rw [(hasDerivAt_heatGaussian_time ht X).deriv, (hasDerivAt_heatGaussian_space₂ t X).deriv]

/-- The financial price formed from the European put and the exercise
premium associated with a proposed boundary. -/
noncomputable def premiumPut (p : Parameters) (b : ℝ → ℝ) (stock time : ℝ) : ℝ :=
  europeanPut p stock time + p.rate * p.strike *
    (∫ τ in (0 : ℝ)..time, Real.exp (-p.rate * τ) *
      normalCDF (-d₂ p stock (b (time - τ)) τ))

/-- The price in the variables in which the continuation equation is heat flow. -/
noncomputable def heatPremiumPut (p : Parameters) (b : ℝ → ℝ) (t X : ℝ) : ℝ :=
  Real.exp (t + rho p * X) * (premiumPut p b (heatStock p X) (t / timeScale p) / p.strike)

/-- The weighted payoff, continued in normalized time for comparison with price. -/
noncomputable def heatPayoff (p : Parameters) (t X : ℝ) : ℝ :=
  Real.exp (t + rho p * X) * max (1 - Real.exp (-(1 + rho p) * X)) 0

theorem heatPayoff_nonneg (p : Parameters) (t X : ℝ) : 0 ≤ heatPayoff p t X :=
  mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

theorem heatPayoff_eq_of_nonneg {p : Parameters} {t X : ℝ} (hX : 0 ≤ X) :
    heatPayoff p t X = Real.exp (t + rho p * X) - Real.exp (t - X) := by
  have hE : Real.exp (-(1 + rho p) * X) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (one_add_rho_pos p).le) hX)
  rw [heatPayoff, max_eq_left (sub_nonneg.mpr hE), mul_sub, mul_one, ← Real.exp_add]
  congr 2
  ring

theorem heatPayoff_zero_of_nonpos {p : Parameters} {t X : ℝ} (hX : X ≤ 0) :
    heatPayoff p t X = 0 := by
  have hE : 1 ≤ Real.exp (-(1 + rho p) * X) := Real.one_le_exp_iff.mpr
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (one_add_rho_pos p).le) hX)
  rw [heatPayoff, max_eq_right (sub_nonpos.mpr hE), mul_zero]

/-- The exact Gaussian initial value and source representation of the
financial premium candidate, throughout the normalized spatial line. -/
theorem heatPremiumPut_eq_heatPotential {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) (X : ℝ) :
    heatPremiumPut p b t X = (∫ Y : ℝ, heatPayoff p 0 Y * heatGaussian t (X - Y)) +
      (1 - rho p ^ 2) * (∫ s in (0 : ℝ)..t, Real.exp (t - s) *
        (∫ Y in Ici (logBoundary p b (t - s)), Real.exp (rho p * Y) * heatGaussian s (X - Y))) := by
  have hI : (∫ Y : ℝ, heatPayoff p 0 Y * heatGaussian t (X - Y)) =
      ∫ Y in Ici (0 : ℝ), (Real.exp (rho p * Y) - Real.exp (-Y)) * heatGaussian t (X - Y) := by
    rw [← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro Y
    by_cases hY : Y ∈ Ici (0 : ℝ)
    · simp only [indicator_of_mem hY, heatPayoff_eq_of_nonneg hY, zero_add, zero_sub]
    · have hy : Y < 0 := lt_of_not_ge hY
      simp only [indicator_of_notMem hY, heatPayoff_zero_of_nonpos hy.le, zero_mul]
  rw [hI, heatGaussian_europeanPut ht, heatGaussian_premium_integral hb ht,
    heatPremiumPut, premiumPut]
  field_simp [p.strike_pos.ne']

/-- The defining premium equation supplies value matching for the heat candidate. -/
theorem heatPremiumPut_eq_payoff_on_boundary {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) {t : ℝ} (ht : 0 < t) :
    heatPremiumPut p b t (logBoundary p b t) = heatPayoff p t (logBoundary p b t) := by
  have hτ : 0 < t / timeScale p := div_pos ht (timeScale_pos p)
  have hp : premiumPut p b (b (t / timeScale p)) (t / timeScale p) =
      p.strike - b (t / timeScale p) := (hb.premium _ hτ).symm
  have he : Real.exp (-(1 + rho p) * logBoundary p b t) = b (t / timeScale p) / p.strike :=
    (eq_div_iff p.strike_pos.ne').2 (by
      simpa only [heatStock, mul_comm] using heatStock_logBoundary hb ht.le)
  have hle := boundary_le_strike_of_nonneg hb hτ.le
  have hRatio := (div_le_one p.strike_pos).2 hle
  rw [heatPremiumPut, heatStock_logBoundary hb ht.le, hp, heatPayoff, he,
    max_eq_left (sub_nonneg.mpr hRatio), sub_div, div_self p.strike_pos.ne']

end AmericanPut
