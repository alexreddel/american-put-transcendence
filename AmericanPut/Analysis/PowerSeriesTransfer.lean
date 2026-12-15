import AmericanPut.Analysis.ConvolutionTransfer
import AmericanPut.Analysis.HalfPowerExpansion
import AmericanPut.Formal.KernelTransport

/-!
# Transfer from analytic convolution to a formal differential equation

Once the continued cut sectors and the coefficient kernels have convergent local
half-power expansions, integer shift separation forces their formal convolution
coefficients to vanish. Applying the formal Laplace transform recovers the
differential equation in the raw sector jets.
-/

open Finset PowerSeries
open scoped PowerSeries

namespace AmericanPut.Formal

theorem HasHalfPowerExpansion.shiftJet {f : ℝ → ℂ} {a : ℂ⟦X⟧} {r : ℝ}
    (ha : HasHalfPowerExpansion f a r) (j n : ℕ) :
    HasHalfPowerExpansion (AmericanPut.shiftJet j n f) ((-(C (n : ℂ) + X ^ 2)) ^ j * a) r := by
  have hstep {g : ℝ → ℂ} {b : ℂ⟦X⟧} (hb : HasHalfPowerExpansion g b r) :
      HasHalfPowerExpansion (fun x ↦ (-(x : ℂ) - (n : ℂ)) * g x) (-(C (n : ℂ) + X ^ 2) * b) r := by
    have h := ((hb.mul_x).const_mul (-1)).add (hb.const_mul (-(n : ℂ)))
    convert h using 1
    · ext x
      ring
    · simp only [map_neg, map_one, neg_one_mul]
      ring
  induction j with
  | zero =>
    have he : AmericanPut.shiftJet 0 n f = f := by ext x; simp [AmericanPut.shiftJet]
    simpa only [he, pow_zero, one_mul] using ha
  | succ j ih =>
    have he : AmericanPut.shiftJet (j + 1) n f =
        fun x : ℝ ↦ (-(x : ℂ) - (n : ℂ)) * AmericanPut.shiftJet j n f x := by
      ext x
      simp only [AmericanPut.shiftJet, pow_succ', mul_assoc]
    rw [he, pow_succ', mul_assoc]
    exact hstep ih

/-- Formal Beta convolution coefficients of a monomial with one coefficient kernel. -/
noncomputable def betaMonomialCoeffs (A : ℂ⟦X⟧) (B : ℕ → ℂ⟦X⟧) : List ℕ → ℕ → ℂ⟦X⟧
  | [] => fun n ↦ if n = 0 then A else 0
  | j :: js => fun n ↦ ∑ ij ∈ antidiagonal n,
    betaConvolution ((-(C (ij.1 : ℂ) + X ^ 2)) ^ j * B ij.1) (betaMonomialCoeffs A B js ij.2)

theorem convolutionMonomialCoeffs_hasHalfPowerExpansion
    {K : ℝ → ℂ} {W : ℕ → ℝ → ℂ} {A : ℂ⟦X⟧} {B : ℕ → ℂ⟦X⟧} {r : ℝ}
    (hK : HasHalfPowerExpansion K A r) (hW : ∀ n, HasHalfPowerExpansion (W n) (B n) r)
    (js : List ℕ) (n : ℕ) :
    HasHalfPowerExpansion (AmericanPut.convolutionMonomialCoeffs K W js n) (betaMonomialCoeffs A B js n) r := by
  induction js generalizing n with
  | nil =>
    by_cases hn : n = 0
    · simpa only [AmericanPut.convolutionMonomialCoeffs, betaMonomialCoeffs, ite_eq_left hn] using hK
    · simp only [AmericanPut.convolutionMonomialCoeffs, betaMonomialCoeffs, ite_eq_right hn]
      exact HasHalfPowerExpansion.zero r
  | cons j js ih =>
    simp only [AmericanPut.convolutionMonomialCoeffs, betaMonomialCoeffs]
    refine HasHalfPowerExpansion.finset_sum _ fun ij _ ↦ ?_
    exact ((hW ij.1).shiftJet j ij.1).rayConvolution (ih ij.2)

private theorem coeff_zero_shiftFactor (n j : ℕ) (A : ℂ⟦X⟧) (hA : coeff 0 A = 0) :
    coeff 0 ((-(C (n : ℂ) + X ^ 2)) ^ j * A) = 0 := by
  rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff_apply A, hA, mul_zero]

private theorem coeff_zero_betaMonomialCoeffs (A : ℂ⟦X⟧) (B : ℕ → ℂ⟦X⟧)
    (hA : coeff 0 A = 0) (hB : ∀ n, coeff 0 (B n) = 0) (js : List ℕ) (n : ℕ) :
    coeff 0 (betaMonomialCoeffs A B js n) = 0 := by
  cases js with
  | nil => by_cases hn : n = 0 <;> simp [betaMonomialCoeffs, hn, hA]
  | cons j js =>
    simp only [betaMonomialCoeffs, map_sum]
    refine sum_eq_zero fun ij _ ↦ ?_
    rw [betaConvolution, coeff_mk, show antidiagonal 0 = {(0, 0)} by rfl, sum_singleton]
    change betaWeight 0 0 * (coeff 0 ((-(C (ij.1 : ℂ) + X ^ 2)) ^ j * B ij.1) * _) = 0
    rw [coeff_zero_shiftFactor _ _ _ (hB ij.1), zero_mul, mul_zero]

/-- Raw derivative jets indexed by their nonnegative derivative order. -/
private noncomputable def rawJet (B : ℕ → ℂ⟦X⟧) (j : ℕ) : PowerSeries ℂ⟦X⟧ :=
  mk fun n ↦ ((rawSectorDeriv n)^[j]) (B n)

theorem formalLaplace_betaMonomialCoeffs (A : ℂ⟦X⟧) (B : ℕ → ℂ⟦X⟧)
    (hA : coeff 0 A = 0) (hB : ∀ n, coeff 0 (B n) = 0) (js : List ℕ) (n : ℕ) :
    formalLaplace (betaMonomialCoeffs A B js n) =
      coeff n (C (formalLaplace A) * (js.map (rawJet (fun k ↦ formalLaplace (B k)))).prod) := by
  induction js generalizing n with
  | nil => by_cases hn : n = 0 <;> simp [betaMonomialCoeffs, coeff_C, hn]
  | cons j js ih =>
    rw [betaMonomialCoeffs, List.map_cons, List.prod_cons, ← mul_left_comm, coeff_mul, map_sum]
    refine sum_congr rfl fun ij _ ↦ ?_
    rw [formalLaplace_betaConvolution _ _ (coeff_zero_shiftFactor _ _ _ (hB ij.1))
      (coeff_zero_betaMonomialCoeffs A B hA hB js ij.2),
      formalLaplace_shifted_monomial _ _ _ (hB ij.1), ih]
    simp only [rawJet, coeff_mk]

/-- The derivative orders in a polynomial monomial, with repetitions recording powers. -/
noncomputable def jetList {m : ℕ} (e : Fin m →₀ ℕ) : List ℕ :=
  ((univ : Finset (Fin m)).toList.map fun j ↦ List.replicate (e j) j.val).flatten

private theorem prod_rawJet_jetList {m : ℕ} (B : ℕ → ℂ⟦X⟧) (e : Fin m →₀ ℕ) :
    ((jetList e).map (rawJet B)).prod = ∏ j : Fin m, rawSectorJets B j ^ e j := by
  simp only [jetList, List.map_flatten, List.prod_flatten, List.map_map, Function.comp_apply,
    List.map_replicate, List.prod_replicate, Finset.prod_map_toList, rawJet, rawSectorJets]

private theorem formalLaplace_betaPolynomialCoeffs {m : ℕ}
    (P : MvPolynomial (Fin m) ℂ⟦X⟧) (B : ℕ → ℂ⟦X⟧) (n : ℕ)
    (hP : ∀ e ∈ P.support, coeff 0 (P.coeff e) = 0) (hB : ∀ n, coeff 0 (B n) = 0) :
    formalLaplace (∑ e ∈ P.support, betaMonomialCoeffs (formalBorel (P.coeff e)) B (jetList e) n) =
      coeff n (P.eval₂ C (rawSectorJets (fun k ↦ formalLaplace (B k)))) := by
  rw [MvPolynomial.eval₂_eq', map_sum, map_sum]
  refine sum_congr rfl fun e he ↦ ?_
  rw [formalLaplace_betaMonomialCoeffs _ B (by simp) hB, prod_rawJet_jetList,
    formalLaplace_formalBorel _ (hP e he)]

/-- Vanishing of each ray-side shift coefficient implies the corresponding raw formal identity. -/
theorem rawSectorEquation_of_convolutionCoeffs_eq_zero {m : ℕ} {r : ℝ} (hr : 0 < r)
    (P : MvPolynomial (Fin m) ℂ⟦X⟧) {K : (Fin m →₀ ℕ) → ℝ → ℂ} {W : ℕ → ℝ → ℂ}
    {B : ℕ → ℂ⟦X⟧} (hP : ∀ e ∈ P.support, coeff 0 (P.coeff e) = 0)
    (hK : ∀ e ∈ P.support, HasHalfPowerExpansion (K e) (formalBorel (P.coeff e)) r)
    (hW : ∀ n, HasHalfPowerExpansion (W n) (B n) r)
    (hzero : ∀ n x, x ∈ Set.Ioo (0 : ℝ) r →
      AmericanPut.convolutionPolynomialCoeffs P.support K jetList W n x = 0) :
    P.eval₂ C (rawSectorJets (fun n ↦ formalLaplace (B n))) = 0 := by
  ext n : 1
  rw [map_zero]
  let A (e : Fin m →₀ ℕ) := formalBorel (P.coeff e)
  have hβ : (∑ e ∈ P.support, betaMonomialCoeffs (A e) B (jetList e) n) = 0 := by
    refine HasHalfPowerExpansion.eq_zero hr ?_ (hzero n)
    exact HasHalfPowerExpansion.finset_sum _ fun e he ↦
      convolutionMonomialCoeffs_hasHalfPowerExpansion (hK e he) hW (jetList e) n
  have hB (n : ℕ) : coeff 0 (B n) = 0 := (hW n).1 0 (by decide)
  have heval := formalLaplace_betaPolynomialCoeffs P B n hP hB
  change formalLaplace (∑ e ∈ P.support, betaMonomialCoeffs (A e) B (jetList e) n) = _ at heval
  rw [← heval, hβ, map_zero]

/-- Transfer of a polynomial differential identity along the continued integer-shift
expansion, with its analytic germ and continuation hypotheses stated explicitly. -/
theorem rawSectorEquation_of_convolutionPolynomial_eq_zero {m : ℕ} {r : ℝ} (hr : 0 < r)
    (P : MvPolynomial (Fin m) ℂ⟦X⟧) {K : (Fin m →₀ ℕ) → ℝ → ℂ} {W : ℕ → ℝ → ℂ}
    {B : ℕ → ℂ⟦X⟧} (hP : ∀ e ∈ P.support, coeff 0 (P.coeff e) = 0)
    (hK : ∀ e ∈ P.support, HasHalfPowerExpansion (K e) (formalBorel (P.coeff e)) r)
    (hW : ∀ n, HasHalfPowerExpansion (W n) (B n) r)
    (hKc : ∀ e ∈ P.support, Continuous (K e)) (hK0 : ∀ e ∈ P.support, ∀ x ≤ 0, K e x = 0)
    (hWc : ∀ n, Continuous (W n)) (hW0 : ∀ n, W n 0 = 0)
    (hcoeff : ∀ n, AmericanPut.HasInitialQuadrantContinuation
      (AmericanPut.convolutionPolynomialCoeffs P.support K jetList W n))
    (hpoly : ∀ x > 0, AmericanPut.convolutionPolynomial P.support K jetList (AmericanPut.integerShiftSum W) x = 0) :
    P.eval₂ C (rawSectorJets (fun n ↦ formalLaplace (B n))) = 0 :=
  rawSectorEquation_of_convolutionCoeffs_eq_zero hr P hP hK hW
    (fun n x hx ↦ AmericanPut.convolutionPolynomialCoeffs_eq_zero
      P.support jetList hKc hK0 hWc hW0 hcoeff hpoly n x hx.1)

private theorem convolutionMonomialCoeffs_zero_index (K : ℝ → ℂ) (W : ℕ → ℝ → ℂ) (js : List ℕ) :
    AmericanPut.convolutionMonomialCoeffs K W js 0 = AmericanPut.convolutionMonomial K (W 0) js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    ext x
    rw [AmericanPut.convolutionMonomialCoeffs, AmericanPut.convolutionMonomial, AmericanPut.shiftConvolution,
      show antidiagonal 0 = {(0, 0)} by rfl, sum_singleton]
    change AmericanPut.rayConvolution (AmericanPut.shiftJet j 0 (W 0))
      (AmericanPut.convolutionMonomialCoeffs K W js 0) x = _
    rw [ih, show AmericanPut.shiftJet j 0 (W 0) = AmericanPut.rayJet j (W 0) by
      ext y; simp [AmericanPut.shiftJet, AmericanPut.rayJet]]

/-- A derivative polynomial vanishing on the zeroth formal sector gives the local
analytic convolution identity from which the two continued traces are obtained. -/
theorem convolutionPolynomial_eq_zero_of_baseEquation {m : ℕ} {r : ℝ}
    (P : MvPolynomial (Fin m) ℂ⟦X⟧) {K : (Fin m →₀ ℕ) → ℝ → ℂ} {Y : ℝ → ℂ}
    {A : ℂ⟦X⟧} (hP : ∀ e ∈ P.support, coeff 0 (P.coeff e) = 0)
    (hK : ∀ e ∈ P.support, HasHalfPowerExpansion (K e) (formalBorel (P.coeff e)) r)
    (hY : HasHalfPowerExpansion Y A r)
    (hEq : P.eval (fun j ↦ ((rawSectorDeriv 0)^[j.val]) (formalLaplace A)) = 0) :
    ∀ x ∈ Set.Ico 0 r, AmericanPut.convolutionPolynomial P.support K jetList Y x = 0 := by
  let W : ℕ → ℝ → ℂ := fun _ ↦ Y
  let B : ℕ → ℂ⟦X⟧ := fun _ ↦ A
  let T := ∑ e ∈ P.support, betaMonomialCoeffs (formalBorel (P.coeff e)) B (jetList e) 0
  have hTexp : HasHalfPowerExpansion (AmericanPut.convolutionPolynomial P.support K jetList Y) T r := by
    unfold AmericanPut.convolutionPolynomial T
    refine HasHalfPowerExpansion.finset_sum _ fun e he ↦ ?_
    rw [← show AmericanPut.convolutionMonomialCoeffs (K e) W (jetList e) 0 = _ from
      convolutionMonomialCoeffs_zero_index (K e) W (jetList e)]
    exact convolutionMonomialCoeffs_hasHalfPowerExpansion (hK e he) (fun _ ↦ hY) (jetList e) 0
  have hT0 : formalLaplace T = 0 := by
    dsimp only [T]
    rw [formalLaplace_betaPolynomialCoeffs P B 0 hP (fun _ ↦ hY.1 0 (by decide)),
      coeff_zero_eq_constantCoeff_apply, MvPolynomial.hom_eval₂]
    have hC : (constantCoeff : PowerSeries ℂ⟦X⟧ →+* ℂ⟦X⟧).comp C = RingHom.id _ := by ext x; simp
    rw [hC]
    change P.eval (fun j ↦ constantCoeff (rawSectorJets (fun k ↦ formalLaplace (B k)) j)) = 0
    simpa only [← coeff_zero_eq_constantCoeff_apply, rawSectorJets, coeff_mk, B] using hEq
  have hzero : T = 0 := formalLaplace_injective_on_zero_constant (hTexp.1 0 (by decide))
    (map_zero _) (hT0.trans (map_zero formalLaplace).symm)
  intro x hx
  have hh := (hTexp.2 x hx).1
  simp only [hzero, map_zero, zero_mul] at hh
  exact hh.unique hasSum_zero

end AmericanPut.Formal
