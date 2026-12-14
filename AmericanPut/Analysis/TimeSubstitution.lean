import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Substitution of inverse square-root time

A polynomial relation in the time variable `t` becomes a nonzero polynomial
relation in `h = t^(-1/2)` after multiplying by a common power of `h`.
-/

namespace AmericanPut.Analysis

open Filter MvPolynomial
open scoped Topology

/-- Move the distinguished time coordinate into the coefficient ring. -/
noncomputable def timeAsCoefficients (ι : Type*) :
    Polynomial (MvPolynomial ι ℂ) ≃ₐ[ℂ] MvPolynomial ι (Polynomial ℂ) :=
  (optionEquivLeft ℂ ι).symm.trans (optionEquivRight ℂ ι)

theorem eval_timeAsCoefficients {ι : Type*} (p : Polynomial (MvPolynomial ι ℂ))
    (t : ℂ) (v : ι → ℂ) :
    (timeAsCoefficients ι p).eval₂ (Polynomial.evalRingHom t) v =
      p.eval₂ (MvPolynomial.eval v) t := by
  let s := optionEquivLeft ℂ ι
  let q := s.symm p
  have hs : s q = p := s.apply_symm_apply p
  change (optionEquivRight ℂ ι q).eval₂ (Polynomial.evalRingHom t) v =
    p.eval₂ (MvPolynomial.eval v) t
  rw [← hs]
  let A := (MvPolynomial.eval₂Hom (Polynomial.evalRingHom t) v).comp
    (optionEquivRight ℂ ι).toRingHom
  let B := (Polynomial.eval₂RingHom (MvPolynomial.eval v) t).comp s.toRingHom
  have hAB : A = B := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change (optionEquivRight ℂ ι (MvPolynomial.C a)).eval₂ (Polynomial.evalRingHom t) v =
        (optionEquivLeft ℂ ι (MvPolynomial.C a)).eval₂ (MvPolynomial.eval v) t
      simp [optionEquivLeft_apply]
    · rintro (_ | i)
      · change (optionEquivRight ℂ ι (MvPolynomial.X none)).eval₂ (Polynomial.evalRingHom t) v =
          (optionEquivLeft ℂ ι (MvPolynomial.X none)).eval₂ (MvPolynomial.eval v) t
        simp [optionEquivLeft_apply]
      · change (optionEquivRight ℂ ι (MvPolynomial.X (some i))).eval₂ (Polynomial.evalRingHom t) v =
          (optionEquivLeft ℂ ι (MvPolynomial.X (some i))).eval₂ (MvPolynomial.eval v) t
        simp [optionEquivLeft_apply]
  exact congrArg (fun h : MvPolynomial (Option ι) ℂ →+* ℂ ↦ h q) hAB

/-- Separate the first coordinate of a polynomial into its time coefficients. -/
noncomputable def splitTime (m : ℕ) :
    MvPolynomial (Fin (m + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin m) (Polynomial ℂ) :=
  (MvPolynomial.finSuccEquiv ℂ m).trans (timeAsCoefficients (Fin m))

theorem eval_splitTime {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℂ) (t : ℂ)
    (v : Fin m → ℂ) :
    (splitTime m P).eval₂ (Polynomial.evalRingHom t) v = P.eval (Fin.cons t v) := by
  change (timeAsCoefficients (Fin m) (MvPolynomial.finSuccEquiv ℂ m P)).eval₂ _ _ = _
  rw [eval_timeAsCoefficients, ← Polynomial.eval_map, ← MvPolynomial.eval_eq_eval_mv_eval']

private noncomputable def diagonalScale {ι R : Type*} [CommRing R] (a : ι → R) :
    MvPolynomial ι R →+* MvPolynomial ι R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i ↦ MvPolynomial.C (a i) * MvPolynomial.X i)

private theorem diagonalScale_eval {ι R : Type*} [CommRing R] (a v : ι → R)
    (P : MvPolynomial ι R) :
    (diagonalScale a P).eval v = P.eval (fun i ↦ a i * v i) := by
  change (MvPolynomial.eval v) (MvPolynomial.eval₂ _ _ P) = _
  rw [MvPolynomial.hom_eval₂]
  congr 1
  · apply RingHom.ext
    intro r
    simp
  · funext i
    simp

private theorem diagonalScale_injective {ι R : Type*} [Field R] (a : ι → R)
    (ha : ∀ i, a i ≠ 0) :
    Function.Injective (diagonalScale a) := by
  let b := fun i ↦ (a i)⁻¹
  have hcomp : (diagonalScale b).comp (diagonalScale a) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [diagonalScale]
    · intro i
      simp only [RingHom.comp_apply, diagonalScale, MvPolynomial.eval₂Hom_X', map_mul,
        MvPolynomial.eval₂Hom_C, RingHom.id_apply, b]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (ha i), map_one, one_mul]
  have hleft : Function.LeftInverse (diagonalScale b) (diagonalScale a) :=
    fun P ↦ congrArg (fun g : MvPolynomial ι R →+* _ ↦ g P) hcomp
  exact hleft.injective

private theorem deriv_time_scale (a : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    deriv (fun x ↦ f (a * x)) t = (a : ℂ) * deriv f (a * t) := by
  simp only [deriv, ← smul_eq_mul]
  rw [fderiv_comp_smul]
  simp [Complex.real_smul]

/-- Scaling time scales the `j`th derivative by the `j`th power of the factor. -/
theorem iteratedDeriv_time_scale (a : ℝ) (f : ℝ → ℂ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun x ↦ f (a * x)) t = (a : ℂ) ^ n * iteratedDeriv n f (a * t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, deriv_const_mul_field, deriv_time_scale,
      iteratedDeriv_succ, pow_succ, mul_assoc]

/-- Rescaling the argument of a function preserves a nonzero real-variable
differential polynomial relation. -/
theorem scaled_time_polynomial_relation {m : ℕ} {a t : ℝ} (ha : a ≠ 0) {f : ℝ → ℂ}
    {P : MvPolynomial (Fin (m + 1)) ℂ} (hP : P ≠ 0)
    (heq : ∀ᶠ x : ℝ in 𝓝[≠] (a * t),
      P.eval (Fin.cons (x : ℂ) (fun i : Fin m ↦ iteratedDeriv i.val f x)) = 0) :
    ∃ Q : MvPolynomial (Fin (m + 1)) ℂ, Q ≠ 0 ∧
      ∀ᶠ y : ℝ in 𝓝[≠] t,
        Q.eval (Fin.cons (y : ℂ)
          (fun i : Fin m ↦ iteratedDeriv i.val (fun x ↦ f (a * x)) y)) = 0 := by
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  let s : Fin (m + 1) → ℂ := Fin.cons (a : ℂ) (fun i : Fin m ↦ ((a : ℂ) ^ i.val)⁻¹)
  have hs : ∀ i, s i ≠ 0 := by
    intro i
    refine Fin.cases hac (fun j ↦ inv_ne_zero (pow_ne_zero j.val hac)) i
  have hsc : Tendsto (fun x : ℝ ↦ a * x) (𝓝[≠] t) (𝓝[≠] (a * t)) := by
    apply (continuous_const.mul continuous_id).continuousWithinAt.tendsto_nhdsWithin
    exact fun x hx ↦ (mul_right_injective₀ ha).ne hx
  refine ⟨diagonalScale s P, ?_, ?_⟩
  · simpa only [map_zero] using (diagonalScale_injective s hs).ne hP
  · filter_upwards [hsc.eventually heq] with y hy
    rw [diagonalScale_eval]
    suffices (fun i ↦ s i * (Fin.cons (y : ℂ)
        (fun j : Fin m ↦ iteratedDeriv j.val (fun x ↦ f (a * x)) y) : Fin (m + 1) → ℂ) i) =
        Fin.cons (↑(a * y) : ℂ) (fun j : Fin m ↦ iteratedDeriv j.val f (a * y)) by
      rwa [this]
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [s, Complex.ofReal_mul]
    · simp only [s, Fin.cons_succ, iteratedDeriv_time_scale, inv_mul_cancel_left₀ (pow_ne_zero _ hac)]

theorem tendsto_inverse_square_time :
    Tendsto (fun h : ℝ ↦ (h ^ 2)⁻¹) (𝓝[>] (0 : ℝ)) atTop := by
  simpa only [inv_pow, Function.comp_def] using
    (tendsto_pow_atTop (α := ℝ) (show (2 : ℕ) ≠ 0 by decide)).comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

/-- A time-polynomial relation holding for large times gives a nonzero polynomial
relation in positive inverse square-root time near zero. -/
theorem inverse_square_polynomial_relation {ι : Type*}
    (p : Polynomial (MvPolynomial ι ℂ)) (hp : p ≠ 0) (f : ι → ℝ → ℂ)
    (heq : ∀ᶠ t : ℝ in atTop, p.eval₂ (MvPolynomial.eval (fun i ↦ f i t)) (t : ℂ) = 0) :
    ∃ Q : MvPolynomial ι (Polynomial ℂ), Q ≠ 0 ∧
      ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
        Q.eval₂ (Polynomial.evalRingHom (h : ℂ)) (fun i ↦ f i (h ^ 2)⁻¹) = 0 := by
  let N := p.natDegree + 1
  let q := (p.reflect N).comp (Polynomial.X ^ 2)
  have hreflect : p.reflect N ≠ 0 := fun h ↦ hp (Polynomial.reflect_eq_zero_iff.mp h)
  have hq : q ≠ 0 := by
    intro hz
    have h := (Polynomial.comp_eq_zero_iff.mp hz).resolve_left hreflect
    have hz' := congrArg Polynomial.natDegree h.2
    simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_C, OfNat.ofNat_ne_zero] at hz'
  refine ⟨timeAsCoefficients ι q, ?_, ?_⟩
  · simpa only [map_zero] using (timeAsCoefficients ι).injective.ne hq
  · filter_upwards [tendsto_inverse_square_time.eventually heq,
      self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with h hh hpos
    rw [eval_timeAsCoefficients]
    change Polynomial.eval₂ (MvPolynomial.eval (fun i ↦ f i (h ^ 2)⁻¹)) (h : ℂ)
      ((p.reflect N).comp (Polynomial.X ^ 2)) = 0
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow]
    let x : ℂ := ((h ^ 2)⁻¹ : ℝ)
    have hx : x ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (ne_of_gt hpos)))
    let := invertibleOfNonzero hx
    have hix : ⅟ x = (h : ℂ) ^ 2 := by
      rw [invOf_eq_inv]
      simp [x, Complex.ofReal_inv, Complex.ofReal_pow]
    rw [← hix]
    exact (Polynomial.eval₂_reflect_eq_zero_iff _ x N p (Nat.le_add_right _ _)).2 hh

end AmericanPut.Analysis
