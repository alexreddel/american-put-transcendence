import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Polynomial identities of asymptotic expansions

A function on the positive real ray has a formal expansion at zero when each
finite Taylor truncation has a little-o remainder at its last included power.
This relation is compatible with polynomial evaluation, and a function that
vanishes near zero can have only the zero expansion. The results apply to
a tuple of functions, for instance the derivative jets after changing
variables to `h = t^(-1/2)`.
-/

namespace AmericanPut.Formal

open Asymptotics Filter PowerSeries
open scoped Topology PowerSeries

/-- The Taylor truncation of a formal series, including its term of degree `N`. -/
noncomputable def truncEval (N : ℕ) (a : ℂ⟦X⟧) (h : ℝ) : ℂ :=
  (trunc (N + 1) a).eval h

/-- An asymptotic expansion along the positive ray in nonnegative integer powers of `h`. -/
def HasAsymptoticSeries (f : ℝ → ℂ) (a : ℂ⟦X⟧) : Prop :=
  ∀ N : ℕ, (fun h : ℝ ↦ f h - truncEval N a h) =o[𝓝[>] (0 : ℝ)] fun h ↦ (h : ℂ) ^ N

theorem hasAsymptoticSeries_iff_real_powers {f : ℝ → ℂ} {a : ℂ⟦X⟧} :
    HasAsymptoticSeries f a ↔
      ∀ N : ℕ, (fun h : ℝ ↦ f h - truncEval N a h) =o[𝓝[>] (0 : ℝ)] fun h ↦ h ^ N := by
  simp only [HasAsymptoticSeries, ← Complex.ofReal_pow, Complex.isLittleO_ofReal_right]

private theorem tendsto_polynomial_eval (p : Polynomial ℂ) :
    Tendsto (fun t : ℝ ↦ p.eval (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (p.eval 0)) := by
  have h := (p.continuous.comp Complex.continuous_ofReal).tendsto (0 : ℝ)
  simpa only [Function.comp_def, Complex.ofReal_zero] using h.mono_left nhdsWithin_le_nhds

private theorem isLittleO_complex_pow_succ (N : ℕ) :
    (fun x : ℝ ↦ (x : ℂ) ^ (N + 1)) =o[𝓝[>] (0 : ℝ)] fun x ↦ (x : ℂ) ^ N := by
  have hcx : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact (isLittleO_pow_pow (𝕜 := ℂ) (Nat.lt_succ_self N)).comp_tendsto hcx

private theorem polynomial_eval_isLittleO_of_dvd {N : ℕ} {p : Polynomial ℂ}
    (hdiv : Polynomial.X ^ (N + 1) ∣ p) :
    (fun x : ℝ ↦ p.eval (x : ℂ)) =o[𝓝[>] (0 : ℝ)] fun x ↦ (x : ℂ) ^ N := by
  obtain ⟨q, hq⟩ := hdiv
  refine ((isLittleO_complex_pow_succ N).mul_isBigO
    ((tendsto_polynomial_eval q).isBigO_one ℂ)).congr ?_ ?_
  · intro x
    simp only [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  · intro x
    simp

private theorem truncEval_isBigO_one (N : ℕ) (a : ℂ⟦X⟧) :
    truncEval N a =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℂ)) := by
  exact (tendsto_polynomial_eval (trunc (N + 1) a)).isBigO_one ℂ

namespace HasAsymptoticSeries

variable {f g : ℝ → ℂ} {a b : ℂ⟦X⟧}

theorem of_isBigO_succ
    (h : ∀ N : ℕ, (fun x : ℝ ↦ f x - truncEval N a x) =O[𝓝[>] (0 : ℝ)]
      fun x ↦ (x : ℂ) ^ (N + 1)) : HasAsymptoticSeries f a :=
  fun N ↦ (h N).trans_isLittleO (isLittleO_complex_pow_succ N)

theorem isBigO_one (h : HasAsymptoticSeries f a) :
    f =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℂ)) := by
  have h₀ := (h 0).isBigO
  simp only [pow_zero] at h₀
  refine (h₀.add (truncEval_isBigO_one 0 a)).congr_left ?_
  intro x
  exact sub_add_cancel (f x) (truncEval 0 a x)

theorem const (c : ℂ) : HasAsymptoticSeries (fun _ ↦ c) (C c) := by
  intro N
  simp [truncEval]

theorem polynomial (p : Polynomial ℂ) :
    HasAsymptoticSeries (fun x : ℝ ↦ p.eval (x : ℂ)) (p : ℂ⟦X⟧) := by
  intro N
  have h : Polynomial.X ^ (N + 1) ∣ p - trunc (N + 1) (p : ℂ⟦X⟧) := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro m hm
    simp [coeff_trunc, hm]
  simpa only [Polynomial.eval_sub, truncEval] using polynomial_eval_isLittleO_of_dvd h

theorem add (hf : HasAsymptoticSeries f a) (hg : HasAsymptoticSeries g b) :
    HasAsymptoticSeries (f + g) (a + b) := by
  intro N
  refine ((hf N).add (hg N)).congr_left ?_
  intro x
  simp only [Pi.add_apply, truncEval, map_add, Polynomial.eval_add]
  ring

private theorem mul_trunc_error (a b : ℂ⟦X⟧) (N : ℕ) :
    (fun x : ℝ ↦ truncEval N a x * truncEval N b x - truncEval N (a * b) x)
      =o[𝓝[>] (0 : ℝ)] fun x ↦ (x : ℂ) ^ N := by
  let p := trunc (N + 1) a * trunc (N + 1) b - trunc (N + 1) (a * b)
  have hdiv : Polynomial.X ^ (N + 1) ∣ p := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro m hm
    simp only [p, Polynomial.coeff_sub, coeff_trunc, ite_eq_left hm]
    rw [coeff_mul_eq_coeff_trunc_mul_trunc _ _ hm, ← Polynomial.coe_mul, Polynomial.coeff_coe,
      sub_self]
  simpa only [p, truncEval, Polynomial.eval_mul, Polynomial.eval_sub] using
    polynomial_eval_isLittleO_of_dvd hdiv

theorem mul (hf : HasAsymptoticSeries f a) (hg : HasAsymptoticSeries g b) :
    HasAsymptoticSeries (f * g) (a * b) := by
  intro N
  have h₁ : (fun x ↦ (f x - truncEval N a x) * g x)
      =o[𝓝[>] (0 : ℝ)] fun x ↦ (x : ℂ) ^ N := by
    simpa only [mul_one] using (hf N).mul_isBigO hg.isBigO_one
  have h₂ : (fun x ↦ (g x - truncEval N b x) * truncEval N a x)
      =o[𝓝[>] (0 : ℝ)] fun x ↦ (x : ℂ) ^ N := by
    simpa only [mul_one] using (hg N).mul_isBigO (truncEval_isBigO_one N a)
  have h₃ := mul_trunc_error a b N
  have h : (fun x : ℝ ↦ (f x - truncEval N a x) * g x +
      (g x - truncEval N b x) * truncEval N a x +
      (truncEval N a x * truncEval N b x - truncEval N (a * b) x))
        =o[𝓝[>] (0 : ℝ)] (fun x ↦ (x : ℂ) ^ N) :=
    (h₁.add h₂).add h₃
  refine h.congr_left (fun x ↦ ?_)
  simp only [Pi.mul_apply]
  ring

theorem eq_zero_of_eventually_zero (hf : HasAsymptoticSeries f a)
    (hz : f =ᶠ[𝓝[>] (0 : ℝ)] 0) : a = 0 := by
  by_contra hne
  have hex : ∃ m : ℕ, coeff m a ≠ 0 := by
    by_contra! h
    exact hne (by ext m; simpa only [map_zero] using h m)
  let n := Nat.find hex
  have hn : coeff n a ≠ 0 := Nat.find_spec hex
  have hbefore : ∀ m < n, coeff m a = 0 :=
    fun m hm ↦ not_not.mp (Nat.find_min hex hm)
  have htrunc : trunc (n + 1) a = Polynomial.monomial n (coeff n a) := by
    ext m
    rw [coeff_trunc, Polynomial.coeff_monomial]
    by_cases hmn : m = n
    · subst m; simp
    · by_cases hml : m < n
      · simp [hmn, hml.trans (Nat.lt_succ_self n), hbefore m hml]
      · simp [hmn, show ¬ m < n + 1 by omega]
  have hl : (fun x : ℝ ↦ -(coeff n a * (x : ℂ) ^ n))
      =o[𝓝[>] (0 : ℝ)] fun x ↦ (x : ℂ) ^ n := by
    apply (hf n).congr' ?_ EventuallyEq.rfl
    filter_upwards [hz] with x hx
    simpa only [Pi.zero_apply, truncEval, htrunc, Polynomial.eval_monomial, zero_sub] using
      congrArg (· - coeff n a * (x : ℂ) ^ n) hx
  have hlim := hl.tendsto_div_nhds_zero
  have hconst : (fun _ : ℝ ↦ -coeff n a) =ᶠ[𝓝[>] (0 : ℝ)]
      fun x ↦ (-(coeff n a * (x : ℂ) ^ n)) / (x : ℂ) ^ n := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with x hx
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    rw [neg_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hx')]
  have heq := tendsto_nhds_unique (hlim.congr' hconst.symm) tendsto_const_nhds
  exact hn (neg_eq_zero.mp heq.symm)

theorem eval₂ {R ι : Type*} [CommRing R] (φ : R →+* ℝ → ℂ) (ψ : R →+* ℂ⟦X⟧)
    (hcoef : ∀ r : R, HasAsymptoticSeries (φ r) (ψ r))
    {f : ι → ℝ → ℂ} {a : ι → ℂ⟦X⟧} (hjet : ∀ i, HasAsymptoticSeries (f i) (a i))
    (P : MvPolynomial ι R) : HasAsymptoticSeries (P.eval₂ φ f) (P.eval₂ ψ a) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval₂_C] using hcoef r
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using hp.add hq
  | mul_X p i hp => simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using hp.mul (hjet i)

end HasAsymptoticSeries

/-- If a real-variable polynomial identity holds near zero and each jet has an asymptotic
series, the same polynomial identity holds in the formal jets. -/
theorem formal_eval₂_eq_zero_of_asymptoticSeries
    {R ι : Type*} [CommRing R] (φ : R →+* ℝ → ℂ) (ψ : R →+* ℂ⟦X⟧)
    (hcoef : ∀ r : R, HasAsymptoticSeries (φ r) (ψ r))
    {f : ι → ℝ → ℂ} {a : ι → ℂ⟦X⟧} (hjet : ∀ i, HasAsymptoticSeries (f i) (a i))
    (P : MvPolynomial ι R) (hEq : P.eval₂ φ f =ᶠ[𝓝[>] (0 : ℝ)] 0) :
    P.eval₂ ψ a = 0 :=
  (HasAsymptoticSeries.eval₂ φ ψ hcoef hjet P).eq_zero_of_eventually_zero hEq

/-- Pointwise evaluation of a polynomial in the variable `h` on the real ray. -/
noncomputable def polynomialRayEval : Polynomial ℂ →+* (ℝ → ℂ) where
  toFun p x := p.eval (x : ℂ)
  map_zero' := by ext x; simp
  map_one' := by ext x; simp
  map_add' p q := by ext x; simp
  map_mul' p q := by ext x; simp

/-- Polynomial coefficients in the real variable `h` are included as ordinary formal
power series coefficients. -/
theorem formal_polynomial_identity_of_asymptoticSeries
    {ι : Type*} {f : ι → ℝ → ℂ} {a : ι → ℂ⟦X⟧}
    (hjet : ∀ i, HasAsymptoticSeries (f i) (a i)) (P : MvPolynomial ι (Polynomial ℂ))
    (hEq : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ),
      P.eval₂ (Polynomial.evalRingHom (x : ℂ)) (fun i ↦ f i x) = 0) :
    P.eval₂ Polynomial.coeToPowerSeries.ringHom a = 0 := by
  refine formal_eval₂_eq_zero_of_asymptoticSeries polynomialRayEval
    Polynomial.coeToPowerSeries.ringHom HasAsymptoticSeries.polynomial hjet P ?_
  filter_upwards [hEq] with x hx
  have hx' : (P.eval₂ polynomialRayEval f) x =
      P.eval₂ (Polynomial.evalRingHom (x : ℂ)) (fun i ↦ f i x) := by
    change Pi.evalRingHom (fun _ : ℝ ↦ ℂ) x (P.eval₂ polynomialRayEval f) = _
    rw [MvPolynomial.hom_eval₂]
    rfl
  exact hx'.trans hx

/-- Coefficient inclusion preserves the nonzero polynomial as well as the relation. -/
theorem nonzero_formal_relation_of_asymptoticSeries
    {ι : Type*} {f : ι → ℝ → ℂ} {a : ι → ℂ⟦X⟧}
    (hjet : ∀ i, HasAsymptoticSeries (f i) (a i))
    {P : MvPolynomial ι (Polynomial ℂ)} (hP : P ≠ 0)
    (hEq : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ),
      P.eval₂ (Polynomial.evalRingHom (x : ℂ)) (fun i ↦ f i x) = 0) :
    ∃ Q : MvPolynomial ι ℂ⟦X⟧, Q ≠ 0 ∧ Q.eval a = 0 := by
  refine ⟨MvPolynomial.map Polynomial.coeToPowerSeries.ringHom P, ?_, ?_⟩
  · have hcoe : Function.Injective
      (Polynomial.coeToPowerSeries.ringHom : Polynomial ℂ →+* ℂ⟦X⟧) := Polynomial.coe_injective ℂ
    have hi := MvPolynomial.map_injective (σ := ι) _ hcoe
    simpa only [map_zero] using hi.ne hP
  · rw [MvPolynomial.eval_map]
    exact formal_polynomial_identity_of_asymptoticSeries hjet P hEq

end AmericanPut.Formal
