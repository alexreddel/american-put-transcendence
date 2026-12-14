import AmericanPut.Analysis.QuadrantContinuation

/-!
# Convolution polynomial transfer

A differential polynomial in the germ becomes a finite sum of convolution monomials.
Each monomial has one ordinary coefficient kernel and any finite list of jet factors.
A shifted jet uses `(-x - n)^j` in coefficient `n`. This is the ray-side identity
behind the formal substitution `∂ₜ ↦ ∂ₜ - n` on the `n`th sector.
-/

open Set
open scoped BigOperators

namespace AmericanPut

/-- A ray-side derivative factor. -/
noncomputable def rayJet (j : ℕ) (Y : ℝ → ℂ) (x : ℝ) : ℂ := (- (x : ℂ)) ^ j * Y x

/-- The coefficient of a ray-side derivative factor after an integer shift. -/
noncomputable def shiftJet (j n : ℕ) (W : ℝ → ℂ) (y : ℝ) : ℂ :=
  (- (y : ℂ) - n) ^ j * W y

theorem rayJet_integerShiftSum (j : ℕ) (W : ℕ → ℝ → ℂ) :
    rayJet j (integerShiftSum W) = integerShiftSum (fun n ↦ shiftJet j n (W n)) := by
  ext x
  unfold rayJet
  rw [mul_integerShiftSum (fun y ↦ (- (y : ℂ)) ^ j)]
  congr 1
  ext n y
  unfold shiftJet
  rw [Complex.ofReal_add, Complex.ofReal_natCast, neg_add_rev, sub_eq_add_neg, add_comm]

/-- A convolution monomial, with a coefficient kernel even when its list of jets is empty. -/
noncomputable def convolutionMonomial (K Y : ℝ → ℂ) : List ℕ → ℝ → ℂ
  | [] => K
  | j :: js => rayConvolution (rayJet j Y) (convolutionMonomial K Y js)

/-- Expansion coefficients of a convolution monomial in the integer shifts. -/
noncomputable def convolutionMonomialCoeffs (K : ℝ → ℂ) (W : ℕ → ℝ → ℂ) :
    List ℕ → ℕ → ℝ → ℂ
  | [] => fun n ↦ if n = 0 then K else 0
  | j :: js => shiftConvolution (fun n ↦ shiftJet j n (W n)) (convolutionMonomialCoeffs K W js)

private theorem continuous_shiftJet {W : ℝ → ℂ} (hW : Continuous W) (j n : ℕ) :
    Continuous (shiftJet j n W) := by
  unfold shiftJet
  fun_prop

private theorem continuous_convolutionMonomialCoeffs {K : ℝ → ℂ} {W : ℕ → ℝ → ℂ}
    (hK : Continuous K) (hW : ∀ n, Continuous (W n)) (js : List ℕ) (n : ℕ) :
    Continuous (convolutionMonomialCoeffs K W js n) := by
  induction js generalizing n with
  | nil =>
    simp only [convolutionMonomialCoeffs]
    split
    · exact hK
    · exact continuous_const
  | cons j js ih =>
    simp only [convolutionMonomialCoeffs]
    exact continuous_finsetSum _ fun p _ ↦
      continuous_rayConvolution (continuous_shiftJet (hW p.1) j p.1) (ih p.2)

private theorem convolutionMonomialCoeffs_at_zero {K : ℝ → ℂ} (hK0 : K 0 = 0)
    (W : ℕ → ℝ → ℂ) (js : List ℕ) (n : ℕ) : convolutionMonomialCoeffs K W js n 0 = 0 := by
  cases js with
  | nil => by_cases hn : n = 0 <;> simp [convolutionMonomialCoeffs, hn, hK0]
  | cons j js => simp [convolutionMonomialCoeffs, shiftConvolution]

private theorem convolutionMonomial_integerShiftSum {K : ℝ → ℂ} {W : ℕ → ℝ → ℂ}
    (hK : Continuous K) (hK0 : ∀ x ≤ 0, K x = 0)
    (hW : ∀ n, Continuous (W n)) (hW0 : ∀ n, W n 0 = 0) (js : List ℕ) :
    convolutionMonomial K (integerShiftSum W) js = integerShiftSum (convolutionMonomialCoeffs K W js) := by
  induction js with
  | nil =>
    ext x
    simp only [convolutionMonomial, convolutionMonomialCoeffs]
    by_cases hx : 0 < x
    · exact (integerShiftSum_at_zero_index hx).symm
    · rw [hK0 x (le_of_not_gt hx), integerShiftSum_apply_of_nonpos _ (le_of_not_gt hx)]
  | cons j js ih =>
    rw [convolutionMonomial, convolutionMonomialCoeffs, ih, rayJet_integerShiftSum]
    exact rayConvolution_integerShiftSum (fun n ↦ continuous_shiftJet (hW n) j n)
      (continuous_convolutionMonomialCoeffs hK hW js) (fun n ↦ by simp [shiftJet, hW0 n])
      (convolutionMonomialCoeffs_at_zero (hK0 0 le_rfl) W js)

/-- A finite sum of convolution monomials. The kernels include any polynomial coefficients. -/
noncomputable def convolutionPolynomial {ι : Type*} (s : Finset ι)
    (K : ι → ℝ → ℂ) (jets : ι → List ℕ) (Y : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ i ∈ s, convolutionMonomial (K i) Y (jets i) x

/-- Shift coefficients of a finite sum of convolution monomials. -/
noncomputable def convolutionPolynomialCoeffs {ι : Type*} (s : Finset ι) (K : ι → ℝ → ℂ)
    (jets : ι → List ℕ) (W : ℕ → ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  ∑ i ∈ s, convolutionMonomialCoeffs (K i) W (jets i) n x

/-- An evaluated convolution polynomial of a shifted sum is the sum of its shift coefficients. -/
theorem convolutionPolynomial_integerShiftSum {ι : Type*} (s : Finset ι)
    {K : ι → ℝ → ℂ} (jets : ι → List ℕ) {W : ℕ → ℝ → ℂ}
    (hK : ∀ i ∈ s, Continuous (K i)) (hK0 : ∀ i ∈ s, ∀ x ≤ 0, K i x = 0)
    (hW : ∀ n, Continuous (W n)) (hW0 : ∀ n, W n 0 = 0) :
    convolutionPolynomial s K jets (integerShiftSum W) =
      integerShiftSum (convolutionPolynomialCoeffs s K jets W) := by
  ext x
  obtain ⟨N, hN⟩ := exists_nat_gt x
  rw [convolutionPolynomial, integerShiftSum_eq_sum hN.le]
  have hterm i (hi : i ∈ s) : convolutionMonomial (K i) (integerShiftSum W) (jets i) x =
      ∑ n ∈ Finset.range N, integerShift n (convolutionMonomialCoeffs (K i) W (jets i) n) x := by
    rw [convolutionMonomial_integerShiftSum (hK i hi) (hK0 i hi) hW hW0,
      integerShiftSum_eq_sum hN.le]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : (n : ℝ) < x
  · simp only [integerShift, ite_eq_left hn, convolutionPolynomialCoeffs]
  · simp [integerShift, hn]

private theorem hasQuadrantContinuation_shiftJet {f : ℝ → ℂ} (hf : HasQuadrantContinuation f)
    (j n : ℕ) : HasQuadrantContinuation (shiftJet j n f) := by
  have hpoly : HasQuadrantContinuation (fun y : ℝ ↦ (- (y : ℂ) - n) ^ j) :=
    ⟨fun z ↦ (-z - n) ^ j, ((analyticOnNhd_id.neg).sub analyticOnNhd_const).pow j,
      ((continuous_id.neg).sub continuous_const).pow j |>.continuousOn, fun _ _ ↦ rfl⟩
  exact hpoly.mul hf

/-- If the factors have holomorphic quadrant continuations, so does every coefficient of the
convolution polynomial. -/
theorem hasQuadrantContinuation_convolutionPolynomialCoeffs {ι : Type*} (s : Finset ι)
    {K : ι → ℝ → ℂ} (jets : ι → List ℕ) {W : ℕ → ℝ → ℂ}
    (hK : ∀ i ∈ s, HasQuadrantContinuation (K i)) (hW : ∀ n, HasQuadrantContinuation (W n))
    (n : ℕ) : HasQuadrantContinuation (convolutionPolynomialCoeffs s K jets W n) := by
  have hmonomial {J : ℝ → ℂ} (hJ : HasQuadrantContinuation J) (js : List ℕ) (m : ℕ) :
      HasQuadrantContinuation (convolutionMonomialCoeffs J W js m) := by
    induction js generalizing m with
    | nil =>
      simp only [convolutionMonomialCoeffs]
      split
      · exact hJ
      · exact HasQuadrantContinuation.zero
    | cons j js ih =>
      simp only [convolutionMonomialCoeffs]
      exact HasQuadrantContinuation.finset_sum _ fun p _ ↦
        (hasQuadrantContinuation_shiftJet (hW p.1) j p.1).rayConvolution (ih p.2)
  exact HasQuadrantContinuation.finset_sum s fun i hi ↦ hmonomial (hK i hi) (jets i) n

/-- A continuous quadrant trace whose representative also extends analytically across a short
initial interval. Convergent local Puiseux expansions supply this extra extension in Section 8. -/
def HasInitialQuadrantContinuation (f : ℝ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F upperRightQuadrant ∧
    ContinuousOn F upperRightQuadrantWithTrace ∧
    (∀ x : ℝ, 0 < x → F (x : ℂ) = f x) ∧
    ∃ ε > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) ε, AnalyticAt ℂ F (x : ℂ)

/-- An initially vanishing continuous quadrant trace vanishes over the whole ray. -/
theorem HasInitialQuadrantContinuation.eq_zero_of_eq_zero_on_Ioo {f : ℝ → ℂ}
    (hcon : HasInitialQuadrantContinuation f) {δ : ℝ} (hδ : 0 < δ)
    (hzero : ∀ x ∈ Ioo (0 : ℝ) δ, f x = 0) : ∀ x > 0, f x = 0 := by
  obtain ⟨F, hFa, hFc, hF, hgerm⟩ := hcon
  intro x hx
  rw [← hF x hx]
  exact trace_eq_zero_of_eq_zero_on_Ioo hFa hFc hgerm hδ
    (fun v hv ↦ (hF v hv.1).trans (hzero v hv)) x hx

/-- Convolution-polynomial transfer through the shift expansion. A zero identity on the
continued trace forces each individual shifted coefficient to vanish identically. -/
theorem convolutionPolynomialCoeffs_eq_zero {ι : Type*} (s : Finset ι)
    {K : ι → ℝ → ℂ} (jets : ι → List ℕ) {W : ℕ → ℝ → ℂ}
    (hK : ∀ i ∈ s, Continuous (K i)) (hK0 : ∀ i ∈ s, ∀ x ≤ 0, K i x = 0)
    (hW : ∀ n, Continuous (W n)) (hW0 : ∀ n, W n 0 = 0)
    (hcoeff : ∀ n, HasInitialQuadrantContinuation (convolutionPolynomialCoeffs s K jets W n))
    (hpoly : ∀ x > 0, convolutionPolynomial s K jets (integerShiftSum W) x = 0) :
    ∀ n x, 0 < x → convolutionPolynomialCoeffs s K jets W n x = 0 := by
  apply eq_zero_of_sum_integerShift _ (fun n ↦ (hcoeff n).eq_zero_of_eq_zero_on_Ioo zero_lt_one)
  intro n x hx
  have hsum := hpoly x ((Nat.cast_nonneg n).trans_lt hx.1)
  rw [convolutionPolynomial_integerShiftSum s jets hK hK0 hW hW0,
    integerShiftSum_eq_sum (N := n + 1) (by simpa only [Nat.cast_add, Nat.cast_one] using hx.2.le)]
    at hsum
  exact hsum

/-- A local identity on the continued trace suffices when both its polynomial evaluation and
its shifted coefficients have the stated analytic continuations. -/
theorem convolutionPolynomialCoeffs_eq_zero_of_initial {ι : Type*} (s : Finset ι)
    {K : ι → ℝ → ℂ} (jets : ι → List ℕ) {W : ℕ → ℝ → ℂ}
    (hK : ∀ i ∈ s, Continuous (K i)) (hK0 : ∀ i ∈ s, ∀ x ≤ 0, K i x = 0)
    (hW : ∀ n, Continuous (W n)) (hW0 : ∀ n, W n 0 = 0)
    (hcoeff : ∀ n, HasInitialQuadrantContinuation (convolutionPolynomialCoeffs s K jets W n))
    (hpoly : HasInitialQuadrantContinuation (convolutionPolynomial s K jets (integerShiftSum W)))
    {δ : ℝ} (hδ : 0 < δ)
    (hzero : ∀ x ∈ Ioo (0 : ℝ) δ, convolutionPolynomial s K jets (integerShiftSum W) x = 0) :
    ∀ n x, 0 < x → convolutionPolynomialCoeffs s K jets W n x = 0 :=
  convolutionPolynomialCoeffs_eq_zero s jets hK hK0 hW hW0 hcoeff
    (hpoly.eq_zero_of_eq_zero_on_Ioo hδ hzero)

end AmericanPut
