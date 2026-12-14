import AmericanPut.Analysis.AnalyticExtension
import AmericanPut.Analysis.MeromorphicGerm
import AmericanPut.Analysis.Normalization
import AmericanPut.Analysis.TimeSubstitution
import AmericanPut.Formal.Asymptotic
import AmericanPut.Formal.SectorWeighting

/-!
# Transporting a boundary relation through the normalization

Differential algebraicity survives the time change, logarithm, and
exponential in Section 3. The resulting relation passes to formal jets
when their derivative asymptotics are available.
-/

namespace AmericanPut.Analysis

open Filter Set AmericanPut.Formal
open scoped Topology PowerSeries

theorem eventually_iteratedDeriv_eq {f g : ℝ → ℂ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) (n : ℕ) : iteratedDeriv n f =ᶠ[𝓝 x] iteratedDeriv n g := by
  have h' : f =ᶠ[𝓝[Set.univ] x] g := by simpa only [nhdsWithin_univ] using h
  simpa only [nhdsWithin_univ, iteratedDerivWithin_univ] using h'.iteratedDerivWithin n

theorem iteratedDeriv_ofReal_at {f : ℝ → ℝ} {t : ℝ}
    (hf : AnalyticAt ℝ f t) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ ↦ (f x : ℂ)) t = Complex.ofReal (iteratedDeriv n f t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun x : ℝ ↦ (f x : ℂ)) =ᶠ[𝓝 t]
        fun x ↦ Complex.ofReal (iteratedDeriv n f x) := by
      filter_upwards [hf.eventually_analyticAt] with x hx
      exact ih hx
    rw [heq.deriv_eq]
    have hd : DifferentiableAt ℝ (iteratedDeriv n f) t := by
      rw [iteratedDeriv_eq_iterate]
      exact (hf.iterated_deriv n).differentiableAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv

/-- The normalized gap is real analytic on positive maturities whenever the boundary is. -/
theorem analyticOnNhd_rescaledGap (p : Parameters) (b : ℝ → ℝ)
    (hA : AnalyticOnNhd ℝ b (Ioi 0)) (hPos : ∀ t > 0, 0 < b t) :
    AnalyticOnNhd ℝ (rescaledGap p b) (Ioi 0) := by
  intro t ht
  have hT : 0 < t / timeScale p := div_pos ht (timeScale_pos p)
  have hScale : AnalyticAt ℝ (fun x : ℝ ↦ x / timeScale p) t := by fun_prop
  have hba : AnalyticAt ℝ b (t / timeScale p) := hA _ hT
  have hbcomp : AnalyticAt ℝ (fun x : ℝ ↦ b (x / timeScale p)) t :=
    hba.comp (g := b) (f := fun x : ℝ ↦ x / timeScale p) hScale
  have hVal : AnalyticAt ℝ (fun x : ℝ ↦ b (x / timeScale p) / p.strike) t :=
    hbcomp.fun_div analyticAt_const p.strike_pos.ne'
  have hLog := hVal.log (div_pos (hPos _ hT) p.strike_pos)
  have hDiv : AnalyticAt ℝ
      (fun x : ℝ ↦ -(Real.log (b (x / timeScale p) / p.strike)) / (1 + rho p)) t :=
    hLog.neg.fun_div analyticAt_const (one_add_rho_pos p).ne'
  exact analyticAt_rexp.fun_mul (analyticAt_const.fun_sub hDiv)

theorem analyticAt_evalPolynomialJets {m : ℕ} {g : ℝ → ℝ} {t : ℝ}
    (hg : AnalyticAt ℝ g t) (Q : MvPolynomial (Fin m) (Polynomial ℂ)) :
    AnalyticAt ℝ (fun x : ℝ ↦ Q.eval₂ (Polynomial.evalRingHom (x : ℂ))
      (fun i ↦ Complex.ofReal (iteratedDeriv i.val g x))) t := by
  let v (i : Fin m) := fun x : ℝ ↦ Complex.ofReal (iteratedDeriv i.val g x)
  have hv (i : Fin m) : AnalyticAt ℝ (v i) t := by
    change AnalyticAt ℝ (fun x : ℝ ↦ Complex.ofReal (iteratedDeriv i.val g x)) t
    rw [iteratedDeriv_eq_iterate]
    exact (Complex.ofRealCLM.analyticAt _).comp (hg.iterated_deriv i.val)
  have hcoef (q : Polynomial ℂ) : AnalyticAt ℝ (fun x : ℝ ↦ q.eval (x : ℂ)) t := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simpa only [Polynomial.eval_add] using hp.fun_add hq
    | monomial e c =>
      simp only [Polynomial.eval_monomial]
      have hcast : AnalyticAt ℝ (fun x : ℝ ↦ Complex.ofReal x) t :=
        Complex.ofRealCLM.analyticAt t
      exact (analyticAt_const (v := c)).fun_mul (hcast.fun_pow e)
  change AnalyticAt ℝ (fun x : ℝ ↦ Q.eval₂ (Polynomial.evalRingHom (x : ℂ)) (fun i ↦ v i x)) t
  induction Q using MvPolynomial.induction_on with
  | C q =>
    simp only [MvPolynomial.eval₂_C]
    exact hcoef q
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using hp.fun_mul (hv i)

/-- A relation for the boundary on positive times gives a nonzero polynomial
relation for the normalized gap on the positive axis. -/
theorem normalized_gap_polynomial_relation
    (p : Parameters) (b : ℝ → ℝ)
    (hA : AnalyticOnNhd ℝ b (Ioi 0)) (hPos : ∀ t > 0, 0 < b t)
    {n : ℕ} {P : MvPolynomial (Fin (n + 2)) ℂ} (hP : P ≠ 0)
    (heq : EqOn (evalDifferentialPolynomial P b) 0 (Ioi 0)) :
    ∃ m : ℕ, ∃ Q : MvPolynomial (Fin m) (Polynomial ℂ), Q ≠ 0 ∧
      ∀ᶠ t : ℝ in atTop, Q.eval₂ (Polynomial.evalRingHom (t : ℂ))
        (fun i ↦ Complex.ofReal (iteratedDeriv i.val (rescaledGap p b) t)) = 0 := by
  let s : ℝ := 1
  have hs : 0 < s := one_pos
  obtain ⟨B, hB, hReal⟩ := holomorphic_extension_of_real_analytic (hA s hs)
  let a := (timeScale p)⁻¹
  let t₀ := timeScale p * s
  have ha : a ≠ 0 := inv_ne_zero (timeScale_pos p).ne'
  have ht₀ : 0 < t₀ := mul_pos (timeScale_pos p) hs
  have htime : a * t₀ = s := by
    change (timeScale p)⁻¹ * (timeScale p * s) = s
    rw [← mul_assoc, inv_mul_cancel₀ (timeScale_pos p).ne', one_mul]
  have hLoc : ∀ᶠ x : ℝ in 𝓝[≠] (a * t₀),
      P.eval (Fin.cons (x : ℂ) (fun i : Fin (n + 1) ↦
        iteratedDeriv i.val (fun y : ℝ ↦ (b y : ℂ)) x)) = 0 := by
    rw [htime]
    have hsN : ∀ᶠ x : ℝ in 𝓝 s, 0 < x := isOpen_Ioi.mem_nhds (show s ∈ Ioi 0 from hs)
    filter_upwards [hsN.filter_mono nhdsWithin_le_nhds] with x hx
    have hval : (Fin.cons (x : ℂ) (fun i : Fin (n + 1) ↦
      iteratedDeriv i.val (fun y : ℝ ↦ (b y : ℂ)) x)) =
        Fin.cases (motive := fun _ ↦ ℂ) (x : ℂ)
          (fun i : Fin (n + 1) ↦ Complex.ofReal (iteratedDeriv i.val b x)) := by
      funext i
      refine Fin.cases rfl (fun j ↦ ?_) i
      simp only [Fin.cons_succ, Fin.cases_succ, iteratedDeriv_ofReal_at (hA x hx)]
    rw [hval]
    exact heq hx
  obtain ⟨Qsmall, hQsmall, hSmall⟩ := scaled_time_polynomial_relation ha hP hLoc
  let Bscaled (w : ℂ) := B ((a : ℂ) * w)
  have htcomplex : (a : ℂ) * (t₀ : ℂ) = (s : ℂ) := by exact_mod_cast htime
  have hBscaled : AnalyticAt ℂ Bscaled (t₀ : ℂ) := by
    have hmul : AnalyticAt ℂ (fun w : ℂ ↦ (a : ℂ) * w) (t₀ : ℂ) := by fun_prop
    exact hB.comp_of_eq hmul htcomplex
  have hRealScaled : (fun x : ℝ ↦ Bscaled (x : ℂ)) =ᶠ[𝓝 t₀]
      fun x ↦ (b (a * x) : ℂ) := by
    have hlim : Tendsto (fun x : ℝ ↦ a * x) (𝓝 t₀) (𝓝 s) := by
      rw [← htime]
      exact (continuous_const.mul continuous_id).tendsto _
    simpa only [Bscaled, Complex.ofReal_mul, Function.comp_def] using hReal.comp_tendsto hlim
  let Qcoeff := splitTime (n + 1) Qsmall
  have hQcoeff : Qcoeff ≠ 0 := by
    simpa only [Qcoeff, map_zero] using (splitTime (n + 1)).injective.ne hQsmall
  have hBrel : ∀ᶠ t : ℝ in 𝓝[≠] t₀, Qcoeff.eval₂ (Polynomial.evalRingHom (t : ℂ))
      (fun i ↦ iteratedDeriv i.val (fun x : ℝ ↦ Bscaled (x : ℂ)) t) = 0 := by
    have hall := eventually_all.mpr (fun i : Fin (n + 1) ↦
      (eventually_iteratedDeriv_eq hRealScaled i.val).filter_mono
        (show 𝓝[≠] t₀ ≤ 𝓝 t₀ from nhdsWithin_le_nhds))
    filter_upwards [hSmall, hall] with t ht hj
    change (splitTime (n + 1) Qsmall).eval₂ _ _ = 0
    rw [eval_splitTime, show
      (fun i : Fin (n + 1) ↦ iteratedDeriv i.val (fun x : ℝ ↦ Bscaled (x : ℂ)) t) =
        (fun i : Fin (n + 1) ↦ iteratedDeriv i.val (fun x : ℝ ↦ (b (a * x) : ℂ)) t) from
          funext hj]
    exact ht
  have hBda := MeromorphicGerm.isDA_of_real_polynomial_relation hBscaled hQcoeff hBrel
  have hslit : Bscaled (t₀ : ℂ) / (p.strike : ℂ) ∈ Complex.slitPlane := by
    rw [hRealScaled.eq_of_nhds, htime, ← Complex.ofReal_div, Complex.ofReal_mem_slitPlane]
    exact div_pos (hPos s hs) p.strike_pos
  have hGapda := MeromorphicGerm.complexGap_isDA
    (μ := (mu p : ℂ)) (ρ := (rho p : ℂ)) hBscaled hslit hBda
  let Gap := MeromorphicGerm.complexGap Bscaled (p.strike : ℂ) (mu p : ℂ) (rho p : ℂ)
  have hGapA : AnalyticAt ℂ Gap (t₀ : ℂ) :=
    MeromorphicGerm.analyticAt_complexGap hBscaled hslit
  obtain ⟨m, R, hR, hRel⟩ := MeromorphicGerm.real_polynomial_relation_of_isDA hGapA hGapda
  have htN : ∀ᶠ t : ℝ in 𝓝 t₀, 0 < t := isOpen_Ioi.mem_nhds (show t₀ ∈ Ioi 0 from ht₀)
  have hGapReal : (fun t : ℝ ↦ Gap (t : ℂ)) =ᶠ[𝓝 t₀] fun t ↦ (rescaledGap p b t : ℂ) := by
    filter_upwards [hRealScaled, htN] with t hrt ht
    have harg : a * t = t / timeScale p := by simp [a, div_eq_mul_inv, mul_comm]
    have hpos : 0 ≤ b (t / timeScale p) / p.strike :=
      (div_pos (hPos _ (div_pos ht (timeScale_pos p))) p.strike_pos).le
    simp only [Gap, MeromorphicGerm.complexGap, hrt, harg, rescaledGap, boundaryGap, logBoundary,
      sub_neg_eq_add, neg_div, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_log hpos]
  have hGapAnalytic := analyticOnNhd_rescaledGap p b hA hPos
  have hLocGap : ∀ᶠ t : ℝ in 𝓝[≠] t₀,
      R.eval₂ (Polynomial.evalRingHom (t : ℂ)) (fun i ↦
        Complex.ofReal (iteratedDeriv i.val (rescaledGap p b) t)) = 0 := by
    have hall := eventually_all.mpr (fun i : Fin m ↦
      (eventually_iteratedDeriv_eq hGapReal i.val).filter_mono
        (show 𝓝[≠] t₀ ≤ 𝓝 t₀ from nhdsWithin_le_nhds))
    filter_upwards [hRel, hall, htN.filter_mono nhdsWithin_le_nhds]
      with t hRt hjet ht
    have heval : (fun i : Fin m ↦ iteratedDeriv i.val (fun x : ℝ ↦ Gap (x : ℂ)) t) =
        (fun i : Fin m ↦ Complex.ofReal (iteratedDeriv i.val (rescaledGap p b) t)) :=
      funext fun i ↦ (hjet i).trans (iteratedDeriv_ofReal_at (hGapAnalytic t ht) i.val)
    rwa [heval] at hRt
  refine ⟨m, R, hR, ?_⟩
  have hS : AnalyticOnNhd ℝ (fun t : ℝ ↦ R.eval₂ (Polynomial.evalRingHom (t : ℂ))
      (fun i ↦ Complex.ofReal (iteratedDeriv i.val (rescaledGap p b) t))) (Ioi 0) :=
    fun t ht ↦ analyticAt_evalPolynomialJets (hGapAnalytic t ht) R
  have hrealIdentity := hS.eqOn_of_preconnected_of_frequently_eq
    (fun _ _ ↦ analyticAt_const) (convex_Ioi (0 : ℝ)).isPreconnected ht₀ hLocGap.frequently
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact hrealIdentity ht

/-- A put-boundary relation and derivative asymptotics of the normalized gap yield
a nonzero formal differential equation over polynomial coefficients. -/
theorem formal_gap_relation_of_boundary
    (p : Parameters) (b : ℝ → ℝ)
    (hA : AnalyticOnNhd ℝ b (Ioi 0)) (hPos : ∀ t > 0, 0 < b t)
    {n : ℕ} {P : MvPolynomial (Fin (n + 2)) ℂ} (hP : P ≠ 0)
    (heq : EqOn (evalDifferentialPolynomial P b) 0 (Ioi 0))
    (series : ℕ → ℂ⟦X⟧)
    (hseries : ∀ j : ℕ, HasAsymptoticSeries
      (fun h : ℝ ↦ Complex.ofReal (iteratedDeriv j (rescaledGap p b) (h ^ 2)⁻¹)) (series j)) :
    ∃ m : ℕ, ∃ Q : MvPolynomial (Fin m) (Polynomial ℂ), Q ≠ 0 ∧
      Q.eval₂ Polynomial.coeToPowerSeries.ringHom (fun i ↦ series i.val) = 0 := by
  obtain ⟨m, Q, hQ, hlarge⟩ := normalized_gap_polynomial_relation p b hA hPos hP heq
  let q := (timeAsCoefficients (Fin m)).symm Q
  have hq : q ≠ 0 := by
    simpa only [q, map_zero] using (timeAsCoefficients (Fin m)).symm.injective.ne hQ
  let v (i : Fin m) (t : ℝ) := Complex.ofReal (iteratedDeriv i.val (rescaledGap p b) t)
  have hqeval : ∀ᶠ t : ℝ in atTop,
      q.eval₂ (MvPolynomial.eval (fun i : Fin m ↦ v i t)) (t : ℂ) = 0 := by
    filter_upwards [hlarge] with t ht
    have hqQ : timeAsCoefficients (Fin m) q = Q := AlgEquiv.apply_symm_apply _ _
    have hEval := eval_timeAsCoefficients q (t : ℂ) (fun i ↦ v i t)
    rw [hqQ] at hEval
    exact hEval.symm.trans ht
  obtain ⟨R, hR, he⟩ := inverse_square_polynomial_relation q hq v hqeval
  have hform : R.eval₂ Polynomial.coeToPowerSeries.ringHom (fun i ↦ series i.val) = 0 :=
    formal_polynomial_identity_of_asymptoticSeries (f := fun i h ↦ v i (h ^ 2)⁻¹)
      (fun i ↦ hseries i.val) R he
  exact ⟨m, R, hR, hform⟩

/-- The equation of the zeroth (unnormalized) sector can be chosen with polynomial
coefficient kernels vanishing continuously at the cut origin. -/
theorem regular_zerothSector_relation_of_boundary
    (p : Parameters) (b : ℝ → ℝ)
    (hA : AnalyticOnNhd ℝ b (Ioi 0)) (hPos : ∀ t > 0, 0 < b t)
    {n : ℕ} {P : MvPolynomial (Fin (n + 2)) ℂ} (hP : P ≠ 0)
    (heq : EqOn (evalDifferentialPolynomial P b) 0 (Ioi 0)) (y : ℂ⟦X⟧)
    (hseries : ∀ j : ℕ, HasAsymptoticSeries
      (fun h : ℝ ↦ Complex.ofReal (iteratedDeriv j (rescaledGap p b) (h ^ 2)⁻¹))
      ((rawSectorDeriv 0)^[j] y)) :
    ∃ m : ℕ, ∃ Q : MvPolynomial (Fin m) (Polynomial ℂ), Q ≠ 0 ∧
      (∀ e, Polynomial.X ^ 4 ∣ Q.coeff e) ∧
      Q.eval₂ Polynomial.coeToPowerSeries.ringHom (fun i ↦ (rawSectorDeriv 0)^[i.val] y) = 0 := by
  obtain ⟨m, Q, hQ, hRel⟩ := formal_gap_relation_of_boundary p b hA hPos hP heq
    (fun j ↦ (rawSectorDeriv 0)^[j] y) hseries
  refine ⟨m, MvPolynomial.C ((Polynomial.X : Polynomial ℂ) ^ 4) * Q, ?_, ?_, ?_⟩
  · exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ Polynomial.X_ne_zero)) hQ
  · intro e
    rw [MvPolynomial.coeff_C_mul]
    exact dvd_mul_right _ _
  · rw [MvPolynomial.eval₂_mul, hRel, mul_zero]

end AmericanPut.Analysis
