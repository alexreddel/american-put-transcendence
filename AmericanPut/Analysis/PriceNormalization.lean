import AmericanPut.Analysis.PriceAnalyticity
import AmericanPut.Analysis.PremiumDifference

/-!
# Time normalization of a price relation

A polynomial differential relation on a time tail survives positive linear
time scaling, subtraction from a stationary value, and multiplication by
an exponential factor.
-/

namespace AmericanPut.Analysis

open Complex Filter Set
open scoped PowerSeries Topology

private theorem exp_affine_germ_isDA {z c d : ℂ} {F : ℂ → ℂ} (hF : AnalyticAt ℂ F z)
    (hDA : DifferentialAlgebra.IsDA (MeromorphicGerm.rationalField z)
      (MeromorphicGerm.ofFunction F hF.meromorphicAt)) :
    DifferentialAlgebra.IsDA (MeromorphicGerm.rationalField z)
      (MeromorphicGerm.ofFunction (fun w ↦ Complex.exp w * (c - d * F w))
        (analyticAt_cexp.mul (analyticAt_const.sub (analyticAt_const.mul hF))).meromorphicAt) := by
  let g := MeromorphicGerm.ofFunction (z := z) F hF.meromorphicAt
  let E := MeromorphicGerm.ofFunction (z := z) Complex.exp analyticAt_cexp.meromorphicAt
  have he : MeromorphicGerm.ofFunction (z := z) (fun w ↦ Complex.exp w * (c - d * F w))
        (analyticAt_cexp.mul (analyticAt_const.sub (analyticAt_const.mul hF))).meromorphicAt =
      E * (MeromorphicGerm.constHom z c - MeromorphicGerm.constHom z d * g) := by
    apply Subtype.ext
    change (↑(fun w ↦ Complex.exp w * (c - d * F w)) : Germ (𝓝[≠] z) ℂ) =
      (↑Complex.exp : Germ (𝓝[≠] z) ℂ) * (↑(fun _ : ℂ ↦ c) - ↑(fun _ : ℂ ↦ d) * ↑F)
    rw [← Germ.coe_mul, ← Germ.coe_sub, ← Germ.coe_mul]
    rfl
  rw [he]
  exact (MeromorphicGerm.exp_isDA z).mul
    ((MeromorphicGerm.constant_isDA c).sub ((MeromorphicGerm.constant_isDA d).mul hDA))

set_option maxHeartbeats 1000000 in
/-- An eventual polynomial differential relation is preserved under affine
normalization of values and positive linear normalization of time. -/
theorem exp_affine_scaled_polynomial_relation {f : ℝ → ℝ} {a c d : ℝ} (ha : 0 < a)
    (hA : ∀ᶠ t : ℝ in atTop, AnalyticAt ℝ f t)
    {n : ℕ} {P : MvPolynomial (Fin (n + 2)) ℂ} (hP : P ≠ 0)
    (heq : ∀ᶠ t in atTop, evalDifferentialPolynomial P f t = 0) :
    ∃ m : ℕ, ∃ Q : MvPolynomial (Fin m) (Polynomial ℂ), Q ≠ 0 ∧
      ∀ᶠ t : ℝ in atTop, Q.eval₂ (Polynomial.evalRingHom (t : ℂ))
        (fun i ↦ Complex.ofReal (iteratedDeriv i.val (fun x ↦ Real.exp x * (c - d * f (a * x))) t)) = 0 := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hA.and heq)
  let s := T + 1
  let t₀ := s / a
  have hs : T < s := by dsimp [s]; linarith
  have htime : a * t₀ = s := by dsimp [t₀]; field_simp [ha.ne']
  obtain ⟨F, hF, hReal⟩ := holomorphic_extension_of_real_analytic (hT s hs.le).1
  have hLoc : ∀ᶠ x : ℝ in 𝓝[≠] (a * t₀),
      P.eval (Fin.cons (x : ℂ) (fun i : Fin (n + 1) ↦
        iteratedDeriv i.val (fun y : ℝ ↦ (f y : ℂ)) x)) = 0 := by
    rw [htime]
    have hNs : ∀ᶠ x : ℝ in 𝓝 s, T < x := Ioi_mem_nhds hs
    filter_upwards [hNs.filter_mono nhdsWithin_le_nhds] with x hx
    have hval : (Fin.cons (x : ℂ) (fun i : Fin (n + 1) ↦
      iteratedDeriv i.val (fun y : ℝ ↦ (f y : ℂ)) x)) =
        Fin.cases (motive := fun _ ↦ ℂ) (x : ℂ)
          (fun i : Fin (n + 1) ↦ Complex.ofReal (iteratedDeriv i.val f x)) := by
      funext i
      refine Fin.cases rfl (fun j ↦ ?_) i
      simp only [Fin.cons_succ, Fin.cases_succ, iteratedDeriv_ofReal_at (hT x hx.le).1]
    rw [hval]
    exact (hT x hx.le).2
  obtain ⟨Qscaled, hQscaled, hscaled⟩ := scaled_time_polynomial_relation ha.ne' hP hLoc
  let Fscaled (w : ℂ) := F ((a : ℂ) * w)
  have htcomplex : (a : ℂ) * (t₀ : ℂ) = (s : ℂ) := by exact_mod_cast htime
  have hFscaled : AnalyticAt ℂ Fscaled (t₀ : ℂ) := by
    have hmul : AnalyticAt ℂ (fun w : ℂ ↦ (a : ℂ) * w) (t₀ : ℂ) := by fun_prop
    exact hF.comp_of_eq hmul htcomplex
  have hRealScaled : (fun x : ℝ ↦ Fscaled (x : ℂ)) =ᶠ[𝓝 t₀]
      fun x ↦ (f (a * x) : ℂ) := by
    have hlim : Tendsto (fun x : ℝ ↦ a * x) (𝓝 t₀) (𝓝 s) := by
      rw [← htime]
      exact (continuous_const.mul continuous_id).tendsto _
    simpa only [Fscaled, ofReal_mul, Function.comp_def] using hReal.comp_tendsto hlim
  let Qcoeff := splitTime (n + 1) Qscaled
  have hQcoeff : Qcoeff ≠ 0 := by
    simpa only [Qcoeff, map_zero] using (splitTime (n + 1)).injective.ne hQscaled
  have hFrel : ∀ᶠ t : ℝ in 𝓝[≠] t₀, Qcoeff.eval₂ (Polynomial.evalRingHom (t : ℂ))
      (fun i ↦ iteratedDeriv i.val (fun x : ℝ ↦ Fscaled (x : ℂ)) t) = 0 := by
    have hall := eventually_all.mpr (fun i : Fin (n + 1) ↦
      (eventually_iteratedDeriv_eq hRealScaled i.val).filter_mono
        (show 𝓝[≠] t₀ ≤ 𝓝 t₀ from nhdsWithin_le_nhds))
    filter_upwards [hscaled, hall] with t ht hj
    change (splitTime (n + 1) Qscaled).eval₂ _ _ = 0
    rw [eval_splitTime, show
      (fun i : Fin (n + 1) ↦ iteratedDeriv i.val (fun x : ℝ ↦ Fscaled (x : ℂ)) t) =
        (fun i : Fin (n + 1) ↦ iteratedDeriv i.val (fun x : ℝ ↦ (f (a * x) : ℂ)) t) from
          funext hj]
    exact ht
  have hFDA := MeromorphicGerm.isDA_of_real_polynomial_relation hFscaled hQcoeff hFrel
  let g := fun t : ℝ ↦ Real.exp t * (c - d * f (a * t))
  let G := fun w : ℂ ↦ Complex.exp w * ((c : ℂ) - (d : ℂ) * Fscaled w)
  have hG : AnalyticAt ℂ G (t₀ : ℂ) :=
    analyticAt_cexp.mul (analyticAt_const.sub (analyticAt_const.mul hFscaled))
  obtain ⟨m, R, hR, hRel⟩ := MeromorphicGerm.real_polynomial_relation_of_isDA hG
    (exp_affine_germ_isDA (c := (c : ℂ)) (d := (d : ℂ)) hFscaled hFDA)
  have hGreal : (fun t : ℝ ↦ G (t : ℂ)) =ᶠ[𝓝 t₀] fun t ↦ (g t : ℂ) := by
    filter_upwards [hRealScaled] with t ht
    simp only [G, g, ht, ofReal_mul, ofReal_sub, ofReal_exp]
  have hSR : t₀ ∈ Ioi (T / a) := by
    change T / a < s / a
    exact div_lt_div_of_pos_right hs ha
  have hAg : AnalyticOnNhd ℝ g (Ioi (T / a)) := by
    intro t ht
    have ht' : T < a * t := by
      simpa only [mul_comm] using (div_lt_iff₀ ha).mp ht
    have hft : AnalyticAt ℝ (fun x ↦ f (a * x)) t :=
      (hT _ ht'.le).1.comp (f := fun x : ℝ ↦ a * x) (g := f) (by fun_prop)
    exact analyticAt_rexp.mul (analyticAt_const.sub (analyticAt_const.mul hft))
  have hLocg : ∀ᶠ t : ℝ in 𝓝[≠] t₀,
      R.eval₂ (Polynomial.evalRingHom (t : ℂ)) (fun i ↦
        Complex.ofReal (iteratedDeriv i.val g t)) = 0 := by
    have hN : ∀ᶠ t : ℝ in 𝓝[≠] t₀, t ∈ Ioi (T / a) :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hSR)
    have hall := eventually_all.mpr (fun i : Fin m ↦
      (eventually_iteratedDeriv_eq hGreal i.val).filter_mono
        (show 𝓝[≠] t₀ ≤ 𝓝 t₀ from nhdsWithin_le_nhds))
    filter_upwards [hRel, hall, hN] with t hRt hjet ht
    have heval : (fun i : Fin m ↦ iteratedDeriv i.val (fun x : ℝ ↦ G (x : ℂ)) t) =
        (fun i : Fin m ↦ Complex.ofReal (iteratedDeriv i.val g t)) :=
      funext fun i ↦ (hjet i).trans (iteratedDeriv_ofReal_at (hAg t ht) i.val)
    rwa [heval] at hRt
  have hS : AnalyticOnNhd ℝ (fun t : ℝ ↦ R.eval₂ (Polynomial.evalRingHom (t : ℂ))
      (fun i ↦ Complex.ofReal (iteratedDeriv i.val g t))) (Ioi (T / a)) :=
    fun t ht ↦ analyticAt_evalPolynomialJets (hAg t ht) R
  have hall := hS.eqOn_of_preconnected_of_frequently_eq
    (fun _ _ ↦ analyticAt_const) (convex_Ioi (T / a)).isPreconnected hSR hLocg.frequently
  exact ⟨m, R, hR, (eventually_gt_atTop (T / a)).mono fun _ ht ↦ hall ht⟩

theorem heatStock_mu (p : Parameters) : heatStock p (mu p) = perpetualBoundary p := by
  rw [heatStock, exp_log_scale, perpetualBoundary_eq_rho]

theorem heatStock_strictAnti (p : Parameters) : StrictAnti (heatStock p) := by
  intro x y hxy
  unfold heatStock
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_neg_left hxy (neg_neg_of_pos (one_add_rho_pos p)))) p.strike_pos

/-- Every stock above the perpetual threshold has a reflected logarithmic
coordinate to the left of the perpetual boundary. -/
theorem exists_heatStock_eq_of_perpetual_lt {p : Parameters} {stock : ℝ}
    (hstock : perpetualBoundary p < stock) : ∃ X < mu p, heatStock p X = stock := by
  let X := -Real.log (stock / p.strike) / (1 + rho p)
  have hx : -(1 + rho p) * X = Real.log (stock / p.strike) := by
    dsimp [X]
    field_simp [(one_add_rho_pos p).ne']
  have hstock₀ := (perpetualBoundary_pos p).trans hstock
  have hX : heatStock p X = stock := by
    rw [heatStock, hx, Real.exp_log (div_pos hstock₀ p.strike_pos)]
    field_simp [p.strike_pos.ne']
  refine ⟨X, ?_, hX⟩
  apply (heatStock_strictAnti p).lt_iff_gt.mp
  rwa [heatStock_mu, hX]

/-- A polynomial differential relation for the price on a time tail yields
a polynomial relation for the perpetual-minus-finite heat price. -/
theorem heatPremiumDifference_polynomial_relation {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hA : AnalyticOnNhd ℝ b (Ioi 0)) {X : ℝ} (hX : X < mu p)
    {n : ℕ} {P : MvPolynomial (Fin (n + 2)) ℂ} (hP : P ≠ 0)
    (hEq : ∀ᶠ t in atTop, evalDifferentialPolynomial P (premiumPut p b (heatStock p X)) t = 0) :
    ∃ m : ℕ, ∃ Q : MvPolynomial (Fin m) (Polynomial ℂ), Q ≠ 0 ∧
      ∀ᶠ t : ℝ in atTop, Q.eval₂ (Polynomial.evalRingHom (t : ℂ))
        (fun i ↦ Complex.ofReal (iteratedDeriv i.val (fun y ↦ heatPremiumDifference p b y X) t)) = 0 := by
  have hS : perpetualBoundary p < heatStock p X := heatStock_mu p ▸ heatStock_strictAnti p hX
  have hPrice := analyticOnNhd_premiumPut_continuation hb hA (heatStock p X)
  have hPriceTail := (eventually_mem_continuationMaturities hb hS).mono fun t ht ↦ hPrice t ht
  let c := perpetualHeatProfile p X
  let d := Real.exp (rho p * X) / p.strike
  let a := (timeScale p)⁻¹
  let g := fun t : ℝ ↦ Real.exp t * (c - d * premiumPut p b (heatStock p X) (a * t))
  have hEqPos {t : ℝ} (ht : 0 < t) : g t = heatPremiumDifference p b t X := by
    rw [heatPremiumDifference_of_pos ht, heatPerpetualPut, heatPremiumPut, Real.exp_add]
    simp only [g, c, d, a, div_eq_mul_inv, mul_comm ((timeScale p)⁻¹)]
    ring
  obtain ⟨m, Q, hQ, hQeq⟩ := exp_affine_scaled_polynomial_relation
    (a := a) (c := c) (d := d) (inv_pos.mpr (timeScale_pos p)) hPriceTail hP hEq
  refine ⟨m, Q, hQ, ?_⟩
  filter_upwards [hQeq, eventually_gt_atTop (0 : ℝ)] with t ht ht₀
  have hN : ∀ᶠ x : ℝ in 𝓝 t, 0 < x := Ioi_mem_nhds ht₀
  have hNear : g =ᶠ[𝓝 t] fun u ↦ heatPremiumDifference p b u X :=
    hN.mono fun _ hx ↦ hEqPos hx
  exact (by
    change Q.eval₂ (Polynomial.evalRingHom (t : ℂ))
      (fun i ↦ Complex.ofReal (iteratedDeriv i.val (fun u ↦ heatPremiumDifference p b u X) t)) = 0
    have hJets (i : Fin m) := hNear.iteratedDeriv_eq i.val
    simp only [← hJets]
    exact ht)

open AmericanPut.Formal in
/-- Taking asymptotic series of the jets converts an eventual differential
relation into a formal one. -/
theorem regular_zerothSector_relation_of_jet_asymptotics
    {f : ℝ → ℝ} {m : ℕ} {Q : MvPolynomial (Fin m) (Polynomial ℂ)} (hQ : Q ≠ 0)
    (heq : ∀ᶠ t : ℝ in atTop, Q.eval₂ (Polynomial.evalRingHom (t : ℂ))
      (fun i ↦ Complex.ofReal (iteratedDeriv i.val f t)) = 0)
    {y : PowerSeries ℂ} (hseries : ∀ j : ℕ, HasAsymptoticSeries
      (fun h : ℝ ↦ Complex.ofReal (iteratedDeriv j f (h ^ 2)⁻¹))
      ((rawSectorDeriv 0)^[j] y)) :
    ∃ R : MvPolynomial (Fin m) (Polynomial ℂ), R ≠ 0 ∧
      (∀ e, Polynomial.X ^ 4 ∣ R.coeff e) ∧
      R.eval₂ Polynomial.coeToPowerSeries.ringHom (fun i ↦ (rawSectorDeriv 0)^[i.val] y) = 0 := by
  let q := (timeAsCoefficients (Fin m)).symm Q
  have hq : q ≠ 0 := by
    simpa only [q, map_zero] using (timeAsCoefficients (Fin m)).symm.injective.ne hQ
  let v (i : Fin m) (t : ℝ) := Complex.ofReal (iteratedDeriv i.val f t)
  have hqeval : ∀ᶠ t : ℝ in atTop,
      q.eval₂ (MvPolynomial.eval (fun i : Fin m ↦ v i t)) (t : ℂ) = 0 := by
    filter_upwards [heq] with t ht
    have hqQ : timeAsCoefficients (Fin m) q = Q := AlgEquiv.apply_symm_apply _ _
    have hEval := eval_timeAsCoefficients q (t : ℂ) (fun i ↦ v i t)
    rw [hqQ] at hEval
    exact hEval.symm.trans ht
  obtain ⟨R, hR, he⟩ := inverse_square_polynomial_relation q hq v hqeval
  have hform : R.eval₂ Polynomial.coeToPowerSeries.ringHom (fun i ↦ (rawSectorDeriv 0)^[i.val] y) = 0 :=
    formal_polynomial_identity_of_asymptoticSeries (f := fun i h ↦ v i (h ^ 2)⁻¹)
      (fun i ↦ hseries i.val) R he
  refine ⟨MvPolynomial.C ((Polynomial.X : Polynomial ℂ) ^ 4) * R, ?_, ?_, ?_⟩
  · exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ Polynomial.X_ne_zero)) hR
  · intro e
    rw [MvPolynomial.coeff_C_mul]
    exact dvd_mul_right _ _
  · rw [MvPolynomial.eval₂_mul, hform, mul_zero]

open AmericanPut.Formal in
/-- Derivative asymptotics carry a price relation to an equation for the
zeroth sector with polynomial coefficients that vanish at the cut origin. -/
theorem regular_zerothSector_relation_of_price {p : Parameters} {b : ℝ → ℝ}
    (hb : IsExerciseBoundary p b) (hA : AnalyticOnNhd ℝ b (Ioi 0)) {X : ℝ} (hX : X < mu p)
    {n : ℕ} {P : MvPolynomial (Fin (n + 2)) ℂ} (hP : P ≠ 0)
    (hEq : ∀ᶠ t in atTop, evalDifferentialPolynomial P (premiumPut p b (heatStock p X)) t = 0)
    (y : PowerSeries ℂ)
    (hseries : ∀ j : ℕ, HasAsymptoticSeries
      (fun h : ℝ ↦ Complex.ofReal (iteratedDeriv j (fun t ↦ heatPremiumDifference p b t X) (h ^ 2)⁻¹))
      ((rawSectorDeriv 0)^[j] y)) :
    ∃ m : ℕ, ∃ Q : MvPolynomial (Fin m) (Polynomial ℂ), Q ≠ 0 ∧
      (∀ e, Polynomial.X ^ 4 ∣ Q.coeff e) ∧
      Q.eval₂ Polynomial.coeToPowerSeries.ringHom (fun i ↦ (rawSectorDeriv 0)^[i.val] y) = 0 := by
  obtain ⟨m, Q, hQ, hrel⟩ := heatPremiumDifference_polynomial_relation hb hA hX hP hEq
  obtain ⟨R, hR, hdiv, hformal⟩ := regular_zerothSector_relation_of_jet_asymptotics hQ hrel hseries
  exact ⟨m, R, hR, hdiv, hformal⟩

end AmericanPut.Analysis
