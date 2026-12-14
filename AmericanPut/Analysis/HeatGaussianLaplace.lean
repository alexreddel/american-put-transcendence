import AmericanPut.Analysis.MildHeatBalance

/-! # The real Laplace transform of the heat kernel -/

namespace AmericanPut

open MeasureTheory Set

private theorem integral_shiftedGaussian {c : ℝ} (hc : 0 ≤ c) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-((x - c / x) ^ 2))) = Real.sqrt Real.pi / 2 := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa using integral_gaussian_Ioi (1 : ℝ)
  let f (x : ℝ) := x - c / x
  let E (x : ℝ) := Real.exp (-(f x ^ 2))
  have hf' (x : ℝ) (hx : 0 < x) : HasDerivAt f (1 + c / x ^ 2) x := by
    convert (hasDerivAt_id x).sub ((hasDerivAt_const x c).div (hasDerivAt_id x) hx.ne') using 1
    · rfl
    · simp only [id_eq]
      ring
  have hf : InjOn f (Ioi 0) := by
    apply (strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) (fun x hx ↦
      (hf' x hx).continuousAt.continuousWithinAt) ?_).injOn
    intro x hx
    rw [interior_Ioi] at hx
    rw [(hf' x hx).deriv]
    positivity
  have himage : f '' Ioi 0 = univ := by
    apply eq_univ_of_forall
    intro y
    let x := (y + Real.sqrt (y ^ 2 + 4 * c)) / 2
    have hc' : 0 ≤ y ^ 2 + 4 * c := by positivity
    have hs : Real.sqrt (y ^ 2 + 4 * c) ^ 2 = y ^ 2 + 4 * c := Real.sq_sqrt hc'
    have habs : |y| < Real.sqrt (y ^ 2 + 4 * c) := by
      apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
      rw [sq_abs, hs]
      linarith
    have hx : 0 < x := by dsimp [x]; linarith [neg_abs_le y]
    refine ⟨x, hx, ?_⟩
    have hroot : x ^ 2 - y * x = c := by dsimp [x]; nlinarith only [hs]
    dsimp [f]
    field_simp
    nlinarith only [hroot]
  have hpositive (x : ℝ) (hx : 0 < x) : 0 < 1 + c / x ^ 2 := by positivity
  let g (x : ℝ) := Real.exp (-x ^ 2)
  have hInt : IntegrableOn (fun x ↦ (1 + c / x ^ 2) * E x) (Ioi 0) := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
      (fun x hx ↦ (hf' x hx).hasDerivWithinAt) hf g).mp (by
        rw [himage, integrableOn_univ]
        simpa [g] using (integrable_exp_neg_mul_sq (b := 1) one_pos))
    refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
    intro x hx
    simp [g, E, abs_of_pos (hpositive x hx)]
  have hE : IntegrableOn E (Ioi 0) := by
    apply hInt.mono'
    · exact (show ContinuousOn E (Ioi 0) from fun x hx ↦ by
        have h := (hf' x hx).continuousAt
        exact (show ContinuousAt E x by unfold E; fun_prop).continuousWithinAt
      ).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (by unfold E; positivity)]
      exact le_mul_of_one_le_left (by unfold E; positivity) (by
        have hx' : 0 ≤ c / x ^ 2 := by positivity
        linarith)
  have hInv (x : ℝ) (hx : 0 < x) : c / (c / x) = x := by field_simp
  have hswap (x : ℝ) (hx : 0 < x) : f (c / x) = -f x := by
    simp [f, hInv x hx]
  have hgi : InjOn (fun x : ℝ ↦ c / x) (Ioi 0) := fun x hx y hy h ↦ by
    change c / x = c / y at h
    rw [← hInv x hx, ← hInv y hy, h]
  have hgimage : (fun x : ℝ ↦ c / x) '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact div_pos hc hy
    · intro hx
      exact ⟨c / x, div_pos hc hx, hInv x hx⟩
  have hg' (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x : ℝ ↦ c / x) (-(c / x ^ 2)) x := by
    convert (hasDerivAt_const x c).div (hasDerivAt_id x) hx.ne' using 1
    · rfl
    · dsimp
      ring
  have hEq : (∫ x in Ioi (0 : ℝ), c / x ^ 2 * E x) = ∫ x in Ioi (0 : ℝ), E x := by
    have ht := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
      (fun x hx ↦ (hg' x hx).hasDerivWithinAt) hgi E
    rw [hgimage] at ht
    rw [ht]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp [E, hswap x hx, abs_of_nonneg (by positivity : 0 ≤ c / x ^ 2)]
  have hW : IntegrableOn (fun x ↦ c / x ^ 2 * E x) (Ioi 0) := by
    refine (hInt.sub hE).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ ?_)
    dsimp
    ring
  have hfull := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
    (fun x hx ↦ (hf' x hx).hasDerivWithinAt) hf g
  rw [himage, setIntegral_univ] at hfull
  have hs : (∫ x in Ioi (0 : ℝ), (1 + c / x ^ 2) * E x) = Real.sqrt Real.pi := by
    calc
      _ = ∫ x in Ioi (0 : ℝ), |1 + c / x ^ 2| • g (f x) :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp [g, E, abs_of_pos (hpositive x hx)]
      _ = ∫ x, g x := hfull.symm
      _ = _ := by simpa [g] using integral_gaussian (1 : ℝ)
  simp_rw [add_mul, one_mul] at hs
  rw [integral_add hE hW, hEq] at hs
  linarith

/-- The positive-real Laplace transform of the full-line heat kernel. -/
theorem integral_laplace_heatGaussian {s : ℝ} (hs : 0 < s) (X : ℝ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * heatGaussian t X) =
      Real.exp (-(Real.sqrt s * |X|)) / (2 * Real.sqrt s) := by
  let a := Real.sqrt s
  let c := a * |X| / 2
  let f (t : ℝ) := Real.exp (-s * t) * heatGaussian t X
  let g (x : ℝ) := Real.exp (-((x - c / x) ^ 2))
  have ha : 0 < a := Real.sqrt_pos.mpr hs
  have ha₂ : a ^ 2 = s := Real.sq_sqrt hs.le
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  have ht (x : ℝ) (hx : 0 < x) :
      (2 * x) * f (x ^ 2) = (Real.exp (-(a * |X|)) / Real.sqrt Real.pi) * g (a * x) := by
    have hsqrt : Real.sqrt (4 * Real.pi * x ^ 2) = (2 * x) * Real.sqrt Real.pi := by
      rw [show 4 * Real.pi * x ^ 2 = (2 * x) ^ 2 * Real.pi by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have harg : -s * x ^ 2 + -(X ^ 2) / (4 * x ^ 2) =
        -(a * |X|) + -((a * x - c / (a * x)) ^ 2) := by
      have h : c / (a * x) = |X| / (2 * x) := by dsimp [c]; field_simp
      rw [h, ← ha₂]
      field_simp
      nlinarith only [sq_abs X]
    have he := congrArg Real.exp harg
    rw [Real.exp_add, Real.exp_add] at he
    dsimp [f, g]
    rw [heatGaussian, hsqrt]
    calc
      _ = (Real.exp (-s * x ^ 2) * Real.exp (-(X ^ 2) / (4 * x ^ 2))) / Real.sqrt Real.pi := by
        field_simp
      _ = _ := by rw [he]; ring
  calc
    _ = ∫ x in Ioi (0 : ℝ), (2 * x) * f (x ^ 2) := by
      symm
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        ← Real.rpow_natCast, Nat.cast_ofNat, smul_eq_mul] using
          (integral_comp_rpow_Ioi_of_pos (g := f) (by norm_num : 0 < (2 : ℝ)))
    _ = ∫ x in Ioi (0 : ℝ), (Real.exp (-(a * |X|)) / Real.sqrt Real.pi) * g (a * x) :=
      setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ ht x hx)
    _ = _ := by
      change _ = Real.exp (-(a * |X|)) / (2 * a)
      rw [integral_const_mul, integral_comp_mul_left_Ioi g 0 ha, mul_zero, smul_eq_mul,
        integral_shiftedGaussian hc]
      field_simp

theorem integrableOn_laplace_heatGaussian {s : ℝ} (hs : 0 < s) (X : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * heatGaussian t X) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := -(1 / 2 : ℝ)) (p := 1) (by norm_num) one_pos hs
  apply (hi.const_mul (Real.sqrt (4 * Real.pi))⁻¹).mono'
  · exact (show Measurable (fun t : ℝ ↦ Real.exp (-s * t) * heatGaussian t X) by
      unfold heatGaussian
      fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have ht' : 0 < t := ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (heatGaussian_nonneg _ _)),
      heatGaussian, Real.sqrt_mul (show 0 ≤ 4 * Real.pi by positivity), mul_inv, Real.sqrt_eq_rpow t,
      ← Real.rpow_neg ht'.le, Real.rpow_one]
    have he : Real.exp (-(X ^ 2) / (4 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    calc
      _ ≤ Real.exp (-s * t) * ((Real.sqrt (4 * Real.pi))⁻¹ * t ^ (-(1 / 2 : ℝ))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (by positivity) he) (Real.exp_nonneg _)
      _ = _ := by ring

theorem laplace_heatFlow {s : ℝ} (hs : 0 < s) {g : ℝ → ℝ} (hg : Measurable g)
    (hgi : Integrable g) (X : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * heatFlow t g X) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * heatFlow t g X) =
        ∫ Y : ℝ, (Real.exp (-(Real.sqrt s * |X - Y|)) / (2 * Real.sqrt s)) * g Y := by
  let F (Y t : ℝ) := (Real.exp (-s * t) * heatGaussian t (X - Y)) * g Y
  let ν := volume.restrict (Ioi (0 : ℝ))
  let K (Y : ℝ) := Real.exp (-(Real.sqrt s * |X - Y|)) / (2 * Real.sqrt s)
  have hm : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F heatGaussian
    fun_prop
  have hi (Y : ℝ) : Integrable (F Y) ν :=
    (integrableOn_laplace_heatGaussian hs (X - Y)).mul_const (g Y)
  have hnorm (Y : ℝ) : (∫ t, ‖F Y t‖ ∂ν) = K Y * ‖g Y‖ := by
    simp only [F, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (heatGaussian_nonneg _ _), integral_mul_const]
    rw [show (∫ t, Real.exp (-s * t) * heatGaussian t (X - Y) ∂ν) = K Y from
      integral_laplace_heatGaussian hs _]
  have hK (Y : ℝ) : 0 ≤ K Y := by dsimp [K]; positivity
  have hKi (Y : ℝ) : K Y ≤ (2 * Real.sqrt s)⁻¹ := by
    rw [← one_div]
    unfold K
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hnormi : Integrable (fun Y ↦ ∫ t, ‖F Y t‖ ∂ν) := by
    simp_rw [hnorm]
    apply (hgi.norm.const_mul ((2 * Real.sqrt s)⁻¹)).mono'
    · exact (show Measurable (fun Y ↦ K Y * ‖g Y‖) by dsimp [K]; fun_prop).aestronglyMeasurable
    · filter_upwards with Y
      rw [Real.norm_of_nonneg (mul_nonneg (hK Y) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hKi Y) (norm_nonneg _)
  have hprod : Integrable (Function.uncurry F) (volume.prod ν) :=
    (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall hi, hnormi⟩
  have he (t : ℝ) : (∫ Y : ℝ, F Y t) = Real.exp (-s * t) * heatFlow t g X := by
    rw [heatFlow, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun Y ↦ by dsimp [F]; ring
  constructor
  · change Integrable _ ν
    simpa only [Function.uncurry, he] using hprod.integral_prod_right
  · simp_rw [← he]
    rw [← integral_integral_swap hprod]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun Y ↦ by
      simp only [F, integral_mul_const]
      rw [show (∫ t, Real.exp (-s * t) * heatGaussian t (X - Y) ∂ν) = K Y from
        integral_laplace_heatGaussian hs _]

end AmericanPut
