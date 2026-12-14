import AmericanPut.Analysis.PriceGreenContinuation

/-! # Bounded price resolvents on finite vertical strips -/

namespace AmericanPut

open Complex MeasureTheory Set

theorem priceStripScale_pos (p : Parameters) : 0 < priceStripScale p :=
  mul_pos (one_sub_rho_sq_pos p) (Real.exp_pos _)

private theorem norm_initialPriceTransform_green_le (p : Parameters) {d : ℝ} (hd : 0 ≤ d)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖priceInitialTransform p (fun w v ↦ priceDirichletGreen d v w) z‖ ≤ d * priceInitialEnvelope p := by
  have hi := (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).const_mul
    (d * priceInitialEnvelope p)
  calc
    _ ≤ ∫ v in Ioi (0 : ℝ), (d * priceInitialEnvelope p) * Real.exp (-(1 : ℝ) * v) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with v hv
      change ‖priceDirichletGreen d v z * priceInitialProfile p v‖ ≤ _
      rw [norm_mul, neg_one_mul, mul_assoc]
      exact mul_le_mul (((norm_priceDirichletGreen_le hd hv.le hz).trans (min_le_left d v)))
        (norm_priceInitialProfile_le p hv.le) (norm_nonneg _) hd
    _ = _ := by rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-(1 : ℝ)) < 0)]; norm_num

/-- The continued price transform is uniformly bounded when the real part of
the root is nonnegative and the Laplace argument stays inside a fixed cut depth. -/
theorem norm_priceGreenInRoot_le {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    {d L : ℝ} (hd : 0 ≤ d) (hL : L < 1) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t)) :
    ∃ A ≥ (0 : ℝ), ∀ z : ℂ, 0 ≤ z.re → -L ≤ (z ^ 2).re →
      ‖priceGreenInRoot p b d z‖ ≤ A := by
  let B := Real.exp (|rho p| * mu p)
  let A := d * priceInitialEnvelope p + priceStripScale p * (B * M ^ 2 / (1 - L))
  have hA : 0 ≤ A := by
    have hρ := one_add_rho_pos p
    have hscale := priceStripScale_pos p
    have h₁ : 0 < 1 - L := sub_pos.mpr hL
    unfold A priceInitialEnvelope B
    positivity
  refine ⟨A, hA, fun z hz hz₂ ↦ ?_⟩
  have hkernel (v : ℝ) (hv : v ∈ Icc (0 : ℝ) (mu p)) :
      ‖priceGreenSourceKernel p d z v‖ ≤ B * v := by
    simpa only [B, zero_mul, Real.exp_zero, mul_one] using
      norm_priceGreenSourceKernel_le p hd (R := 0) le_rfl (by simpa only [neg_zero] using hz) hv
  have hs := norm_priceStripLaplace_le hM (show 0 ≤ B by unfold B; positivity) hL
    (fun t _ ↦ extendedBoundaryGap_mem_Icc hb t) hdecay hz₂ hkernel
  unfold priceGreenInRoot
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_real, Real.norm_of_nonneg (priceStripScale_pos p).le]
  exact add_le_add (norm_initialPriceTransform_green_le p hd hz)
    (mul_le_mul_of_nonneg_left hs (priceStripScale_pos p).le)

/-- Both continuous banks satisfy the same boundedness estimate on the closed
portion of a finite vertical strip. -/
theorem norm_priceGreenBank_le {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b)
    {d L : ℝ} (hd : 0 ≤ d) (hL : L < 1) {M : ℝ} (hM : 0 ≤ M)
    (hdecay : ∀ t > 0, extendedBoundaryGap p b t ≤ M * Real.exp (-t)) :
    ∃ A ≥ (0 : ℝ), ∀ (upper : Bool) (z : ℂ), 0 ≤ z.im →
      -L ≤ (gapBankArgument upper z).re → ‖priceGreenBank p b d upper z‖ ≤ A := by
  obtain ⟨A, hA, h⟩ := norm_priceGreenInRoot_le hb hd hL hM hdecay
  refine ⟨A, hA, fun upper z hzi hzr ↦ ?_⟩
  unfold priceGreenBank
  exact h _ (bankSqrt_re_nonneg _ _) (by rwa [bankSqrt_gapBankArgument_sq upper hzi])

end AmericanPut
