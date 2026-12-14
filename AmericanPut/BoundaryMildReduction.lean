import AmericanPut.BoundaryReduction
import AmericanPut.Analysis.DirichletHeatRegularity
import AmericanPut.Analysis.RealDirichletDuhamel

/-!
# Reduction of Theorem A to the real Dirichlet mild solution

The financial equation supplies the normalized transform and mass.
A bounded Dirichlet trajectory supplies the positive-time regularity.
-/

namespace AmericanPut

open Analysis Complex Set

/-- The real mild equation and boundary velocity relation are sufficient
for the transcendence argument, with the actual model coefficients. -/
theorem boundary_transcendental_of_real_dirichlet_profile
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b) (w : ℝ → DirichletProfile)
    (hw : ContinuousOn w (Ioi 0))
    (hbound : ∀ ε > 0, ∃ B ≥ 0, ∀ t ≥ ε, ‖w t‖ ≤ B)
    (hEq : ∀ s > 0, ∀ t > 0, w (s + t) = dirichletHeat (t : ℂ) (dirichletValue (w s)) +
      sectorDuhamel dirichletHeat (dirichletNonlinearity (p.rate / diffusionTimeScale p : ℝ))
        (fun z ↦ w (s + z.re)) (t : ℂ))
    (hvel : ∀ t > 0, HasDerivAt (fun x : ℝ ↦ (logStockBoundary p b x : ℂ))
      (-(↑(p.rate / diffusionTimeScale p) : ℂ)⁻¹ * dirichletBoundaryDerivative (w t)) t)
    {I : Set ℝ} (hI : IsOpen I) (hInonempty : I.Nonempty) (hIpos : I ⊆ Ioi 0) :
    DifferentiallyTranscendentalOn b I := by
  obtain ⟨A, hA, ha⟩ := exists_bound_logStockBoundary hb
  exact boundary_transcendental_of_logStockBoundary_extensions hb
    (uniform_extensions_of_dirichlet_mild (logStockBoundary p b) w _ _ hA
      (fun t ht ↦ ha t ht.le) hw hbound hEq hvel)
    hI hInonempty hIpos

/-- A classical fixed-half-line profile supplies the real mild equation
needed by the boundary transcendence argument. -/
theorem boundary_transcendental_of_classical_dirichlet_profile
    {p : Parameters} {b : ℝ → ℝ} (hb : IsExerciseBoundary p b) (w : ℝ → DirichletProfile)
    (hw : ContinuousOn w (Ioi 0))
    (hbound : ∀ ε > 0, ∃ B ≥ 0, ∀ t ≥ ε, ‖w t‖ ≤ B)
    (g : ℝ → HalfLineForcing)
    (htime : ∀ t > 0, HasDerivAt (fun u ↦ dirichletValue (w u)) (g t) t)
    (hspace : ∀ t > 0, ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (w t).val.2
      (halfLineExtension
        (g t - dirichletNonlinearity (p.rate / diffusionTimeScale p : ℝ) (w t)) y) y)
    (hvel : ∀ t > 0, HasDerivAt (fun x : ℝ ↦ (logStockBoundary p b x : ℂ))
      (-(↑(p.rate / diffusionTimeScale p) : ℂ)⁻¹ * dirichletBoundaryDerivative (w t)) t)
    {I : Set ℝ} (hI : IsOpen I) (hInonempty : I.Nonempty) (hIpos : I ⊆ Ioi 0) :
    DifferentiallyTranscendentalOn b I := by
  have hN : Continuous (dirichletNonlinearity (p.rate / diffusionTimeScale p : ℝ)) :=
    continuousOn_univ.mp (analyticOnNhd_dirichletNonlinearity _).continuousOn
  exact boundary_transcendental_of_real_dirichlet_profile hb w hw hbound
    (fun _ hs _ ht ↦ real_dirichlet_mild_of_classical w _ hw hN g htime hspace hs ht)
    hvel hI hInonempty hIpos

end AmericanPut
