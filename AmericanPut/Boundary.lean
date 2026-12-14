import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF

/-!
# The American put boundary and Theorem A

The boundary is specified by the early exercise premium equation in time-to-maturity
coordinates. Carr, Jarrow and Myneni derive the premium representation, and Peskir's
Theorem 3.1 characterizes the optimal stopping boundary by the integral equation in
the continuous monotone class on each finite horizon. The equivalence to the
probabilistic definition is a result from the literature.
-/

namespace AmericanPut

open Filter Set
open scoped Topology

/-- The parameters of the Black–Scholes model without dividends. -/
structure Parameters where
  strike : ℝ
  rate : ℝ
  volatility : ℝ
  strike_pos : 0 < strike
  rate_pos : 0 < rate
  volatility_pos : 0 < volatility

/-- The standard normal cumulative distribution function. -/
noncomputable def normalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- The lower of the two Black–Scholes normal arguments. -/
noncomputable def d₂ (p : Parameters) (stock level time : ℝ) : ℝ :=
  (Real.log (stock / level) + (p.rate - p.volatility ^ 2 / 2) * time) /
    (p.volatility * Real.sqrt time)

/-- The upper of the two Black–Scholes normal arguments. -/
noncomputable def d₁ (p : Parameters) (stock level time : ℝ) : ℝ :=
  d₂ p stock level time + p.volatility * Real.sqrt time

/-- The European put price at positive maturity. -/
noncomputable def europeanPut (p : Parameters) (stock time : ℝ) : ℝ :=
  p.strike * Real.exp (-p.rate * time) * normalCDF (-d₂ p stock p.strike time) -
    stock * normalCDF (-d₁ p stock p.strike time)

/-- The perpetual exercise level in the no-dividend model. -/
noncomputable def perpetualBoundary (p : Parameters) : ℝ :=
  p.strike * (2 * p.rate) / (p.volatility ^ 2 + 2 * p.rate)

/-- The exercise boundary in the continuous monotone class. The function is
used only at nonnegative maturities. See equation (1) of the manuscript. -/
structure IsExerciseBoundary (p : Parameters) (b : ℝ → ℝ) : Prop where
  continuous : ContinuousOn b (Ici 0)
  antitone : AntitoneOn b (Ici 0)
  expiry : b 0 = p.strike
  interior : ∀ time > 0, b time ∈ Ioo 0 p.strike
  perpetual : Tendsto b atTop (𝓝 (perpetualBoundary p))
  premium : ∀ time > 0,
    p.strike - b time = europeanPut p (b time) time +
      p.rate * p.strike * (∫ s in (0 : ℝ)..time,
        Real.exp (-p.rate * s) * normalCDF (-d₂ p (b time) (b (time - s)) s))

/-- Evaluate a differential polynomial at a real time. Variable zero is time,
and variable `j.succ` is the derivative of order `j`. -/
noncomputable def evalDifferentialPolynomial {n : ℕ}
    (P : MvPolynomial (Fin (n + 2)) ℂ) (b : ℝ → ℝ) (time : ℝ) : ℂ :=
  P.eval (Fin.cases (time : ℂ) (fun j : Fin (n + 1) ↦ Complex.ofReal (iteratedDeriv j b time)))

/-- Differential transcendence over the rational function field in time,
expressed using polynomials after clearing denominators. -/
def DifferentiallyTranscendentalOn (b : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin (n + 2)) ℂ), P ≠ 0 →
    ¬ EqOn (evalDifferentialPolynomial P b) 0 s

/-- The target proposition of the formalization. -/
def TheoremA : Prop :=
  ∀ (p : Parameters) (b : ℝ → ℝ), IsExerciseBoundary p b →
    ∀ I : Set ℝ, IsOpen I → I.Nonempty → I ⊆ Ioi 0 →
      DifferentiallyTranscendentalOn b I

/-- It suffices to exclude polynomial equations on bounded open intervals. -/
theorem theoremA_iff_boundedIntervals :
    TheoremA ↔ ∀ (p : Parameters) (b : ℝ → ℝ), IsExerciseBoundary p b →
      ∀ (a c : ℝ), a < c → Ioo a c ⊆ Ioi 0 →
        DifferentiallyTranscendentalOn b (Ioo a c) := by
  constructor
  · intro h p b hb a c hac hpos
    exact h p b hb _ isOpen_Ioo (nonempty_Ioo.mpr hac) hpos
  · intro h p b hb I hI hne hpos n P hp heq
    obtain ⟨t, ht⟩ := hne
    obtain ⟨a, c, ht', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds ht)
    exact h p b hb a c (ht'.1.trans ht'.2) (hsub.trans hpos) n P hp (heq.mono hsub)

private theorem analytic_eval {ι : Type*} {x : ℝ} {g : ℝ → ι → ℂ}
    (hg : ∀ j, AnalyticAt ℝ (fun t ↦ g t j) x) (P : MvPolynomial ι ℂ) :
    AnalyticAt ℝ (fun t ↦ P.eval (g t)) x := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using analyticAt_const (v := c)
  | add f g hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X f j hf =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hf.mul (hg j)

theorem analyticAt_evalDifferentialPolynomial {n : ℕ} {b : ℝ → ℝ} {t : ℝ}
    (h : AnalyticAt ℝ b t) (P : MvPolynomial (Fin (n + 2)) ℂ) :
    AnalyticAt ℝ (evalDifferentialPolynomial P b) t := by
  unfold evalDifferentialPolynomial
  apply analytic_eval
  intro j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · exact Complex.ofRealCLM.analyticAt t
  · simp only [Fin.cases_succ, iteratedDeriv_eq_iterate]
    exact (Complex.ofRealCLM.analyticAt _).comp (h.iterated_deriv k)

/-- An equation on an open interval of positive maturities extends to all
positive maturities if the boundary is analytic there. -/
theorem equation_on_positive_of_eqOn_interval {n : ℕ} {b : ℝ → ℝ}
    (hb : AnalyticOnNhd ℝ b (Ioi 0)) (P : MvPolynomial (Fin (n + 2)) ℂ)
    {a c : ℝ} (hac : a < c) (hpos : Ioo a c ⊆ Ioi 0)
    (heq : EqOn (evalDifferentialPolynomial P b) 0 (Ioo a c)) :
    EqOn (evalDifferentialPolynomial P b) 0 (Ioi 0) := by
  obtain ⟨t, ht⟩ := nonempty_Ioo.mpr hac
  have hP : AnalyticOnNhd ℝ (evalDifferentialPolynomial P b) (Ioi 0) :=
    fun z hz ↦ analyticAt_evalDifferentialPolynomial (hb z hz) P
  refine hP.eqOn_of_preconnected_of_eventuallyEq (fun _ _ ↦ analyticAt_const)
    (convex_Ioi (0 : ℝ)).isPreconnected (hpos ht) ?_
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) heq

end AmericanPut
