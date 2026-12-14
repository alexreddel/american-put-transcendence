import AmericanPut.Analysis.GapBankCompatibility

/-! # Gluing the normalized gap transform and its two banks -/

namespace AmericanPut

open Complex Filter Set
open scoped Topology

/-- A slit continuation and its two banks up to a given real depth. -/
structure GapContinuationAt (u : ℝ → ℝ) (A : ℝ) where
  transform : ℂ → ℂ
  bank : Bool → ℂ → ℂ
  analytic : AnalyticOnNhd ℂ transform (slitHalfPlane A)
  agrees : ∀ t : ℝ, 1 < t → transform t = gapTransform u 1 t
  continuousBank : ∀ upper, ContinuousOn (bank upper) (gapBankStrip upper A)
  agreesBank : ∀ upper s, s ∈ gapBankStrip upper A → 0 < s.im →
    bank upper s = transform (gapBankArgument upper s)

/-- A continuation over the full slit plane with both banks jointly continuous. -/
structure GapContinuation (u : ℝ → ℝ) where
  transform : ℂ → ℂ
  bank : Bool → ℂ → ℂ
  analytic : AnalyticOnNhd ℂ transform slitPlane
  agrees : ∀ t : ℝ, 1 < t → transform t = gapTransform u 1 t
  continuousBank : ∀ upper, ContinuousOn (bank upper) {s : ℂ | 0 ≤ s.im}
  agreesBank : ∀ upper s, 0 < s.im → bank upper s = transform (gapBankArgument upper s)

/-- The normalized jump, extended by zero to negative cut coordinates. -/
noncomputable def gapBanksJump (bank : Bool → ℂ → ℂ) (x : ℝ) : ℂ :=
  if 0 ≤ x then (bank false (x : ℂ) - bank true (-(x : ℂ))) / (2 * (Real.pi : ℂ) * I) else 0

noncomputable def GapContinuation.jump {u : ℝ → ℝ} (G : GapContinuation u) : ℝ → ℂ := gapBanksJump G.bank

theorem gapBanksJump_eqOn_of_bank_eqOn {bank₁ bank₂ : Bool → ℂ → ℂ} {A : ℝ}
    (h : ∀ upper, EqOn (bank₁ upper) (bank₂ upper) (gapBankStrip upper A)) :
    EqOn (gapBanksJump bank₁) (gapBanksJump bank₂) (Ico 0 A) := by
  intro x hx
  have hU : -(x : ℂ) ∈ gapBankStrip true A := by simp [gapBankStrip, gapBankArgument, hx.2]
  have hL : (x : ℂ) ∈ gapBankStrip false A := by simp [gapBankStrip, gapBankArgument, hx.2]
  simp [gapBanksJump, hx.1, h true hU, h false hL]

theorem gapBankStrip_mono (upper : Bool) {A B : ℝ} (h : A ≤ B) :
    gapBankStrip upper A ⊆ gapBankStrip upper B :=
  fun _ hs ↦ ⟨hs.1, (neg_le_neg h).trans_lt hs.2⟩

private theorem mem_slitHalfPlane_min {s : ℂ} {A B : ℝ} (hA : s ∈ slitHalfPlane A)
    (hB : s ∈ slitHalfPlane B) : s ∈ slitHalfPlane (min A B) := by
  rcases le_total A B with h | h
  · simpa only [min_eq_left h] using hA
  · simpa only [min_eq_right h] using hB

private theorem mem_gapBankStrip_min {upper : Bool} {s : ℂ} {A B : ℝ} (hA : s ∈ gapBankStrip upper A)
    (hB : s ∈ gapBankStrip upper B) : s ∈ gapBankStrip upper (min A B) := by
  rcases le_total A B with h | h
  · simpa only [min_eq_left h] using hA
  · simpa only [min_eq_right h] using hB

theorem GapContinuationAt.eqOn_transform {u : ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (F : GapContinuationAt u A) (G : GapContinuationAt u B) :
    EqOn F.transform G.transform (slitHalfPlane (min A B)) :=
  eqOn_slitHalfPlane_of_eq_real (le_min hA hB) (F.analytic.mono (slitHalfPlane_mono (min_le_left _ _)))
    (G.analytic.mono (slitHalfPlane_mono (min_le_right _ _))) (fun t ht ↦ (F.agrees t ht).trans (G.agrees t ht).symm)

theorem GapContinuationAt.eqOn_bank {u : ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (F : GapContinuationAt u A) (G : GapContinuationAt u B) (upper : Bool) :
    EqOn (F.bank upper) (G.bank upper) (gapBankStrip upper (min A B)) :=
  gapBanks_eqOn_of_eqOn_continuations upper (F.eqOn_transform hA hB G)
    ((F.continuousBank upper).mono (gapBankStrip_mono upper (min_le_left _ _)))
    ((G.continuousBank upper).mono (gapBankStrip_mono upper (min_le_right _ _)))
    (fun s hs hi ↦ F.agreesBank upper s (gapBankStrip_mono upper (min_le_left _ _) hs) hi)
    (fun s hs hi ↦ G.agreesBank upper s (gapBankStrip_mono upper (min_le_right _ _) hs) hi)

/-- Restrict a global continuation to a finite slit depth. -/
def GapContinuation.restrict {u : ℝ → ℝ} (G : GapContinuation u) (A : ℝ) : GapContinuationAt u A :=
  ⟨G.transform, G.bank, G.analytic.mono (fun _ hs ↦ hs.2), G.agrees,
    fun upper ↦ (G.continuousBank upper).mono (fun _ hs ↦ hs.1), fun upper s _ hs ↦ G.agreesBank upper s hs⟩

theorem GapContinuation.eqOn_transform_of_local {u : ℝ → ℝ} (G : GapContinuation u)
    {A : ℝ} (hA : 0 ≤ A) (F : GapContinuationAt u A) : EqOn G.transform F.transform (slitHalfPlane A) := by
  simpa only [GapContinuation.restrict, min_self] using (G.restrict A).eqOn_transform hA hA F

theorem GapContinuation.eqOn_bank_of_local {u : ℝ → ℝ} (G : GapContinuation u)
    {A : ℝ} (hA : 0 ≤ A) (F : GapContinuationAt u A) (upper : Bool) :
    EqOn (G.bank upper) (F.bank upper) (gapBankStrip upper A) := by
  simpa only [GapContinuation.restrict, min_self] using (G.restrict A).eqOn_bank hA hA F upper

/-- Compatible local continuations glue to a global transform and two
continuous banks. The global functions agree with every local representative. -/
theorem exists_gapContinuation_of_local {u : ℝ → ℝ}
    (hlocal : ∀ A : ℝ, 0 ≤ A → Nonempty (GapContinuationAt u A)) :
    ∃ G : GapContinuation u, ∀ A : ℝ, 0 ≤ A → ∀ F : GapContinuationAt u A,
      EqOn G.transform F.transform (slitHalfPlane A) ∧
      ∀ upper, EqOn (G.bank upper) (F.bank upper) (gapBankStrip upper A) := by
  classical
  let d (s : ℂ) := 1 + max 0 (-s.re)
  have hd (s : ℂ) : 0 ≤ d s := by dsimp [d]; positivity [le_max_left 0 (-s.re)]
  have hdepth (s : ℂ) : -d s < s.re := by dsimp [d]; linarith [le_max_right 0 (-s.re)]
  let F (A : ℝ) (hA : 0 ≤ A) : GapContinuationAt u A := Classical.choice (hlocal A hA)
  let transform (s : ℂ) := (F (d s) (hd s)).transform s
  let bank (upper : Bool) (s : ℂ) :=
    (F (d (gapBankArgument upper s)) (hd (gapBankArgument upper s))).bank upper s
  have hTransform (A : ℝ) (hA : 0 ≤ A) (G : GapContinuationAt u A) :
      EqOn transform G.transform (slitHalfPlane A) := by
    intro s hs
    have hsd : s ∈ slitHalfPlane (d s) := ⟨hdepth s, hs.2⟩
    exact (F (d s) (hd s)).eqOn_transform (hd s) hA G (mem_slitHalfPlane_min hsd hs)
  have hBank (A : ℝ) (hA : 0 ≤ A) (G : GapContinuationAt u A) (upper : Bool) :
      EqOn (bank upper) (G.bank upper) (gapBankStrip upper A) := by
    intro s hs
    let w := gapBankArgument upper s
    have hsd : s ∈ gapBankStrip upper (d w) := ⟨hs.1, hdepth w⟩
    exact (F (d w) (hd w)).eqOn_bank (hd w) hA G upper (mem_gapBankStrip_min hsd hs)
  refine ⟨⟨transform, bank, ?_, ?_, ?_, ?_⟩, fun A hA G ↦ ⟨hTransform A hA G, hBank A hA G⟩⟩
  · intro s hs
    let A := d s
    have hA : 0 ≤ A := hd s
    have hmem : s ∈ slitHalfPlane A := ⟨hdepth s, hs⟩
    apply ((F A hA).analytic s hmem).congr
    filter_upwards [(isOpen_slitHalfPlane A).mem_nhds hmem] with w hw
    exact (hTransform A hA (F A hA) hw).symm
  · intro t ht
    exact (F (d t) (hd t)).agrees t ht
  · intro upper s hs
    let A := d (gapBankArgument upper s)
    have hA : 0 ≤ A := hd _
    have hsA : s ∈ gapBankStrip upper A := ⟨hs, hdepth _⟩
    have hU : IsOpen {s : ℂ | -A < (gapBankArgument upper s).re} :=
      isOpen_lt continuous_const (continuous_re.comp (continuous_gapBankArgument upper))
    have hdom : gapBankStrip upper A ∈ 𝓝[{s : ℂ | 0 ≤ s.im}] s :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU.mem_nhds hsA.2))
    have hcont := ((F A hA).continuousBank upper s hsA).mono_of_mem_nhdsWithin hdom
    apply hcont.congr_of_eventuallyEq_of_mem _ hs
    filter_upwards [hdom] with z hz
    exact hBank A hA (F A hA) upper hz
  · intro upper s hs
    let w := gapBankArgument upper s
    have hmem : s ∈ gapBankStrip upper (d w) := ⟨hs.le, hdepth w⟩
    exact (F (d w) (hd w)).agreesBank upper s hmem hs

end AmericanPut
