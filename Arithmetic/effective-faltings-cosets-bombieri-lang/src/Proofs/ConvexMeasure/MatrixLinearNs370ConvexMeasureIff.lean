module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs2074
public import Proofs.ConvexMeasure.FilteredRingGradingConvexMeasureMem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
open Set FilteredRingGrading.Flat

def IsConvexMeasureIffPred4 (R : ℕ) (x : ℝ) : ℤ := ⌊max (-(R : ℝ)) (min R x)⌋

theorem convex_measure_iff_lem_174 {R : ℕ} {x : ℝ} {k : ℤ} : k ≤ IsConvexMeasureIffPred4 R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [IsConvexMeasureIffPred4, Int.le_floor, le_max_iff, le_min_iff]

theorem convex_measure_mem_lem_208 (R : ℕ) (x : ℝ) : IsConvexMeasureIffPred4 R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨convex_measure_iff_lem_174.2 (.inl (by simp)), ?_⟩
  rw [IsConvexMeasureIffPred4, ← Int.floor_natCast (R := ℝ) R]
  exact Int.floor_mono (max_le (neg_le_self R.cast_nonneg) (min_le_left _ _))

theorem measurable_eq_of_abs_lem {R : ℕ} {x : ℝ} (h : |x| ≤ R) : IsConvexMeasureIffPred4 R x = ⌊x⌋ := by
  rw [IsConvexMeasureIffPred4, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem measurable_eq_lem_192 (R : ℕ) : Measurable fun x => (IsConvexMeasureIffPred4 R x : ℝ) :=
  (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : FilteredRingGrading.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

private theorem measurable_eq_lem_190 (hf : Measurable f) (R : ℕ) : MemLp (fun ω => (IsConvexMeasureIffPred4 R (f ω) : ℝ)) 2 ν := by
  refine MemLp.of_bound ((measurable_eq_lem_192 R).comp hf).aestronglyMeasurable R (ae_of_all _ fun ω => ?_)
  have := Finset.mem_Icc.1 (convex_measure_mem_lem_208 R (f ω))
  rw [Real.norm_eq_abs, abs_le]
  exact_mod_cast this

theorem convex_measure_iff_lem_134 {x : M.F} (hx : Φ.Rep f x) (R : ℕ) : Φ.Rep (fun ω => IsConvexMeasureIffPred4 R (f ω)) (convex_measure_eq_lem_3002 R x) := by
  refine convex_measure_eq_of_measurable_lem_26 ((measurable_eq_lem_192 R).comp (Φ.measurable_exp_eq_of_cont_lem_2 hx)) (measurable_eq_lem_190 (Φ.measurable_exp_eq_of_cont_lem_2 hx) R) fun a => ?_
  have mem : ∀ ω, ω ∈ (fun ω => (IsConvexMeasureIffPred4 R (f ω) : ℝ)) ⁻¹' Ici a ↔
      (⌈a⌉ : ℝ) ≤ -R ∨ (⌈a⌉ : ℝ) ≤ R ∧ ⌈a⌉ ≤ f ω := fun ω => by
    rw [mem_preimage, mem_Ici, ← Int.ceil_le, convex_measure_iff_lem_174]
  rw [convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954]
  simp only [sub_zero, div_one, one_mul, zero_add, NNReal.coe_natCast]
  split_ifs with h₁ h₂
  · exact Φ.convex_measure_eq_lem_4086.congr (eq_univ_of_forall fun ω => (mem ω).2 (.inl h₁)).symm
  · exact (convex_measure_eq_lem_2988 hx _).congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)
  · exact Φ.convex_measure_eq_lem_6810.congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)

structure ConvexMeasureCellNs8 (Φ : FilteredRingGrading.Flat (M.Sub Unit) ν) (c : ConvexMeasureNs2026.ConvexMeasureNs20 M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.PolynomialRingsNs1928 {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.PolynomialRingsNs1928 {ω | t ≤ -μ ω} (c.z'.step t)

theorem ConvexMeasureNs2074.polynomial_rings_prop_lem_952 {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} (h : ConvexMeasureNs2074 n n' κ θ R c) (hn : Φ.Rep f n)
    (hn' : Φ.Rep (fun ω => -f ω) n') : ConvexMeasureCellNs8 Φ c fun ω => IsConvexMeasureIffPred4 R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω => IsConvexMeasureIffPred4 R (κ * f ω + θ)) c.z := h.z ▸ convex_measure_iff_lem_134 (convex_measure_eq_lem_126 (Φ.smul κ hn) θ) R
  obtain ⟨y, hy⟩ := Φ.ex (Φ.measurable_exp_eq_of_cont_lem_2 hz).neg (Φ.memLp hz).neg
  exact ⟨convex_measure_eq_lem_2988 hz, h.convex_measure_exists_lem_134 (FilteredRingGrading.Flat.matrix_linear_eq_lem_3368 hz hy) (FilteredRingGrading.Flat.polynomial_rings_prop_lem_2038 hn hn' hy) ▸ convex_measure_eq_lem_2988 hy⟩

variable {e c c' : ConvexMeasureNs2026.ConvexMeasureNs20 M} {μ φ ψ : Ω → ℤ}
theorem ConvexMeasureCellNs8.abs_exists_lem_108 (h : ConvexMeasureCellNs8 Φ e μ) (m : ℤ) : Φ.PolynomialRingsNs1928 {ω | μ ω = m} (abs_exists_lem_108 e m) :=
  ((h.z m).convex_measure_prop_lem_8 (h.z' (-m))).congr (Set.ext fun ω => by simp [le_antisymm_iff, and_comm])

omit [IsFiniteMeasure ν] in
theorem ConvexMeasureCellNs8.shift (h : ConvexMeasureCellNs8 Φ c φ) (k : ℤ) : ConvexMeasureCellNs8 Φ (convexMeasureDef_248 c k) fun ω => φ ω + k :=
  ⟨fun t => (h.z (t - k)).congr (Set.ext fun ω => by simp),
    fun t => (h.z' (t - -k)).congr (Set.ext fun ω => by simp only [mem_ofPred_eq, Int.cast_add]; constructor <;>
      (intro; linarith))⟩

theorem ConvexMeasureNs876.polynomial_rings_prop_lem_952 {cs : ℤ → ConvexMeasureNs2026.ConvexMeasureNs20 M} (h : ConvexMeasureNs876 e c cs) (he : ConvexMeasureCellNs8 Φ e μ) (hμ : ∀ ω, μ ω ∈ IsMatrixLinearLePred72 e) {φ : ℤ → Ω → ℤ}
    (hcs : ∀ m, ConvexMeasureCellNs8 Φ (cs m) (φ m)) : ConvexMeasureCellNs8 Φ c fun ω => φ (μ ω) ω := by
  have glue : ∀ {S : M.Sub Unit} {T : ℤ → M.Sub Unit} {E : ℤ → Set Ω}, FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S →
      (∀ m, S ⊓ abs_exists_lem_108 e m = T m ⊓ abs_exists_lem_108 e m) → (∀ m, Φ.PolynomialRingsNs1928 (E m) (T m)) → Φ.PolynomialRingsNs1928 {ω | ω ∈ E (μ ω)} S :=
    fun {S T E} hS eq hE => by
      rw [matrix_linear_eq_lem_712 hS]
      simp only [eq]
      refine (PolynomialRingsNs1928.convex_measure_mem_lem _ fun m _ => (hE m).convex_measure_prop_lem_8 (he.abs_exists_lem_108 m)).congr (Set.ext fun ω => ?_)
      simp [hμ]
  exact ⟨fun t => glue (h.polynomial_rings_prop_lem_2038.1 t) (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => glue (h.polynomial_rings_prop_lem_2038.2 t) (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩

theorem ConvexMeasureCellNs8.convex_measure_le_of_measurable_lem_24 [Infinite K] {Λ : ConvexMeasureNs412 K} (h : ConvexMeasureCellNs8 Φ c φ) (h' : ConvexMeasureCellNs8 Φ c' ψ) {B : Set Ω} (hB : MeasurableSet B)
    (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : ConvexMeasureNs1422 Λ M) (j : ℕ) (s : OnePoint K) (a : ℝ) :
    ConvexMeasureNs2062.convexMeasureDef_34 ((ξ.convexMeasureDef_436 j s c).step a) ((ξ.convexMeasureDef_436 j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.convex_measure_exists_of_measurable_lem_2 hB
  obtain ⟨T, hT⟩ := Φ.convex_measure_exists_of_measurable_lem_2 hB.compl
  have split : ∀ {E U}, Φ.PolynomialRingsNs1928 E U → CombinatoricsGraphNs2 T S U := fun hU => (hS.split hT hU).trans (sup_comm _ _)
  rw [← hS.matrix_linear_eq_lem_226]
  refine ξ.convex_measure_le_lem_3666 j s c c' (hS.convex_measure_prop_lem_14 hT).symm
    (fun a => ⟨split (h.z a), split (h.z' a), split (h'.z a), split (h'.z' a)⟩) (fun a => ⟨?_, ?_⟩) a
  · refine ((h.z a).convex_measure_prop_lem_8 hT).convex_measure_mem_lem_14 (((h'.z a).convex_measure_prop_lem_8 hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]
  · refine ((h.z' a).convex_measure_prop_lem_8 hT).convex_measure_mem_lem_14 (((h'.z' a).convex_measure_prop_lem_8 hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]

end PlacedTensorLiouville.MatrixLinearNs370
