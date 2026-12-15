module

public import Proofs.TensorLiouville.MatrixLinearNs370TensorLiouvilleExists

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs468
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open ConvexMeasureNs34

theorem convex_measure_eq_lem_3244 {G : Type} [Group G] {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 G M} {b : ConvexMeasureNs1594 G N} {i j : ConvexMeasureNs142 a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨φ, _, _⟩ := i
  obtain ⟨ψ, _, _⟩ := j
  obtain rfl : φ = ψ := CoreArithmeticNs170.Hom.ext h
  rfl

theorem convex_measure_prop_lem_1828 (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, IsPrimeAbsZmodEqZeroPred p m (l n) := by
  have dense : Dense {l : ℝ≥0 | IsPrimeAbsZmodEqZeroPred p m l} := dense_iff_exists_between.2 fun s t h => by
    obtain ⟨x, hx, h₁, h₂⟩ := (((abs_ne_zero_lem_84 (p := p) m).image NNReal.toReal).dense_compl ℝ).exists_between
      (NNReal.coe_lt_coe.2 h)
    lift x to ℝ≥0 using s.2.trans h₁.le
    exact ⟨x, by_contra fun hn => hx ⟨x, hn, rfl⟩, h₁, h₂⟩
  obtain ⟨t, sub, count, ht⟩ := dense.exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := count.exists_eq_range ht.nonempty
  exact ⟨l, ht, fun n => sub ⟨n, rfl⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem convex_measure_prop_lem_1262 {σ : ConvexMeasureNs860 K p} {Y P γ δ} (hY : σ.ConvexMeasureNs74 Y γ) (hP : σ.ConvexMeasureNs74 P δ) (hc : ConvexMeasureNs92 Y P) (hu : P.ConvexMeasureNs1760)
    (h : ConvexMeasureNs2172 (σ.B.convex_measure_ne_zero_lem_166 γ) (σ.B.convex_measure_ne_zero_lem_166 δ)) : ConvexMeasureNs2172 Y P := by
  refine ⟨hc, hu, (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) dist_nonneg).1 ?_⟩
  change Y.S ^ 2 = abelian_heights_eq_lem_3072 Y P ^ 2
  rw [σ.tensor_liouville_eq_lem_248 hY, ← σ.B.convex_measure_mem_lem_42 σ.S.tgt.one, h.eq, convex_measure_eq_lem_4760 h.compat, convex_measure_eq_lem_4760 hc, (hY.matrix_linear_le_lem_378.convex_measure_eq_lem_100 hP.matrix_linear_le_lem_378 hc).2,
    hY.matrix_linear_le_lem_378.1, hP.matrix_linear_le_lem_378.1, ConvexMeasureNs552.convexMeasureDef_370, ConvexMeasureNs552.convexMeasureDef_370, convex_measure_eq_lem_2442, convex_measure_eq_lem_2442]

structure Over (σ τ : ConvexMeasureNs860 K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.convexMeasureDef_358 E.i
  convex_measure_ne_zero_lem_166 : ∀ γ, τ.B.convex_measure_ne_zero_lem_166 γ = (σ.B.convex_measure_ne_zero_lem_166 γ).convexMeasureDef_358 E.i'
theorem convex_measure_eq_lem_6186 (σ : ConvexMeasureNs860 K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.convex_measure_eq_lem_3480 σ.S.tgt.one _⟩
omit [IsAlgClosed K] in
theorem Over.convex_measure_prop_lem_1812 {σ τ : ConvexMeasureNs860 K p} {E : Ext σ.S τ.S} (h : Over σ τ E) {Y γ} (hY : σ.ConvexMeasureNs74 Y γ) :
    τ.ConvexMeasureNs74 (Y.convexMeasureDef_358 E.i) γ :=
  ⟨h.X ▸ (convex_measure_iff_lem_234 E.i).2 hY.compat, h.convex_measure_ne_zero_lem_166 γ ▸ E.convex_measure_prop_lem_1110 hY.matrix_linear_le_lem_378⟩

theorem convex_measure_exists_lem_368 (s : ℕ → ConvexMeasureNs860 K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : ConvexMeasureNs860 K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : ConvexMeasureNs34 (s n).S.src.a), (Y.convexMeasureDef_358 (E n).i).convexMeasureDef_358 (L (n + 1)).i = Y.convexMeasureDef_358 (L n).i := by
  obtain ⟨T, L, hL⟩ := convex_measure_exists_lem_478 (fun n => (s n).S) E
  have src : ∀ n (Y : ConvexMeasureNs34 (s n).S.src.a), (Y.convexMeasureDef_358 (E n).i).convexMeasureDef_358 (L (n + 1)).i = Y.convexMeasureDef_358 (L n).i := fun n Y =>
    congrArg Y.convexMeasureDef_358 (convex_measure_eq_lem_3244 (i := (E n).i.trans (L (n + 1)).i) (hL n).1)
  have tgt : ∀ n (Y : ConvexMeasureNs34 (s n).S.tgt.a), (Y.convexMeasureDef_358 (E n).i').convexMeasureDef_358 (L (n + 1)).i' = Y.convexMeasureDef_358 (L n).i' := fun n Y =>
    congrArg Y.convexMeasureDef_358 (convex_measure_eq_lem_3244 (i := (E n).i'.trans (L (n + 1)).i') (hL n).2)
  refine ⟨(s 0).push (L 0), L, fun n => ?_, src⟩
  induction n with
  | zero => exact convex_measure_eq_lem_6186 _ _
  | succ n ih => exact ⟨by rw [ih.X, (h n).X, src], fun γ => by rw [ih.convex_measure_ne_zero_lem_166, (h n).convex_measure_ne_zero_lem_166, tgt]⟩

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs468
