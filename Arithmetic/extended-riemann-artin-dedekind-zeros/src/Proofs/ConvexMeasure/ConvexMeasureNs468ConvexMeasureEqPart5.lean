module

public import Proofs.ConvexMeasure.MatrixLinearNs370TendstoExists2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs468
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open ConvexMeasureNs34
theorem convex_measure_eq_lem_3244 {G : Type} [Group G] {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 G M} {b : ConvexMeasureNs1594 G N}
    {i j : ConvexMeasureNs142 a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨⟨f, _, _⟩, _, _⟩ := i
  obtain ⟨⟨g, _, _⟩, _, _⟩ := j
  obtain rfl : @f = @g := by
    funext ι _
    exact BoundedLatticeHom.ext (h ι)
  rfl
theorem convex_measure_prop_lem_1828 (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, IsPrimeAbsZmodEqZeroPred p m (l n) := by
  obtain ⟨t, primeSpectrumIdealPrimeDef, htc, htd⟩ := (dense_biInter_of_isOpen (fun _ _ => isOpen_compl_singleton)
    (abs_ne_zero_lem_84 (p := p) m) fun x _ => dense_compl_singleton x).exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := htc.exists_eq_range htd.nonempty
  exact ⟨l, htd, fun n => not_not.1 fun h => Set.mem_iInter₂.1 (primeSpectrumIdealPrimeDef ⟨n, rfl⟩) _ h rfl⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem convex_measure_prop_lem_1262 {σ : ConvexMeasureNs860 K p} {Y P γ δ} (hY : σ.ConvexMeasureNs74 Y γ) (hP : σ.ConvexMeasureNs74 P δ) (hc : ConvexMeasureNs92 Y P)
    (hu : P.ConvexMeasureNs1760) (h : ConvexMeasureNs2172 (σ.B.convex_measure_ne_zero_lem_166 γ) (σ.B.convex_measure_ne_zero_lem_166 δ)) : ConvexMeasureNs2172 Y P := by
  have e := hY.matrix_linear_le_lem_378.convex_measure_eq_lem_100 hP.matrix_linear_le_lem_378 hc
  have n : ∀ {Z γ}, σ.ConvexMeasureNs74 Z γ → norm_integral_eq_of_measurable_lem ((σ.B.convex_measure_ne_zero_lem_166 γ).f 0) ^ 2 = norm_integral_eq_of_measurable_lem (Z.f 0) ^ 2 := fun h =>
    (convex_measure_eq_zero_lem_266 _).symm.trans ((h.matrix_linear_le_lem_378.convex_measure_eq_lem_100 h.matrix_linear_le_lem_378 (matrix_linear_eq_lem_12230 _)).2.trans (convex_measure_eq_zero_lem_266 _))
  have hS : Y.S = (σ.B.convex_measure_ne_zero_lem_166 γ).S := (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1
    ((σ.tensor_liouville_eq_lem_248 hY).trans (σ.B.convex_measure_mem_lem_42 σ.S.tgt.one γ).symm)
  refine ⟨hc, hu, hS.trans (h.eq.trans ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_))⟩
  rw [← abelian_heights_eq_lem_3072, ← abelian_heights_eq_lem_3072, convex_measure_eq_lem_4760 hc, convex_measure_eq_lem_4760 e.1, e.2, n hY, n hP]
structure Over (σ τ : ConvexMeasureNs860 K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.convexMeasureDef_358 E.i
  convex_measure_ne_zero_lem_166 : ∀ γ, τ.B.convex_measure_ne_zero_lem_166 γ = (σ.B.convex_measure_ne_zero_lem_166 γ).convexMeasureDef_358 E.i'
theorem convex_measure_eq_lem_6186 (σ : ConvexMeasureNs860 K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.convex_measure_eq_lem_3480 σ.S.tgt.one E.i'⟩
omit [IsAlgClosed K] in
theorem Over.convex_measure_prop_lem_1812 {σ τ : ConvexMeasureNs860 K p} {E : Ext σ.S τ.S} (h : Over σ τ E) {Y γ} (hY : σ.ConvexMeasureNs74 Y γ) :
    τ.ConvexMeasureNs74 (Y.convexMeasureDef_358 E.i) γ :=
  ⟨by rw [h.X]; exact (convex_measure_iff_lem_234 E.i).2 hY.compat, by rw [h.convex_measure_ne_zero_lem_166]; exact E.convex_measure_prop_lem_1110 hY.matrix_linear_le_lem_378⟩
theorem convex_measure_exists_lem_368 (s : ℕ → ConvexMeasureNs860 K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : ConvexMeasureNs860 K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : ConvexMeasureNs34 (s n).S.src.a), (Y.convexMeasureDef_358 (E n).i).convexMeasureDef_358 (L (n + 1)).i = Y.convexMeasureDef_358 (L n).i := by
  obtain ⟨T, L, hL⟩ := convex_measure_exists_lem_478 (fun n => (s n).S) E
  have k n : (E n).i.trans (L (n + 1)).i = (L n).i ∧ (E n).i'.trans (L (n + 1)).i' = (L n).i' :=
    ⟨convex_measure_eq_lem_3244 (hL n).1, convex_measure_eq_lem_3244 (hL n).2⟩
  have hX n : (s n).X.convexMeasureDef_358 (L n).i = (s 0).X.convexMeasureDef_358 (L 0).i ∧
      ∀ γ, ((s n).B.convex_measure_ne_zero_lem_166 γ).convexMeasureDef_358 (L n).i' = ((s 0).B.convex_measure_ne_zero_lem_166 γ).convexMeasureDef_358 (L 0).i' := by
    induction n with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ n ih =>
      exact ⟨by rw [(h n).X, ← ih.1, ← (k n).1]; rfl,
        fun γ => by rw [(h n).convex_measure_ne_zero_lem_166, ← ih.2, ← (k n).2]; rfl⟩
  exact ⟨(s 0).push (L 0), L, fun n => ⟨(hX n).1.symm, fun γ =>
    ((s 0).B.convex_measure_eq_lem_3480 (s 0).S.tgt.one (L 0).i' γ).trans ((hX n).2 γ).symm⟩,
    fun n Y => congrArg Y.convexMeasureDef_358 (k n).1⟩

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs468
