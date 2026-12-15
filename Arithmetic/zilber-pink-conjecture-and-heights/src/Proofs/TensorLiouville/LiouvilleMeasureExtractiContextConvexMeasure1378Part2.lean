module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106Part2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiSplitPart2
import Proofs.CoreArithmetic.CoreArithmeticNs662CoreArithmeticEqPart4
import Proofs.TensorLiouville.TensorLiouvilleNs140ConvexMeasure1378Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {F : Flat} {I : Finset matrixDef_658} {E : Finset ℝ}

section context
open CoreArithmeticNs662
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem convex_measure_prop_lem_1378 {Q : ConvexMeasureNs406 matrixDef_658 → Prop} {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'}
    (hs : s.CoreArithmeticModelNs Q) (hs' : s'.CoreArithmeticModelNs Q) : (s.core_arithmetic_prop_lem_8 s').CoreArithmeticModelNs Q :=
  TensorLiouvilleNs140.convex_measure_prop_lem_1378 hs hs'

private theorem tensor_liouville_eq_lem_154 (hE : ∀ a ∈ E, 0 < a) : Local2 I E ConvexMeasureNs406.mvpoly_poly_eq_lem_20 :=
  ⟨⟨⟨∅, CombinatoricsGraphNs422.combinatorics_graph_prop_lem_654⟩, fun t ht => by simp [CombinatoricsGraphNs422.combinatorics_graph_le_lem, ht]⟩,
    CombinatoricsGraphNs422.combinatorics_graph_prop_lem_668 CombinatoricsGraphNs422.combinatorics_graph_prop_lem_654 (empty_subset I), hE,
    fun s t hs hst _ => by simp [CombinatoricsGraphNs422.combinatorics_graph_le_lem, hs.not_ge, (hs.trans_le hst).not_ge]⟩

private theorem tensor_liouville_eq_lem_400 (x : ConvexMeasureNs406 matrixDef_658) : x.add ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = x := by
  funext t
  by_cases ht : t ≤ 0 <;> simp [ConvexMeasureNs406.add, CombinatoricsGraphNs422.combinatorics_graph_le_lem, ht]

private theorem TensorLiouvilleAuxNs.tensor_liouville_eq_lem_204 (Φ : TensorLiouvilleAuxNs F I E) (p : ℕ × ℕ) : TensorLiouvilleNs148 (Φ.Φ p) p.2 p.1 := by
  intro S hS
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  exact (Φ.combinatorics_graph_le_lem_808 p S).trans (F.convex_measure_eq_lem_3028 _)

private theorem TensorLiouvilleAuxNs.tendsto_eq_of_disjoint_lem_2 {I₁ I₂ : Finset matrixDef_658} (hd : Disjoint I₁ I₂)
    (Φ : TensorLiouvilleAuxNs F (I₁ ∪ I₂) E) {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'}
    (hs : s.CoreArithmeticModelNs (Local2 (I₁ ∪ I₂) E)) (hs' : s'.CoreArithmeticModelNs (Local2 (I₁ ∪ I₂) E))
    (h : s.ArtinGaloisNs2186 I₁) {x' x'' : ConvexMeasureNs406 matrixDef_658} (hx' : Local2 (I₁ ∪ I₂) E x') (h' : x'.ConvexMeasureNs1992 I₂)
    (hx'' : Local2 (I₁ ∪ I₂) E x'') (h'' : x''.ConvexMeasureNs1992 I₂) :
    Tendsto (fun p : ℕ × ℕ =>
      combinatoricsGraphDef_650 (Φ.Φ p) ((s.convexMeasureDef_724 fun x => x.add x').core_arithmetic_prop_lem_8 s') (I₁ ∪ I₂) p.2 p.1 -
      combinatoricsGraphDef_650 (Φ.Φ p) ((s.convexMeasureDef_724 fun x => x.add x'').core_arithmetic_prop_lem_8 s') (I₁ ∪ I₂) p.2 p.1)
      core_arithmetic_prop_lem_2590 (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hr | hr
  · exact tendsto_const_nhds.congr fun p => by simp [combinatoricsGraphDef_650]
  have coeff_ne_zero_of_val_lem : ∀ j, #(I₁ ∪ I₂) ≤ j →
      (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (coreArithmeticDef_950 s' (I₁ ∪ I₂) E j).c u ≠ 0 := by
    intro j hj
    rcases hr with ⟨r | r⟩
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj).some), by simp [coreArithmeticDef_950, hi]⟩
  have key : ∀ {a a' b b' m X e e' : ℝ}, a = a' → b = b' → |a' - m| ≤ e → |b' - m| ≤ e' →
      ‖(Fintype.card (ρ ⊕ ρ') : ℝ) * (a - X) - Fintype.card (ρ ⊕ ρ') * (b - X)‖ ≤
        Fintype.card (ρ ⊕ ρ') * (e + e') := by
    rintro a _ b _ m X e e' rfl rfl h1 h2
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, Nat.abs_cast, sub_sub_sub_cancel_right]
    gcongr
    exact (abs_sub_le a m b).trans (add_le_add h1 (abs_sub_comm m b ▸ h2))
  obtain ⟨K₁, K₁', h₁⟩ := abs_le_of_disjoint_lem (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := abs_le_of_disjoint_lem (ρ := ρ) hd hs.1 hx'' h h''
  have hc := ((tendsto_eq_lem_114 K₁ K₁').add (tendsto_eq_lem_114 K₂ K₂')).const_mul
    (Fintype.card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at hc
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [core_arithmetic_eventually_lem_32 (#(I₁ ∪ I₂) + 1)] with p ⟨hL, hj⟩
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  exact key (core_arithmetic_eq_lem_21440 _ (s.convexMeasureDef_724 fun x => x.add x') s' hj' (coeff_ne_zero_of_val_lem _ hj'))
    (core_arithmetic_eq_lem_21440 _ (s.convexMeasureDef_724 fun x => x.add x'') s' hj' (coeff_ne_zero_of_val_lem _ hj'))
    (h₁ p.2 p.1 _ s.β hj (Nat.cast_pos.2 hL) (Φ.tensor_liouville_eq_lem_204 p))
    (h₂ p.2 p.1 _ s.β hj (Nat.cast_pos.2 hL) (Φ.tensor_liouville_eq_lem_204 p))

end context

theorem TensorLiouvilleAuxNs.disjoint_exists_lem_8 (Φ : TensorLiouvilleAuxNs F I E) : IsDisjointSubsetPred2 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h1 h2
  obtain ⟨K, rfl, hK, hK'⟩ : ∃ K, K ∪ I₂ = I ∧ Disjoint K I₂ ∧ I₁ ⊆ K :=
    ⟨I \ I₂, sdiff_union_of_subset h2, sdiff_disjoint, subset_sdiff.2 ⟨h1, hd⟩⟩
  have e : s.convexMeasureDef_724 (fun x => x.add ConvexMeasureNs406.mvpoly_poly_eq_lem_20) = s := by
    cases s
    simp [WittSubspaceNs1120.convexMeasureDef_724, tensor_liouville_eq_lem_400]
  have core_arithmetic_eq_lem_15176 : (s.convexMeasureDef_724 fun x => x.add x').CoreArithmeticModelNs (Local2 (K ∪ I₂) E) :=
    ⟨fun i => combinatorics_graph_le_lem_1734 (hs.1 i) hx', hs.2⟩
  have t := Φ.tendsto_eq_of_disjoint_lem_2 hK hs hs' (fun i => CombinatoricsGraphNs422.combinatorics_graph_prop_lem_668 (h i) hK') hx' h'
    (tensor_liouville_eq_lem_154 hx'.2.2.1) (CombinatoricsGraphNs422.combinatorics_graph_prop_lem_668 CombinatoricsGraphNs422.combinatorics_graph_prop_lem_654 (empty_subset _))
  rw [e] at t
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.tendsto_eq_lem_118 (convex_measure_prop_lem_1378 core_arithmetic_eq_lem_15176 hs')).sub
    (Φ.tendsto_eq_lem_118 (convex_measure_prop_lem_1378 hs hs'))) (t.mono_left (Ultrafilter.of_le _)))

end PlacedTensorLiouville.LiouvilleMeasureExtraction
