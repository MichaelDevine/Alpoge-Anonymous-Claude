module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiSplit
import Proofs.CoreArithmetic.CoreArithmeticNs662CoreArithmeticEqPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {F : Flat} {I : Finset matrixDef_658} {E : Finset ℝ}

section context
open CoreArithmeticNs662
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem convex_measure_prop_lem_1378 {Q : ConvexMeasureNs406 matrixDef_658 → Prop} {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (hs : s.CoreArithmeticModelNs Q)
    (hs' : s'.CoreArithmeticModelNs Q) : (s.core_arithmetic_prop_lem_8 s').CoreArithmeticModelNs Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩

private theorem tensor_liouville_eq_lem_154 (hE : ∀ a ∈ E, 0 < a) : Local2 I E ConvexMeasureNs406.mvpoly_poly_eq_lem_20 :=
  ⟨⟨⟨∅, CombinatoricsGraphNs422.combinatorics_graph_prop_lem_654⟩, fun t ht => by rw [CombinatoricsGraphNs422.combinatorics_graph_le_lem, ite_eq_left ht]⟩,
    CombinatoricsGraphNs422.combinatorics_graph_prop_lem_668 CombinatoricsGraphNs422.combinatorics_graph_prop_lem_654 (empty_subset _), hE, fun s t hs hst _ => by
      rw [CombinatoricsGraphNs422.combinatorics_graph_le_lem, CombinatoricsGraphNs422.combinatorics_graph_le_lem, ite_eq_right hs.not_ge, ite_eq_right (hs.trans_le hst).not_ge]⟩

private theorem tensor_liouville_eq_lem_400 (x : ConvexMeasureNs406 matrixDef_658) : x.add ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = x := funext fun t => by
  rw [ConvexMeasureNs406.add, CombinatoricsGraphNs422.combinatorics_graph_le_lem]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]

private theorem TensorLiouvilleAuxNs.tensor_liouville_eq_lem_204 (Φ : TensorLiouvilleAuxNs F I E) (p : ℕ × ℕ) : TensorLiouvilleNs148 (Φ.Φ p) p.2 p.1 := fun S hS =>
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  (Φ.combinatorics_graph_le_lem_808 p S).trans (F.convex_measure_eq_lem_3028 _)

private theorem TensorLiouvilleAuxNs.tendsto_eq_of_disjoint_lem_2 {I₁ I₂ : Finset matrixDef_658} (hd : Disjoint I₁ I₂) (Φ : TensorLiouvilleAuxNs F (I₁ ∪ I₂) E)
    {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (hs : s.CoreArithmeticModelNs (Local2 (I₁ ∪ I₂) E)) (hs' : s'.CoreArithmeticModelNs (Local2 (I₁ ∪ I₂) E))
    (h : s.ArtinGaloisNs2186 I₁) {x' x'' : ConvexMeasureNs406 matrixDef_658} (hx' : Local2 (I₁ ∪ I₂) E x') (h' : x'.ConvexMeasureNs1992 I₂)
    (hx'' : Local2 (I₁ ∪ I₂) E x'') (h'' : x''.ConvexMeasureNs1992 I₂) :
    Tendsto (fun p : ℕ × ℕ => combinatoricsGraphDef_650 (Φ.Φ p) ((s.convexMeasureDef_724 fun x => x.add x').core_arithmetic_prop_lem_8 s') (I₁ ∪ I₂) p.2 p.1 -
      combinatoricsGraphDef_650 (Φ.Φ p) ((s.convexMeasureDef_724 fun x => x.add x'').core_arithmetic_prop_lem_8 s') (I₁ ∪ I₂) p.2 p.1) core_arithmetic_prop_lem_2590 (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hρ | hρ
  · simp only [combinatoricsGraphDef_650, Fintype.card_eq_zero, Nat.cast_zero, zero_mul, sub_zero, tendsto_const_nhds]
  obtain ⟨K₁, K₁', h₁⟩ := abs_le_of_disjoint_lem (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := abs_le_of_disjoint_lem (ρ := ρ) hd hs.1 hx'' h h''
  have h_sum_hyp_8 := ((tendsto_eq_lem_114 K₁ K₁').add (tendsto_eq_lem_114 K₂ K₂')).const_mul (Fintype.card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at h_sum_hyp_8
  refine squeeze_zero_norm' ((core_arithmetic_eventually_lem_32 (#(I₁ ∪ I₂) + 1)).mono fun p ⟨hL, hj⟩ => ?_) h_sum_hyp_8
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  have coeff_ne_zero_of_val_lem : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (coreArithmeticDef_950 s' (I₁ ∪ I₂) E p.2).c u ≠ 0 := by
    obtain ⟨r | r⟩ := hρ
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj').some), by simp [coreArithmeticDef_950, hi]⟩
  have e₁ := h₁ p.2 p.1 (matrixDef_456 (Φ.Φ p) s.v s' _ p.2 coeff_ne_zero_of_val_lem) s.β hj (by exact_mod_cast hL) (Φ.tensor_liouville_eq_lem_204 p)
  have e₂ := h₂ p.2 p.1 (matrixDef_456 (Φ.Φ p) s.v s' _ p.2 coeff_ne_zero_of_val_lem) s.β hj (by exact_mod_cast hL) (Φ.tensor_liouville_eq_lem_204 p)
  rw [combinatoricsGraphDef_650, combinatoricsGraphDef_650, ← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul, Nat.abs_cast,
    core_arithmetic_eq_lem_21440 _ (s.convexMeasureDef_724 _) s' hj' coeff_ne_zero_of_val_lem, core_arithmetic_eq_lem_21440 _ (s.convexMeasureDef_724 _) s' hj' coeff_ne_zero_of_val_lem]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le ..).trans (add_le_add e₁ ((abs_sub_comm ..).trans_le e₂)))
    (Nat.cast_nonneg _)

end context

theorem TensorLiouvilleAuxNs.disjoint_exists_lem_8 (Φ : TensorLiouvilleAuxNs F I E) : IsDisjointSubsetPred2 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h₁ h₂
  obtain ⟨I', hI', hd', rfl⟩ : ∃ I', I₁ ⊆ I' ∧ Disjoint I' I₂ ∧ I' ∪ I₂ = I :=
    ⟨I \ I₂, subset_sdiff.2 ⟨h₁, hd⟩, sdiff_disjoint, sdiff_union_of_subset h₂⟩
  have h0 := Φ.tendsto_eq_of_disjoint_lem_2 hd' hs hs' (fun i => CombinatoricsGraphNs422.combinatorics_graph_prop_lem_668 (h i) hI') hx' h' (tensor_liouville_eq_lem_154 hx'.2.2.1)
    (CombinatoricsGraphNs422.combinatorics_graph_prop_lem_668 CombinatoricsGraphNs422.combinatorics_graph_prop_lem_654 (empty_subset _))
  have witt_subspace_eq_zero_lem_174 : (s.convexMeasureDef_724 fun x => x.add ConvexMeasureNs406.mvpoly_poly_eq_lem_20) = s := by simp only [tensor_liouville_eq_lem_400, WittSubspaceNs1120.convexMeasureDef_724]
  have core_arithmetic_eq_lem_15176 : (s.convexMeasureDef_724 fun x => x.add x').CoreArithmeticModelNs (Local2 (I' ∪ I₂) E) := ⟨fun i => combinatorics_graph_le_lem_1734 (hs.1 i) hx', hs.2⟩
  rw [witt_subspace_eq_zero_lem_174] at h0
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.tendsto_eq_lem_118 (convex_measure_prop_lem_1378 core_arithmetic_eq_lem_15176 hs')).sub (Φ.tendsto_eq_lem_118 (convex_measure_prop_lem_1378 hs hs')))
    (h0.mono_left (Ultrafilter.of_le _)))

end PlacedTensorLiouville.LiouvilleMeasureExtraction
