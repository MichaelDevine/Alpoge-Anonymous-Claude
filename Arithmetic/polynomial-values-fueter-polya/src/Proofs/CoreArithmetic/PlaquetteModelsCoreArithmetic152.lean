module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs3738
public import Proofs.CombinatoricsGraph.PlaquetteModelsSum8
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs488CombinatoricsGraphExists

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2
open CombinatoricsGraphNs488

theorem core_arithmetic_prop_lem_152 (T k : ℕ) (Q J WittSubspaceNs754 Kv : Type) [Fintype Q] [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv] (matrix_eq_zero_lem_168 : card J ≤ 2 ^ k) :
    CoreArithmeticNs3216 (card Q * card J * (card Kv + 2 * k + 3)) 0 (card Q * card J * (card Kv + 2 * k + 2))
      (prodDef_10 (T := T) (Q := Q) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
      (prodDef_78 (Q := Q) (J := J) (WittSubspaceNs754 := Unit ⊕ WittSubspaceNs754) (Kv := Kv ⊕ Bool × Fin (k + 1))) := by
  obtain ⟨A, _, L, r, h1, h2, h3, h4⟩ := sum_eq_lem_344 (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv) matrix_eq_zero_lem_168
  have H : CoreArithmeticNs1548 _ _ CoreArithmeticInjNs2 Deduction := ⟨A, _, L, fun x i => x (r i), h1, h2, h3, fun _ => .polynomialRingsDef_42 _, h4⟩
  rw [mul_assoc, mul_assoc]
  exact (H.sum_prod_mem_of_mvpoly_poly_lem Q).prod_eq_lem_62 T

private lemma core_arithmetic_le_lem_2572 {G β L n d b τ₁ τ₂ : ℕ} (MatrixLinearNs1222 : 0 < G) (h_ne_zero_hyp_1158 : 0 < β) (n0 : 0 < n) (h_eq_hyp_7516 : 0 < L * d)
    (hb : L * d ≤ b) :
    1 + (10 ^ 7 * (G * n * β * b) + L * (G * (n * β * (5 * (d + τ₁) + 3)) + G * n * (5 * (d + τ₂) + 3))) ≤
      10 ^ 8 * (L + 1) * (G * n * β) * (b + τ₁ + τ₂) ∧
    1 + L * (2 * (G * n * β * b) + (G * (n * β * τ₁) + G * n * τ₂)) ≤ 10 * L * (G * n * β) * (b + τ₁ + τ₂) := by
  have L1 : 0 < L := Nat.pos_of_mul_pos_right h_eq_hyp_7516
  have d1 : d ≤ b := (Nat.le_mul_of_pos_left d L1).trans hb
  have mvpoly_poly_eq_lem_1986 : 0 < b := by omega
  have v1 : G * n ≤ G * n * β := Nat.le_mul_of_pos_right _ h_ne_zero_hyp_1158
  have v0 : 0 < G * n * β := by positivity
  have e : ∀ t, G * (n * β * t) = G * n * β * t := fun t => by ring
  rw [e, e]
  generalize G * n * β = V at *
  generalize G * n = U at *
  obtain ⟨w, hw⟩ : ∃ w, w = b + τ₁ + τ₂ := ⟨_, rfl⟩
  have linear_recurrence_eq_lem_476 : 1 ≤ V * w := Nat.mul_pos v0 (by omega)
  have linear_recurrence_eq_lem_486 : V * b ≤ V * w := by gcongr; omega
  have linear_recurrence_eq_lem_500 : V * (5 * (d + τ₁) + 3) ≤ V * (8 * w) := by gcongr; omega
  have linear_recurrence_eq_lem_320 : U * (5 * (d + τ₂) + 3) ≤ V * (8 * w) := by gcongr; omega
  have linear_recurrence_eq_lem_844 : V * τ₁ ≤ V * w := by gcongr; omega
  have linear_recurrence_eq_lem_372 : U * τ₂ ≤ V * w := by gcongr; omega
  have core_arithmetic_le_of_matrix_zmod_lem : V * w ≤ L * (V * w) := Nat.le_mul_of_pos_left _ L1
  have core_arithmetic_eq_lem_21820 := Nat.mul_le_mul_left L (show V * (5 * (d + τ₁) + 3) + U * (5 * (d + τ₂) + 3) ≤ 16 * (V * w) by linarith)
  have core_arithmetic_eq_lem_17608 := Nat.mul_le_mul_left L (show 2 * (V * b) + (V * τ₁ + U * τ₂) ≤ 4 * (V * w) by linarith)
  rw [← hw]
  exact ⟨by linarith, by linarith⟩

theorem core_arithmetic_prop_lem_3368 {T G β L B n d b τ₁ τ₂ : ℕ} (Q J WittSubspaceNs754 Kv : Type) [Fintype Q] [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv]
    (MatrixLinearNs1222 : 0 < G) (h_ne_zero_hyp_1158 : 0 < β) (constantZero : 0 < B) (matrix_eq_zero_lem_168 : card J ≤ G * B * β) (core_arithmetic_eq_lem_15176 : card WittSubspaceNs754 + card Kv + 1 ≤ L * d)
    (hb : L * d + card WittSubspaceNs754 + card Kv + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁) (h2 : G * n ≤ 2 ^ τ₂) :
    CoreArithmeticNs3216 (10 ^ 8 * (L + 1) * card Q * (G * n * β) * (b + τ₁ + τ₂)) 0
      (10 * L * card Q * (G * n * β) * (b + τ₁ + τ₂)) (prodDef_78 (T := T) (Q := Q) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
      (both (prodDef_10 (Q := Q × Fin L × Fin G) (J := Fin (2 * (n * β))) (WittSubspaceNs754 := Fin τ₁) (Kv := Fin b))
        (prodDef_10 (Q := Q × Fin L) (J := Fin (2 * (G * n))) (WittSubspaceNs754 := Fin τ₂) (Kv := Fin (β * b)))) := by
  obtain ⟨G, rfl⟩ := Nat.exists_eq_add_one.2 MatrixLinearNs1222
  obtain ⟨β, rfl⟩ := Nat.exists_eq_add_one.2 h_ne_zero_hyp_1158
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_one.2 constantZero
  have H := (combinatorics_graph_prop_lem_786 (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv) (combinatorics_graph_prop_lem_634 b d h1) (combinatorics_graph_prop_lem_634 ((β + 1) * b) d h2) matrix_eq_zero_lem_168 (by omega)
    (by omega) hn).sum_prod_mem_of_mvpoly_poly_lem Q
  have H' := H.target (g' := mvpoly_poly_eq_lem_28 (core_arithmetic_exists_lem_400 Q (core_arithmetic_exists_lem_400 (Fin L) (core_arithmetic_exists_lem_400 (Fin (G + 1)) CoreArithmeticInjNs2))) (core_arithmetic_exists_lem_400 Q (core_arithmetic_exists_lem_400 (Fin L) CoreArithmeticInjNs2)))
    (fun y k => y (k.elim (fun k => (k.1, k.2.1, .inl k.2.2)) fun k => (k.1, k.2.1, .inr k.2.2))) (fun _ => .polynomialRingsDef_42 _)
    fun y => by simp only [mvpoly_poly_eq_lem_28, core_arithmetic_exists_lem_400, prod_mul_distrib, Sum.elim_inl, Sum.elim_inr]
  have H'' := H'.target (g' := mvpoly_poly_eq_lem_28 (core_arithmetic_exists_lem_400 (Q × Fin L × Fin (G + 1)) CoreArithmeticInjNs2) (core_arithmetic_exists_lem_400 (Q × Fin L) CoreArithmeticInjNs2))
    (fun y k => y (k.map (fun k => (k.1.1, k.1.2.1, k.1.2.2, k.2)) fun k => (k.1.1, k.1.2, k.2))) (fun _ => .polynomialRingsDef_42 _)
    fun y => by simp only [mvpoly_poly_eq_lem_28, core_arithmetic_exists_lem_400, Fintype.prod_prod_type, Sum.map_inl, Sum.map_inr]
  obtain ⟨c1, c2⟩ := core_arithmetic_le_lem_2572 (τ₁ := τ₁) (τ₂ := τ₂) MatrixLinearNs1222 h_ne_zero_hyp_1158 (show 0 < n by omega)
    (show 0 < L * d by omega) (show L * d ≤ b by omega)
  have C := (H''.mono (Nat.mul_le_mul_left _ c1) (Nat.mul_le_mul_left _ c2)).prod_eq_lem_62 T
  simp only [mvpoly_poly_eq_lem_28, prod_mul_distrib] at C
  exact C.mono (le_of_eq (by ring)) le_rfl (le_of_eq (by ring))

end
end PlacedTensorLiouville.PlaquetteModels
