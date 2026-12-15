module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs3738Part2
public import Proofs.CoreArithmetic.PlaquetteModelsSum8
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs488CombinatoricsGraphExistsPart2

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

theorem core_arithmetic_prop_lem_152 (T k : ℕ) (Q J WittSubspaceNs754 Kv : Type) [Fintype Q] [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv]
    (matrix_eq_zero_lem_168 : card J ≤ 2 ^ k) :
    CoreArithmeticNs3216 (card Q * card J * (card Kv + 2 * k + 3)) 0
      (card Q * card J * (card Kv + 2 * k + 2))
      (prodDef_10 (T := T) (Q := Q) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
      (prodDef_78 (Q := Q) (J := J) (WittSubspaceNs754 := Unit ⊕ WittSubspaceNs754) (Kv := Kv ⊕ Bool × Fin (k + 1))) := by
  obtain ⟨A, _, L, r, hA, hL, hs, e⟩ := sum_eq_lem_344 (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv) matrix_eq_zero_lem_168
  exact ((CoreArithmeticNs1548.sum_prod_mem_of_mvpoly_poly_lem Q ⟨A, _, L, fun z i => z (r i), hA, hL, hs, fun i => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _, e⟩).prod_eq_lem_62
    T).mono (mul_assoc ..).ge le_rfl (mul_assoc ..).ge

private lemma core_arithmetic_le_lem_2572 {G β L n d b τ₁ τ₂ : ℕ} (MatrixLinearNs1222 : 0 < G) (h_ne_zero_hyp_1158 : 0 < β) (n0 : 0 < n)
    (h_eq_hyp_7516 : 0 < L * d) (hb : L * d ≤ b) :
    1 + (10 ^ 7 * (G * n * β * b) +
        L * (G * (n * β * (5 * (d + τ₁) + 3)) + G * n * (5 * (d + τ₂) + 3))) ≤
      10 ^ 8 * (L + 1) * (G * n * β) * (b + τ₁ + τ₂) ∧
    1 + L * (2 * (G * n * β * b) + (G * (n * β * τ₁) + G * n * τ₂)) ≤
      10 * L * (G * n * β) * (b + τ₁ + τ₂) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (by rintro rfl; simp at h_eq_hyp_7516)
  have hd := (Nat.le_mul_of_pos_left d hL).trans hb
  have hU : G * n ≤ G * n * β := Nat.le_mul_of_pos_right _ h_ne_zero_hyp_1158
  simp only [show ∀ x, G * (n * β * x) = G * n * β * x from fun x => by ring]
  generalize hw : b + τ₁ + τ₂ = w
  have P : 0 < G * n * β * w := Nat.mul_pos (by positivity) (by omega)
  generalize G * n * β = V at hU P ⊢
  have linear_recurrence_eq_lem_486 : V * (5 * (d + τ₁) + 3) ≤ V * (8 * w) := Nat.mul_le_mul_left _ (by omega)
  have linear_recurrence_eq_lem_500 : G * n * (5 * (d + τ₂) + 3) ≤ V * (8 * w) := Nat.mul_le_mul hU (by omega)
  have linear_recurrence_eq_lem_320 : V * (2 * b + τ₁) ≤ V * (3 * w) := Nat.mul_le_mul_left _ (by omega)
  have linear_recurrence_eq_lem_844 : G * n * τ₂ ≤ V * w := Nat.mul_le_mul hU (by omega)
  constructor <;> nlinarith [Nat.mul_le_mul_left L (add_le_add linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500),
    Nat.mul_le_mul_left L (add_le_add linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844), Nat.mul_le_mul_left L P]

theorem core_arithmetic_prop_lem_3368 {T G β L B n d b τ₁ τ₂ : ℕ} (Q J WittSubspaceNs754 Kv : Type) [Fintype Q] [Fintype J]
    [Fintype WittSubspaceNs754] [Fintype Kv] (MatrixLinearNs1222 : 0 < G) (h_ne_zero_hyp_1158 : 0 < β) (constantZero : 0 < B) (matrix_eq_zero_lem_168 : card J ≤ G * B * β)
    (core_arithmetic_eq_lem_15176 : card WittSubspaceNs754 + card Kv + 1 ≤ L * d) (hb : L * d + card WittSubspaceNs754 + card Kv + 1 ≤ b)
    (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁) (h2 : G * n ≤ 2 ^ τ₂) :
    CoreArithmeticNs3216 (10 ^ 8 * (L + 1) * card Q * (G * n * β) * (b + τ₁ + τ₂)) 0
      (10 * L * card Q * (G * n * β) * (b + τ₁ + τ₂))
      (prodDef_78 (T := T) (Q := Q) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
      (both
        (prodDef_10 (Q := Q × Fin L × Fin G) (J := Fin (2 * (n * β))) (WittSubspaceNs754 := Fin τ₁) (Kv := Fin b))
        (prodDef_10 (Q := Q × Fin L) (J := Fin (2 * (G * n))) (WittSubspaceNs754 := Fin τ₂) (Kv := Fin (β * b)))) := by
  obtain _ | G := G; · omega
  obtain _ | β := β; · omega
  obtain _ | B := B; · omega
  have matrixLinearDef_962 := core_arithmetic_le_lem_2572 (L := L) (n := n) (b := b) (d := d) (τ₁ := τ₁) (τ₂ := τ₂) MatrixLinearNs1222 h_ne_zero_hyp_1158
    (by omega) (by omega) (by omega)
  have H := ((combinatorics_graph_prop_lem_786 (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv) (L := L) (B := B) (combinatorics_graph_prop_lem_634 b d h1)
    (combinatorics_graph_prop_lem_634 ((β + 1) * b) d h2) matrix_eq_zero_lem_168 (by omega) (by omega) hn).sum_prod_mem_of_mvpoly_poly_lem Q).target
    (fun y k => y (Sum.elim (fun p => (p.1.1, p.1.2.1, .inl (p.1.2.2, p.2)))
      (fun p => (p.1.1, p.1.2, .inr p.2)) k)) (fun _ => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _)
    (g' := mvpoly_poly_eq_lem_28
      (core_arithmetic_exists_lem_400 (Q × Fin L × Fin (G + 1))
        (CoreArithmeticInjNs2 (J := Fin (2 * (n * (β + 1)))) (WittSubspaceNs754 := Fin τ₁) (Kv := Fin b)))
      (core_arithmetic_exists_lem_400 (Q × Fin L)
        (CoreArithmeticInjNs2 (J := Fin (2 * ((G + 1) * n))) (WittSubspaceNs754 := Fin τ₂) (Kv := Fin ((β + 1) * b)))))
    fun y => by simp [core_arithmetic_exists_lem_400, mvpoly_poly_eq_lem_28, prod_mul_distrib, Fintype.prod_prod_type]
  refine CoreArithmeticNs3216.mono ?_ ((Nat.mul_le_mul_left (card Q) matrixLinearDef_962.1).trans_eq (by ring)) le_rfl
    ((Nat.mul_le_mul_left (card Q) matrixLinearDef_962.2).trans_eq (by ring))
  obtain ⟨A, _, L', r, hA, hL, hs, hr, e⟩ := H.prod_eq_lem_62 T
  exact ⟨A, _, L', r, hA, hL, hs, hr, fun x =>
    (e x).trans (by simp only [both, prodDef_10, mvpoly_poly_eq_lem_28, core_arithmetic_exists_lem_400, prod_mul_distrib])⟩

end
end PlacedTensorLiouville.PlaquetteModels
