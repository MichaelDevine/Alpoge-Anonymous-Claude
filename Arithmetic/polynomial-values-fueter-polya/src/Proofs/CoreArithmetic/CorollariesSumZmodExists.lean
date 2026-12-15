module
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraphEqPart2

@[expose] public section

namespace Corollaries

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem sum_zmod_exists_of_matrix_lem_2 {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ ≠ 0)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ Y, (if matrixZmodMatrixDef_16 Y ψ = 0 then ZMod.stdAddChar (matrixZmodMatrixDef_16 X Y) else 0) =
      (p : ℂ) ^ 3 * (if ∃ k : ZMod p, X = k • ψ then 1 else 0) := by
  classical
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hind : ∀ a : ZMod p, (if a = 0 then (1 : ℂ) else 0) =
      (p : ℂ)⁻¹ * ∑ c : ZMod p, ZMod.stdAddChar (c * a) := by
    intro a
    rw [AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    split_ifs <;> simp [hp]
  have key : ∀ Y, (if matrixZmodMatrixDef_16 Y ψ = 0 then ZMod.stdAddChar (matrixZmodMatrixDef_16 X Y) else 0) =
      (p : ℂ)⁻¹ * ∑ c : ZMod p, ZMod.stdAddChar (matrixZmodMatrixDef_16 Y (X + c • ψ)) := by
    intro Y
    rw [← boole_mul, hind, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [combinatorics_graph_eq_of_matrix_zmod_lem_12, combinatorics_graph_eq_of_matrix_zmod_lem_32, AddChar.map_add_eq_mul, matrix_zmod_eq_lem_26 Y X,
      mul_comm]
  rw [Finset.sum_congr rfl fun Y _ => key Y, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [zmod_eq_zero_of_sum_lem_16]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have hc : ∀ c : ZMod p, (k • ψ + c • ψ = 0) ↔ (-k = c) := by
      intro c
      rw [← add_smul, smul_eq_zero, or_iff_left hψ, neg_eq_iff_add_eq_zero, add_comm]
    simp_rw [hc, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    field_simp
  · have hz : ∀ c : ZMod p, X + c • ψ ≠ 0 := fun c hc =>
      h ⟨-c, by rw [neg_smul, eq_neg_iff_add_eq_zero, hc]⟩
    simp [hz]

end Corollaries
