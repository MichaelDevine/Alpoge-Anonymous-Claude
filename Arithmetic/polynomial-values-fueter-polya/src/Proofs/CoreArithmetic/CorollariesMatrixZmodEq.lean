module

public import Proofs.MatrixLinear.CorollariesZmodZmod28
public import Proofs.MatrixLinear.CorollariesMatrixZmodEq
public import Proofs.MatrixLinear.CorollariesMatrixDetExists

@[expose] public section

namespace Corollaries

open scoped MatrixGroups

theorem matrix_zmod_eq_of_prime_lem_6 (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))) :
    (∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ G) ∨
    (¬ p ∣ Nat.card G ∧ (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ≤ 60) ∨
    ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ ≠ 0 ∧ ψ.trace = 0 ∧
      ∀ g ∈ G, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * ψ = c • (ψ * g) := by
  by_cases hp : p ∣ Nat.card G
  · rcases zmod_mem_of_matrix_card_lem G hp with core_arithmetic_eq_lem_15176 | val_fld_5846
    · exact Or.inr (Or.inr (matrix_zmod_eq_lem_32 core_arithmetic_eq_lem_15176))
    · exact Or.inl val_fld_5846
  · rcases matrix_det_exists_of_prime_card_lem p G hp with ⟨J, matrix_eq_zero_lem_168, diff_det_eq_of_matrix_lem_6, hcomm⟩ | ⟨hidx, -⟩
    · refine Or.inr (Or.inr ⟨J, fun h => diff_det_eq_of_matrix_lem_6 (by simp [h]), matrix_eq_zero_lem_168, fun g hg => ?_⟩)
      rcases hcomm g hg with h | h
      · exact ⟨1, by rw [one_smul]; exact h⟩
      · exact ⟨-1, by rw [neg_one_smul]; exact h⟩
    · refine Or.inr (Or.inl ⟨hp, ?_⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      omega

end Corollaries
