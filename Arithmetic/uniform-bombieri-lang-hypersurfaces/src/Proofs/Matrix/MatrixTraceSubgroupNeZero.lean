module

public import Proofs.Matrix.MatrixDetTrace21
public import Proofs.Matrix.MatrixTraceSubgroupNeZero2
public import Proofs.Matrix.MatrixDetTraceNeZero8

@[expose] public section

namespace AuxNs3019

open scoped MatrixGroups

theorem aux_sym_10980 (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))) :
    (∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ G) ∨
    (¬ p ∣ Nat.card G ∧ (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ≤ 60) ∨
    ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ ≠ 0 ∧ ψ.trace = 0 ∧
      ∀ g ∈ G, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * ψ = c • (ψ * g) := by
  by_cases hp : p ∣ Nat.card G
  · rcases aux_sym_9428 G hp with aux_sym_6589 | aux_sym_9614
    · exact Or.inr (Or.inr (matrix_trace_ne_zero_of_subgroup_lem aux_sym_6589))
    · exact Or.inl aux_sym_9614
  · rcases aux_sym_1368 p G hp with ⟨J, aux_sym_5952, aux_sym_6395, hcomm⟩ | ⟨hidx, -⟩
    · refine Or.inr (Or.inr ⟨J, fun h => aux_sym_6395 (by simp [h]), aux_sym_5952, fun g hg => ?_⟩)
      rcases hcomm g hg with h | h
      · exact ⟨1, by rw [one_smul]; exact h⟩
      · exact ⟨-1, by rw [neg_one_smul]; exact h⟩
    · refine Or.inr (Or.inl ⟨hp, ?_⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      omega

end AuxNs3019
