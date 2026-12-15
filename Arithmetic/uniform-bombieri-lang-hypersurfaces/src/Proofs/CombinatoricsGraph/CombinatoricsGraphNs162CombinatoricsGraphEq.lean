import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq

namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CombinatoricsGraphNs162
open Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

theorem combinatorics_graph_eq_lem_1364 : IsCoreArithmeticEqPred1938 := by
  intro hV _ A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ hT hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP h_le_hyp_15198 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at h_le_hyp_15198
    obtain ⟨hs, hc⟩ := hM P hP h_le_hyp_15198.2
    exact hT P hP h_le_hyp_15198.1 _ (hH _ Z E p Y (Φ P) hE hs hc)

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CombinatoricsGraphNs162
