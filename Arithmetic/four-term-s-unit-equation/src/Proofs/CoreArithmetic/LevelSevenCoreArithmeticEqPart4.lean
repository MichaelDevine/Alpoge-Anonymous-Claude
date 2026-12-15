import Proofs.WittSubspace.LevelSevenLam

noncomputable section

namespace Arithmetic2.LevelSeven

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Equiv

theorem core_arithmetic_eq_lem_7588 : IsWittSubspaceEqPred364 := by
  intro hP hL hA hT h0 h1 K F _ _ _ _ _ D u hs hu B hB C
  obtain ⟨⟨I, hI⟩, log_height_le_lem_26⟩ := hP K F D u hs hu B hB C
  have hI0 : I = ∅ := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨σ, x, hm, hlt, matrix_eq_of_mvpoly_poly_lem_14⟩ :=
      hL K F D u hs hu B hB C I (Set.nonempty_iff_ne_empty.2 coeff_ne_zero_of_val_lem) hI
    rcases matrix_eq_of_mvpoly_poly_lem_14 with rfl | rfl
    · exact hA K F D u hs hu B hB C hI σ x hm hlt
    · exact hT K F D u hs hu B hB C σ x hI hm hlt
  subst hI0
  refine ⟨hI, ?_⟩
  rcases log_height_le_lem_26 with hd | hq
  · have h_step_hyp_45920 : IsAbsEqZeroPred28 (fun _ => 7) := by
      refine ⟨fun _ => ⟨3, rfl⟩, ?_, fun σ => Or.inl ?_⟩
      · simp
        norm_num
      · simp [Nat.lcm_self]
        norm_num
    by_cases hz : ∃ x, ¬ IsCombinatoricsGraphExistsPred20 D (C.S x).polynomial_rings_lt_lem_158 u
    · exact absurd hd (h0 K F D u hs hu B hB C hI hz _ h_step_hyp_45920)
    · push Not at hz
      exact absurd hd (h1 K F D u hs hu B hB C hI hz _ h_step_hyp_45920)
  · exact hq

end Arithmetic2.LevelSeven
