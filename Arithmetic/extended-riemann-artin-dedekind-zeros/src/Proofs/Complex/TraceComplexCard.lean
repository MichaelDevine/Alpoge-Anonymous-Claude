module

public import Proofs.Finrank.FinrankSubgroupComplex

@[expose] public section

namespace aux_sym_10207

open scoped Classical

open Module


theorem aux_lem_21832 : finrankComplexCardDef := by
  intro G _ _ V _ _ _ ρ
  have aux_sym_8036 : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  letI : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero aux_sym_8036
  rw [← (Representation.isProj_averageMap ρ).trace, Nat.card_eq_fintype_card]
  simp [Representation.character, Representation.averageMap, GroupAlgebra.average,
    _root_.map_sum]

end aux_sym_10207
