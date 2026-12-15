import Proofs.CoreArithmetic.Subspace2CoreArithmetic2436
import Proofs.CoreArithmetic.Subspace2CoreArithmetic2518
import Proofs.CoreArithmetic.Subspace2CoreArithmeticEq

namespace Arithmetic2.Roth.Subspace2

noncomputable def coreArithmeticDef_1046 (k H : ℕ) : ℕ := linearRecurrenceDef_170 coreArithmeticDef_2518 abelianHeightsDef_574 k H

noncomputable def computableDef_44 (k H : ℕ) : ℕ := linearRecurrenceDef_22 coreArithmeticDef_2518 abelianHeightsDef_574 k H

private theorem computable_eq_lem_862 : Computable fun q : ℕ × ℕ => abelianHeightsDef_574 q.1 q.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
      Computable.snd)).of_eq fun p => by simp only [abelianHeightsDef_574]; ring

theorem core_arithmetic_eq_lem_22000 : PositivityThresholdWith coreArithmeticDef_1046 :=
  (core_arithmetic_eq_lem_21934 _ _ core_arithmetic_eq_lem_17622 core_arithmetic_eq_lem_14702).1

theorem computable_exists_lem_56 : PositivityFiniteWith computableDef_44 :=
  (core_arithmetic_eq_lem_21934 _ _ core_arithmetic_eq_lem_17622 core_arithmetic_eq_lem_14702).2

theorem computable_prop_lem_108 :
    ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ PositivityThresholdWith N ∧
      PositivityFiniteWith N' :=
  core_arithmetic_eq_lem_12596 core_arithmetic_eq_lem_14472 _ computable_eq_lem_862 core_arithmetic_eq_lem_14702

theorem core_arithmetic_iff_of_computable_lem_4 :
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m) :=
  core_arithmetic_eq_lem_10540 core_arithmetic_eq_lem_14472 _ computable_eq_lem_862 core_arithmetic_eq_lem_14702

end Arithmetic2.Roth.Subspace2
