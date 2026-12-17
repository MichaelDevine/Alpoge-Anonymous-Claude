import Proofs.Computability.PrimeComputable2
import Proofs.NumberField.NumberFieldMvpolyPoly48
import Proofs.NumberField.NumberFieldMvpolyPolyLe29
import Proofs.NumberField.NumberFieldMvpolyPoly65
import Proofs.NumberField.NumberFieldMvpolyFinrank74
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation34

namespace aux_sym_5167.AuxNs5844

open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

def auxDef_9936 : ℕ → ℕ := aux_sym_1727 vojtaConstInternal

theorem aux_lem_12342 : aux_sym_8606 vojtaConstInternal :=
  (aux_decl_698 E.aux_sym_9577 aux_sym_10515 aux_lem_1948 aux_lem_2367).1.aux_sym_9103 7

theorem aux_lem_12540 : AuxNs5666.numberFieldFinrankLogDef_73 auxDef_9936 (auxDef_4561 auxDef_9936) := by
  have hH := (aux_decl_698 E.aux_sym_9577 aux_sym_10515 aux_lem_1948 aux_lem_2367).1
  have hle : ∀ b, aux_sym_1727 (aux_sym_1727^[3] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) b ≤ vojtaConstInternal b := by
    intro b
    rw [← Function.iterate_succ_apply' aux_sym_1727 3 (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)]
    exact hH.aux_sym_4452 4 3 b
  have hS : AuxNs5666.numberFieldMvpolyFinrankDef_101 vojtaConstInternal :=
    AuxNs5666.aux_lem_24247 aux_lem_22941 aux_lem_5177 Field.aux_lem_5934 AuxNs5666.aux_sym_7185
      AuxNs5666.aux_lem_1539 hH vojtaConstInternal hle
  have aux_sym_5952 : AuxNs156 (0 + 1) vojtaConstInternal auxDef_9936 := by
    refine ⟨aux_lem_12342, fun b => ?_⟩
    rw [zero_add, Function.iterate_one]
    exact le_of_eq (by unfold auxDef_9936; rfl)
  exact AuxNs5666.aux_lem_26183 vojtaConstInternal auxDef_9936 (AuxNs156.lift aux_sym_5952) hS aux_lem_5647

theorem aux_sym_10924 : aux_sym_4157.auxDef_8874 :=
  AuxNs5666.aux_lem_1499 _ _ aux_lem_12540

end aux_sym_5167.AuxNs5844
