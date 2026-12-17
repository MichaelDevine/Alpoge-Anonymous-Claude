import Proofs.General.AuxLemmas1457

set_option autoImplicit false
namespace AuxNs6871
open aux_sym_4729 aux_sym_4729.J ComplexNs
theorem aux_lem_23615 (h : AuxNs3007.AuxNs4553) {P : Prop} (k : ∀ F, AuxStruct123 F → aux_sym_6445.auxDef_12427 F → P) : P :=
  have o : AuxNs372 := ⟨h⟩
  (aux_exists_lem_475 (aux_lem_1852 o)).elim fun S n => use 14 fun F e g l => k (aux_sym_8270^[900] F)
    ⟨⟨aux_lem_4387.at g l 900, aux_le_lem_1804 e 900⟩, aux_lem_1852 o, (aux_lem_28935 o).at g l 900, (aux_lem_30248 o S n).at g l 900, (aux_lem_13103 o S n).at g l 900⟩
    ((aux_lem_22864 o).at g l 900)
end AuxNs6871
