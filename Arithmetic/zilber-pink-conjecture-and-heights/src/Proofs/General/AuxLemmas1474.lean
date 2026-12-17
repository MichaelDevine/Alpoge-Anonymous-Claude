import Proofs.General.AuxDefs69
import Proofs.General.AuxLeLemmas203
import Proofs.Matrix.MatrixDetSubmodule66
import Proofs.General.AuxLemmas1572

set_option autoImplicit false
namespace aux_sym_4729.AuxNs3982
open aux_sym_6671 aux_sym_4729.aux_sym_10314
variable (o : aux_sym_4940)
include o
theorem aux_sym_6643 (F : ℕ → ℕ) (g : AuxStruct114 F) : X.auxDef_11313 (aux_sym_8270^[784] F) ∧ X.AuxNs1720 (aux_sym_8270^[784] F) ∧ X.auxDef_7120 (aux_sym_8270^[784] F) :=
  ⟨aux_sym_6458 g (@aux_lem_698 (aux_sym_43 g) o), aux_sym_373 g (@aux_lem_30407 (aux_sym_43 g) o), aux_decl_195 g (@aux_lem_25733 (aux_sym_43 g) o)⟩
theorem aux_lem_26241 (F : ℕ → ℕ) (g : AuxStruct114 F) : AuxNs4685.auxDef_1854 (aux_sym_8270^[784] F) := AuxNs674.aux_lem_6310 g (@aux_lem_25267 (aux_sym_43 g) o)
theorem aux_sym_289 (F : ℕ → ℕ) (g : AuxStruct114 F) : AuxNs4685.auxDef_10588 (aux_sym_8270^[784] F) := AuxNs674.aux_lem_27772 g (@aux_lem_32094 (aux_sym_43 g) o)
theorem aux_lem_8561 (F : ℕ → ℕ) (g : AuxStruct114 F) (e : aux_sym_5021.auxDef_479 F) : aux_sym_6445.auxDef_5586 (aux_sym_8270^[784] F) :=
  AuxNs674.aux_lem_23629 g (@aux_lem_17379 (aux_sym_43 g) o) (@aux_lem_25506 (aux_sym_43 g) o) (@aux_lem_22095 (aux_sym_43 g) o) e
theorem aux_sym_179 (aux_sym_9054 : aux_sym_7188.mvpolyIdealComplexDef_3) (aux_sym_3501 : aux_sym_7188.derivationDef_32) (aux_sym_2220 : aux_sym_7188.detComplexDerivDef) (aux_sym_7980 : aux_sym_7188.auxDef_6107) (tb : W.measureMvpolyComplexDef) (aux_sym_3836 : aux_sym_7188.auxDef_10081) (aux_sym_6198 : aux_sym_7188.complexDerivDef_6) (S : aux_sym_10109) (aux_sym_9445 : aux_sym_10278.complexDef_314 S)
    (aux_sym_5026 : W.auxDef_4220 S) (F : ℕ → ℕ) (g : AuxStruct114 F) : X.aux_sym_10315 (aux_sym_8270^[784] F) S := fun D n R c a b => by
  letI := aux_sym_43 g
  exact (aux_lem_27510 o.aux_sym_7219 (aux_lem_24978 o) aux_sym_9445 aux_sym_5026 o.aux_sym_6429 (aux_lem_31524 o) aux_sym_9054 aux_sym_3501 aux_sym_2220 aux_sym_7980 tb aux_sym_3836 aux_sym_6198 (aux_lem_17379 o) (aux_lem_25506 o) (aux_lem_22095 o)
    (aux_lem_8632 o) (aux_lem_5874 o) (aux_lem_27948 o) D n R c a b).imp fun _ h => ⟨h.1.trans (aux_le_lem_1290 g (by decide) R), h.2⟩
end aux_sym_4729.AuxNs3982
