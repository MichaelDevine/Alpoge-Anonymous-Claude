import Proofs.General.NnrealDefs2
import Proofs.General.NnrealSum3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

theorem aux_lem_20530 {Γ : Type} (g h : aux_sym_4202) (X : aux_sym_1797 → Γ) : aux_decl_574 (g * h * g⁻¹) (aux_decl_574 g X) =
    aux_decl_574 g (aux_decl_574 h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

end aux_sym_5167.E.AuxStruct286
