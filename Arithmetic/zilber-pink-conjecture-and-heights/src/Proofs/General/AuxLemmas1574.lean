import Proofs.Derivation.DerivationMvpolyMatrix83
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly152

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs64.P


theorem aux_sym_8097 (aux_sym_8744 : auxDef_9884) (aux_sym_8261 : aux_sym_2654) (ge : aux_sym_8992) (ja : auxDef_6107) (le : AuxNs4880) (pb : derivationLinIndepPrimeDef) (aux_sym_10648 : AuxNs6120) :
    auxDef_3965 ∧ auxDef_10406 ∧ auxDef_8308 ∧ auxDef_9754 ∧ aux_sym_7729 ∧ auxDef_7453 ∧ auxDef_2537 ∧ auxDef_692 ∧ listProdDef ∧ auxDef_8735 :=
  have a := inj ge
  have b := aux_sym_374 aux_sym_8744 aux_sym_8261 ge ja le
  have c := aux_lem_21458 ja pb
  have d := aux_sym_196 c pb (aux_sym_5256 c aux_sym_10648)
  ⟨a, aux_sym_158 a, b, aux_decl_305 aux_sym_8261 le, aux_decl_298 aux_sym_8261 le b (aux_decl_305 aux_sym_8261 le), c, aux_sym_5256 c aux_sym_10648, d, aux_lem_12001 a (aux_sym_158 a) c, aux_sym_18 a (aux_sym_158 a) (aux_lem_12001 a (aux_sym_158 a) c) d⟩

end aux_sym_6671.AuxNs64.P
