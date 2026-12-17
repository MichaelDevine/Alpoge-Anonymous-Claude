import Proofs.NumberField.NumberFieldPlaceMvpoly143
import Proofs.NumberField.NumberFieldMvpolyMatrix110

noncomputable section
namespace aux_sym_5167.AuxNs409
open AuxNs2565 aux_sym_4157 NumberField Height MvPolynomial Module V V.AuxNs417

def AuxNs3439 : Prop := ∀ aux_sym_889 𝒟 e B C, numberFieldMvpolyMatrixDef_3 aux_sym_889 𝒟 e B C →
  numberFieldMvpolyFinrankDef_98 aux_sym_889 𝒟 (AuxNs336 e) (lift e B) (lift e C) ∧
      finsetDef_166 aux_sym_889 𝒟 (AuxNs336 e) (lift e B) (lift e C)

end aux_sym_5167.AuxNs409
