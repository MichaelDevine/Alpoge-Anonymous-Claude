import Proofs.General.AuxLemmas904
import Proofs.NumberField.NumberFieldPlaceMvpoly63
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff
import Proofs.NumberField.NumberFieldMvpolyMatrix76
import Proofs.Prime.PrimeCoprimeExpLe
import Proofs.NumberField.NumberFieldDerivationMvpoly31
import Proofs.NumberField.NumberFieldPlaceMvpolyNeZero7
import Proofs.NumberField.NumberFieldMvpolyFinrank84
import Proofs.NumberField.NumberFieldPlaceMatrixLe24
import Proofs.General.AuxLemmas746
import Proofs.NumberField.NumberFieldMvpolyPolyEq18
import Proofs.Matrix.MatrixDetFinsetNe
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly69
import Proofs.NumberField.NumberFieldPlaceMvpoly78
import Proofs.NumberField.NumberFieldPlaceMatrixLe26
import Proofs.NumberField.NumberFieldPlaceIdeal5

namespace aux_sym_5167.AuxNs436

open aux_sym_5167.V.aux_sym_7037

theorem aux_sym_7389 : AuxNs5867 :=
  ⟨aux_lem_30831, aux_lem_18825, aux_lem_5879, aux_lem_14523, AuxNs3276, aux_lem_16711,
    aux_lem_6936, aux_lem_15420, aux_lem_22310, aux_lem_28414, aux_lem_13994, aux_lem_6864,
    aux_lem_27977, AuxNs1459⟩

theorem aux_decl_435 : AuxNs3439 := aux_lem_17370 aux_sym_7389

theorem aux_lem_138 : auxDef_907 (aux_sym_1727 const) :=
  have lift : ∀ G, aux_sym_8606 G → Lift G (aux_sym_1727 G) := fun _ h => ⟨h, h.aux_sym_1554 (i := 1) (by norm_num)⟩
  aux_lem_25859 _ _ (lift _ (AuxNs105.AuxNs2938.AuxNs3168.aux_sym_4663.1.aux_sym_9103 4)) aux_decl_435.2.2.1

end aux_sym_5167.AuxNs436
