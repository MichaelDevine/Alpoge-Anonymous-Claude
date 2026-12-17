import Proofs.General.AuxLemmas902
import Proofs.Valuation.ValuationDerivationMatrixEq3
import Proofs.General.AuxLemmas858
import Proofs.NumberField.NumberFieldPlaceMvpoly75
import Proofs.MvPolynomial.MvpolyAeval2
import Proofs.NumberField.NumberFieldMvpolyFinrankLe37
import Proofs.NumberField.NumberFieldMvpolyFinrank80
import Proofs.NumberField.NumberFieldFinsetLe3
import Proofs.NumberField.NumberFieldMvpolyFinrankEq15
import Proofs.General.AuxLemmas916
import Proofs.General.AuxLemmas1152
import Proofs.Derivation.DerivationMvpolySubmodule17
import Proofs.Computability.Computable104

noncomputable section
namespace aux_sym_5167.AuxNs890

open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_4157

theorem aux_lem_8686 (aux_sym_9085 : AuxNs228.auxDef_8525) (transfer : AuxNs228.auxDef_1547)
    (sections : AuxNs5666.AuxNs1176) (aux_sym_1529 : computableDef_3)
    (aux_sym_4991 : computableDef_40) : auxDef_190 :=
  (aux_sym_229 aux_sym_9085 transfer sections aux_sym_1529 aux_lem_32288 aux_lem_15536 aux_sym_3606 aux_sym_9745
    aux_lem_14774 aux_lem_28194 aux_lem_31608).1 aux_sym_4991

theorem aux_lem_13400 (aux_sym_9085 : AuxNs228.auxDef_8525) (transfer : AuxNs228.auxDef_1547)
    (sections : AuxNs5666.AuxNs1176) (aux_sym_1529 : computableDef_3)
    (aux_sym_4991 : computableDef_67) : aux_sym_6479 :=
  (aux_sym_229 aux_sym_9085 transfer sections aux_sym_1529 aux_lem_32288 aux_lem_15536 aux_sym_3606 aux_sym_9745
    aux_lem_14774 aux_lem_28194 aux_lem_31608).2 aux_sym_4991

theorem aux_lem_18395 (h : auxDef_190) : auxDef_9005 ∧ numberFieldFinrankAlgHomDef_18 :=
  ⟨(aux_sym_9504 aux_lem_2811 auxDef_9936).1 h.2.1, (aux_sym_9504 aux_lem_2811 auxDef_9936).2.2 h.2.2.1⟩

theorem aux_lem_24168 (good : aux_sym_8606 auxDef_1633) (h : aux_sym_6479) : auxDef_11775 :=
  (aux_sym_9504 aux_lem_2811 auxDef_1633).2.1 good h.2.1

theorem aux_lem_5477 (named : AuxNs409.AuxNs3439) (bound : AuxNs409.AuxNs6847)
    (h : AuxNs2565.AuxNs2475 auxDef_10445 fun g d => auxDef_10445 (g + d)) : computableDef_62 :=
  ⟨computable_lem_374, computable_lem_439, aux_lem_23275 aux_lem_11500 named bound h⟩

end aux_sym_5167.AuxNs890
