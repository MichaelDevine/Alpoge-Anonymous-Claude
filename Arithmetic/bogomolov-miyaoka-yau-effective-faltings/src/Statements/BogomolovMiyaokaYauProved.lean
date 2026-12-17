import Statements.BogomolovMiyaokaYauDefinitions
import Proofs.General.AuxLemmas669
import Proofs.General.AuxLemmas679

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYauProof

theorem aux_sym_8590 : BogomolovMiyaokaYau.Statement :=
  NumberFieldNs.iff.mpr ⟨aux_sym_5167.AuxNs6225.aux_sym_956.aux_lem_6039,
    aux_sym_5167.AuxNs6225.aux_sym_956.aux_sym_4681.1,
    aux_sym_5167.AuxNs6225.aux_sym_956.aux_sym_4681.2.1,
    aux_sym_5167.AuxNs6225.aux_sym_956.aux_sym_4681.2.2.1,
    aux_sym_5167.AuxNs6225.aux_sym_956.aux_sym_4681.2.2.2,
    aux_sym_5167.AuxNs6225.aux_sym_956.fibreIdentities,
    aux_sym_5167.AuxNs6225.aux_sym_956.globalModel⟩

end BogomolovMiyaokaYauProof
