import Proofs.General.AuxLemmas1308
import Proofs.General.AuxLemmas1314
import Proofs.General.AuxLemmas1313
import Proofs.General.Trace2
import Proofs.General.AuxLemmas1328
import Proofs.General.AuxLemmas1304
import Proofs.General.AuxLemmas1321
import Proofs.General.AuxLemmas1348
import Proofs.General.AuxLemmas1339
import Proofs.NumberField.NumberFieldPolyLinearMap4
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomEq14
import Proofs.MvPolynomial.MvpolyPolyRingHom73
import Proofs.General.AuxLemmas1342

namespace aux_sym_4781.aux_sym_9190.AuxNs4048
open aux_sym_5167 aux_sym_5167.V aux_sym_9190.AuxNs896 aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs836

theorem aux_lem_27084 (a : ℕ) : AuxNs5983 (aux_sym_217 a 7) (numberFieldPlaceFinrankDef_51 a) :=
  of_trace_lem aux_sym_7066 aux_lem_17180 aux_lem_9938 aux_lem_12454
      aux_lem_15426
    aux_lem_2369 aux_lem_3342 aux_lem_18748 aux_lem_10700
        aux_lem_32485
    aux_lem_27696 aux_lem_14093 aux_lem_3422 AuxNs6095.aux_lem_26819
        AuxNs4956.aux_lem_21518
    (AuxNs6637.aux_decl_485 aux_lem_17406) aux_sym_9444.elim
        AuxNs508.aux_lem_29469 a

theorem aux_lem_8052 {i : ℕ} (hi : 8 ≤ i) (a : ℕ) : mvpolyCardSumDef a (aux_sym_217 a i) :=
  aux_lem_28080 (aux_lem_8026 AuxNs207.aux_lem_8289) aux_sym_5760.aux_lem_4830
      AuxNs508.aux_lem_3500 aux_sym_7066 aux_lem_3626
      aux_lem_29914
    aux_lem_1705 (fun a => aux_lem_24392 (aux_sym_2892.aux_lem_1603 aux_sym_7066) a
      AuxNs3157.AuxNs47.aux_lem_6583 aux_sym_4781.AuxNs6735.aux_lem_29021
          aux_sym_4781.AuxNs6735.aux_lem_24506) aux_lem_27084 hi a

theorem aux_sym_9647 : auxDef_12697 := AuxNs423.aux_lem_17809.aux_sym_2624 aux_sym_7066 aux_lem_15936
    (aux_lem_8052 le_rfl)

theorem aux_sym_8652 : (∀ d n : ℕ, aux_sym_4157.SharpInequalityAtInternal d (1 / (n + 1)) (aux_decl_858 d n)) ∧
    aux_sym_4157.auxDef_1039 :=
  AuxNs423.aux_lem_31563 aux_sym_7066 (aux_lem_8052 le_rfl) AuxNs276.aux_decl_197 aux_lem_18971
      aux_sym_8528.log_lt_of_number_field_finrank_lem

end aux_sym_4781.aux_sym_9190.AuxNs4048

theorem aux_sym_4781.aux_decl_858 : aux_sym_4157.SharpInequalityAllDegreesInternal := aux_sym_4781.aux_sym_9190.AuxNs4048.aux_sym_8652.2
