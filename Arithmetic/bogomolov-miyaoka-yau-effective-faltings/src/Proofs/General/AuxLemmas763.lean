import Proofs.Computability.Computable60
import Proofs.General.AuxLemmas819
import Proofs.MvPolynomial.MvpolyPolyAlgHom32
import Proofs.Scheme.SchemeMvpolyRingHom4
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLt2
import Proofs.IntermediateField.IntermediateFieldMvpolyFinset3
import Proofs.NumberField.NumberFieldPlaceMvpoly60
import Proofs.Derivation.DerivationMvpolySubmoduleMem3
import Proofs.IntermediateField.IntermediateFieldValuationDerivationNeZero6
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLt6
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace41
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq25
import Proofs.General.AuxLemmas959
import Proofs.Derivation.DerivationMvpolyAlgHomEq8
import Proofs.NumberField.NumberFieldPlaceMvpolyEq29
import Proofs.Derivation.DerivationMvpolySubmoduleMem4
import Proofs.Derivation.DerivationMvpolyAlgHomEq7

namespace aux_sym_5167.AuxNs2305.AuxNs3294

open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844 AuxNs3019.AuxNs3294

theorem aux_lem_28309 : aux_decl_773 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[2] vojtaConstInternal) :=
  have aux_sym_8186 := aux_sym_5167.AuxNs2305.AuxNs4389.aux_lem_9707 vojtaConstInternal fun _ => le_rfl
  aux_lem_26447 _ _ (aux_sym_9103 1 2) (aux_sym_6476 1) (AuxNs32.aux_sym_1864 _ _ (aux_lem_22510 1) aux_sym_8186.1 aux_sym_8186.2.2.2.1)

theorem aux_lem_29578 (j : ℕ) (h : 4 < j) : numberFieldPlaceMvpolyDef_8 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[j] vojtaConstInternal) :=
  aux_lem_5836 _ _ (aux_sym_9103 4 j h) (aux_sym_6476 4) (aux_lem_17944 _ _ (aux_sym_9103 1 4) (aux_sym_6476 1))
    (aux_lem_24544 _ _ (aux_sym_9103 1 4) (aux_sym_6476 1))
    (aux_lem_14805 _ _ _ (aux_sym_9103 2 3) (aux_sym_9103 3 4) (aux_sym_6476 2) aux_lem_28309 (aux_lem_14081 _ _ (aux_sym_9103 2 3) (aux_sym_6476 2)))

theorem aux_lem_6410 (j : ℕ) (h : 4 < j) : intermediateFieldNumberFieldPlaceDef_9 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[j] vojtaConstInternal) :=
  aux_lem_16604 _ _ (aux_sym_9103 4 j h) (aux_sym_6476 4) (aux_lem_17944 _ _ (aux_sym_9103 1 4) (aux_sym_6476 1))
    (aux_lem_24544 _ _ (aux_sym_9103 1 4) (aux_sym_6476 1))
    (aux_lem_27954 _ _ _ (aux_sym_9103 2 3) (aux_sym_9103 3 4) (aux_sym_6476 2) aux_lem_28309 (aux_lem_14081 _ _ (aux_sym_9103 2 3) (aux_sym_6476 2)))

theorem aux_lem_23383 : numberFieldMvpolyFinrankDef_7 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[7] vojtaConstInternal) (auxDef_4561 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[7] vojtaConstInternal)) ∧
    numberFieldMvpolyFinrankDef_31 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[7] vojtaConstInternal) (auxDef_4561 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[7] vojtaConstInternal)) :=
  aux_lem_2495 _ _ (aux_sym_9103 6 7) (aux_sym_6476 6) (aux_lem_6257 _ _ (aux_sym_9103 1 6) (aux_sym_6476 1))
    (aux_lem_4610 aux_lem_28981 _ _ (aux_sym_9103 1 6).1 (aux_sym_6476 1) (aux_lem_14081 _ _ (aux_sym_9103 1 6) (aux_sym_6476 1)))
    (aux_lem_29578 6 (by norm_num)) (aux_lem_6410 6 (by norm_num))
    (aux_lem_14601 _ _ (aux_sym_9103 5 6) (aux_sym_6476 5) (aux_lem_24544 _ _ (aux_sym_9103 1 5) (aux_sym_6476 1))
      (aux_lem_6410 5 (by norm_num)))
    (aux_lem_25350 aux_lem_17522 _ _ (aux_lem_10466 vojtaConstInternal _
      ⟨aux_lem_12342, fun b => aux_lem_12342.aux_sym_4452 4 2 b⟩
      aux_sym_5167.AuxNs2305.AuxNs4389.aux_lem_9707 Field.aux_lem_20980 aux_sym_5167.AuxNs5844.aux_lem_20317))

theorem aux_lem_15640 :
    numberFieldFinrankLogDef_83 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[7] vojtaConstInternal) (auxDef_4561 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[7] vojtaConstInternal)) :=
  aux_lem_17324 (aux_lem_2671 aux_sym_1024 aux_lem_28981) _ _ _ (aux_sym_9103 5 6) (aux_sym_9103 6 7) (aux_sym_6476 5)
    (aux_lem_14081 _ _ (aux_sym_9103 5 6) (aux_sym_6476 5))
    (aux_lem_7576 aux_sym_1024 _ _ (aux_sym_9103 1 5).1 (aux_lem_14081 _ _ (aux_sym_9103 1 5) (aux_sym_6476 1)))
    (aux_lem_25895 (aux_lem_21198 aux_lem_30973) _ _ (aux_sym_9103 1 5) (aux_sym_6476 1)) (aux_lem_9530 5 (by norm_num))
    (aux_lem_23161 _ _ (aux_sym_9103 1 5) (aux_sym_6476 1)) (aux_lem_6257 _ _ (aux_sym_9103 1 5) (aux_sym_6476 1))
    (aux_lem_29578 5 (by norm_num))

theorem aux_lem_4974 : numberFieldMvpolyDef_10 := aux_lem_30194 aux_lem_28981

end aux_sym_5167.AuxNs2305.AuxNs3294
