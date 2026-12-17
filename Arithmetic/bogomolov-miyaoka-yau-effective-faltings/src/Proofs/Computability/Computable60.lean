import Proofs.General.AuxLemmas953
import Proofs.IntermediateField.IntermediateFieldMvpoly2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly72
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe15
import Proofs.General.AuxLemmas784
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationEq
import Proofs.MvPolynomial.MvpolyPolyAlgHom31
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly100
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq18
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly70
import Proofs.MvPolynomial.MvpolyAlgHomFinset9
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom21
import Proofs.MvPolynomial.MvpolyRingHomAlgHom33
import Proofs.NumberField.NumberFieldMvpolyFinset11
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLt
import Proofs.NumberField.NumberFieldPlaceMvpolyLe43
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly83
import Proofs.MvPolynomial.MvpolyPolyIdeal31

namespace aux_sym_5167.AuxNs2305.AuxNs3294

open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844 AuxNs3019.AuxNs3294

theorem aux_sym_9103 (i j : ℕ) (h : i < j := by norm_num) :
    AuxNs156 1 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[i] vojtaConstInternal) (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[j] vojtaConstInternal) :=
  aux_lem_32526 h

theorem aux_lem_22510 (j : ℕ) (h : 0 < j := by norm_num) : AuxNs156 1 vojtaConstInternal (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[j] vojtaConstInternal) := by
  have := aux_sym_9103 0 j h
  rwa [Function.iterate_zero_apply] at this

theorem aux_sym_6476 (i : ℕ) (h : 0 < i := by norm_num) : AuxNs210 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[i] vojtaConstInternal) :=
  aux_lem_24776 _ fun b => by
    have := (aux_lem_22510 i h).2 b
    rwa [Function.iterate_one] at this

theorem aux_lem_9530 (j : ℕ) (h : 3 < j) : derivationAlgHomFinsetDef_2 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[j] vojtaConstInternal) :=
  have aux_sym_7090 := aux_lem_32555 _ _ (aux_sym_9103 1 2)
  aux_lem_30942 aux_lem_20777 aux_lem_1725 _ _ (aux_sym_9103 3 j h) (aux_sym_6476 3) (aux_lem_19657 _ _ (aux_sym_9103 1 3) (aux_sym_6476 1))
    (aux_lem_21578 aux_lem_10315 aux_lem_20777 _ _ (aux_sym_9103 2 3) (aux_sym_6476 2) aux_sym_7090)
    (aux_lem_20730 _ _ (aux_sym_9103 2 3) (aux_sym_6476 2) aux_sym_7090) (aux_lem_25520 _ _ (aux_sym_9103 2 3) (aux_sym_6476 2) aux_sym_7090)

theorem cosetList_six_jumps :
    CosetListWithInternal (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[6] vojtaConstInternal) (auxDef_4561 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[6] vojtaConstInternal)) :=
  aux_lem_16448 _ _ _ (aux_sym_9103 4 5) (aux_sym_9103 5 6) (aux_sym_6476 4) (aux_lem_14081 _ _ (aux_sym_9103 4 5) (aux_sym_6476 4))
    (aux_lem_7576 aux_sym_1024 _ _ (aux_sym_9103 1 4).1 (aux_lem_14081 _ _ (aux_sym_9103 1 4) (aux_sym_6476 1)))
    (aux_lem_25895 (aux_lem_21198 aux_lem_30973) _ _ (aux_sym_9103 1 4) (aux_sym_6476 1))
    (aux_lem_21578 aux_lem_10315 aux_lem_20777 _ _ (aux_sym_9103 2 4) (aux_sym_6476 2) (aux_lem_32555 _ _ (aux_sym_9103 1 2)))
    (aux_lem_9530 4 (by norm_num)) (aux_lem_15431 _ _ (aux_sym_9103 1 4) (aux_sym_6476 1)) (aux_lem_23161 _ _ (aux_sym_9103 1 4) (aux_sym_6476 1))

theorem computable_lem_286 (i : ℕ) : Computable (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[i] vojtaConstInternal) ∧
    Computable₂ (auxDef_4561 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[i] vojtaConstInternal)) :=
  open AuxNs3019.AuxNs4389 in
  ⟨computable_lem_488 aux_sym_1529 aux_sym_5167.AuxNs5844.computable_lem_407.1 i,
    computable_lem_423 (computable_lem_488 aux_sym_1529 aux_sym_5167.AuxNs5844.computable_lem_407.1 i)⟩

end aux_sym_5167.AuxNs2305.AuxNs3294
