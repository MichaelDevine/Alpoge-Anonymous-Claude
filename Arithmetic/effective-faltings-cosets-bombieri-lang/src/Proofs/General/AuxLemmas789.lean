import Proofs.Computability.Computable60
import Proofs.General.AuxLemmas856
import Proofs.Scheme.SchemeMvpolyRingHom4
import Proofs.MvPolynomial.MvpolyPolyLinearMap7
import Proofs.Valuation.ValuationMvpolyPolyLe6
import Proofs.MvPolynomial.MvpolyRingHomAlgHom40
import Proofs.MvPolynomial.MvpolyRingHomAlgHom36
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq46
import Proofs.MvPolynomial.MvpolyPolySubmodule31
import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe7
import Proofs.Derivation.DerivationMvpolyAlgHom13
import Proofs.MvPolynomial.MvpolyAlgHomEval
import Proofs.Galois.GaloisIntermediateFieldNumberField33
import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe3
import Proofs.MvPolynomial.MvpolyIff2
import Proofs.MvPolynomial.MvpolyAlgHomExists
import Proofs.NumberField.NumberFieldFinrankLog22
import Proofs.Galois.GaloisPolyMatrixEq
import Proofs.General.AuxLemmas716

namespace aux_sym_5167.AuxNs2305.AuxNs3294

open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844 AuxNs3019.AuxNs3294

theorem aux_sym_5419 (j : ℕ) (h : 0 < j) : AuxNs32.AuxNs990 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[j] vojtaConstInternal) :=
  have aux_sym_8186 := aux_sym_5167.AuxNs2305.AuxNs4389.aux_lem_9707 vojtaConstInternal fun _ => le_rfl
  AuxNs32.aux_sym_1864 _ _ (aux_lem_22510 j h) aux_sym_8186.1 aux_sym_8186.2.2.2.1

theorem aux_lem_26898 : mvpolyFinsetCardDef_9 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[3] vojtaConstInternal) :=
  aux_lem_30984 _ _ (aux_sym_9103 2 3) (aux_sym_6476 2) (aux_sym_5419 2 (by norm_num)) (aux_lem_32555 _ _ (aux_sym_9103 1 2))

theorem aux_lem_26677 : galoisIntermediateFieldPolyDef_2 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[7] vojtaConstInternal) :=
  aux_lem_29769 aux_lem_22504 aux_lem_32042 aux_lem_11420 _ _ (aux_sym_9103 6 7) (aux_sym_6476 6)
    (aux_lem_28500 aux_lem_3970 aux_lem_29459 aux_sym_1024 aux_lem_22504 _ _ (aux_sym_9103 1 6)
      (aux_lem_21484 aux_lem_3970 _ _ (aux_lem_22510 1)))
    (aux_lem_29354 _ _ _ (aux_sym_9103 4 5) (aux_sym_9103 5 6) (aux_sym_6476 4) (aux_lem_14081 _ _ (aux_sym_9103 4 5) (aux_sym_6476 4))
      (aux_lem_18518 _ _ (aux_sym_9103 1 4) (aux_sym_6476 1)) (aux_lem_8083 _ _ (aux_sym_9103 3 4) (aux_sym_6476 3) aux_lem_26898))
    (aux_lem_3529 _ _ (aux_sym_9103 1 6) (aux_sym_6476 1)) (aux_lem_28906 _ _ (aux_sym_9103 1 6)) (aux_lem_8083 _ _ (aux_sym_9103 3 6) (aux_sym_6476 3) aux_lem_26898)
    (aux_lem_11695 _ _ (aux_sym_9103 3 6) (aux_sym_6476 3) (aux_lem_32555 _ _ (aux_sym_9103 1 3))
      (aux_lem_20730 _ _ (aux_sym_9103 2 3) (aux_sym_6476 2) (aux_lem_32555 _ _ (aux_sym_9103 1 2))) aux_lem_26898)

theorem aux_lem_23178 : polyAlgHomAevalDef_16 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[7] vojtaConstInternal) :=
  aux_lem_11687 aux_lem_20777 aux_lem_14352 _ _ _ (aux_sym_9103 4 5) (aux_sym_9103 5 7) (aux_sym_6476 4)
    (aux_lem_14081 _ _ (aux_sym_9103 4 5) (aux_sym_6476 4)) (aux_lem_26447 _ _ (aux_sym_9103 1 4) (aux_sym_6476 1) (aux_sym_5419 1 (by norm_num)))
    (aux_lem_8083 _ _ (aux_sym_9103 3 4) (aux_sym_6476 3) aux_lem_26898) (aux_lem_18518 _ _ (aux_sym_9103 1 4) (aux_sym_6476 1))
    (aux_lem_12251 _ _ (aux_sym_9103 1 4))

theorem aux_lem_14859 : intermediateFieldNumberFieldMvpolyDef_15 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[10] vojtaConstInternal) :=
  aux_lem_28639 _ _ _ (aux_sym_9103 8 9) (aux_sym_9103 9 10) (aux_sym_6476 8) (aux_lem_14081 _ _ (aux_sym_9103 8 9) (aux_sym_6476 8))
    (aux_lem_7576 aux_sym_1024 _ _ (aux_sym_9103 1 8).1 (aux_lem_14081 _ _ (aux_sym_9103 1 8) (aux_sym_6476 1)))
    (aux_lem_18518 _ _ (aux_sym_9103 1 8) (aux_sym_6476 1))
    (aux_lem_21732 aux_sym_1024 _ _ (aux_sym_9103 3 8) (aux_sym_6476 3)
      (aux_lem_25895 (aux_lem_21198 aux_lem_30973) _ _ (aux_sym_9103 1 3) (aux_sym_6476 1))
      (aux_lem_21578 aux_lem_10315 aux_lem_20777 _ _ (aux_sym_9103 2 3) (aux_sym_6476 2) (aux_lem_32555 _ _ (aux_sym_9103 1 2))) aux_lem_26898)
    (aux_lem_13961 _ _ (aux_sym_9103 7 8) aux_lem_26677 aux_lem_23178)
    (aux_lem_25895 (aux_lem_21198 aux_lem_30973) _ _ (aux_sym_9103 1 8) (aux_sym_6476 1)) (aux_lem_9530 8 (by norm_num))
    (aux_lem_23161 _ _ (aux_sym_9103 1 8) (aux_sym_6476 1)) (aux_lem_3048 _ _ (aux_sym_9103 1 8))

end aux_sym_5167.AuxNs2305.AuxNs3294
