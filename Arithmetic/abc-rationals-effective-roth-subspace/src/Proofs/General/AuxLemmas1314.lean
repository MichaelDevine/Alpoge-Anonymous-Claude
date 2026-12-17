import Proofs.General.AuxLeLemmas144
import Proofs.Prime.PrimeEnnrealNnrealLe5
import Proofs.Prime.PrimeEnnrealNnrealLe4
import Proofs.WittVector.WittMvpolyMatrix67
import Proofs.General.AuxLemmas1325
import Proofs.WittVector.WittMvpolyRingHom32
import Proofs.WittVector.WittMvpolyPolyLt2
import Proofs.WittVector.WittMvpolyMatrix58
import Proofs.General.AuxLemmas1300
import Proofs.WittVector.WittMvpolyRingHomLt3
import Proofs.WittVector.WittMvpolyPolyIff4
import Proofs.MvPolynomial.MvpolyAlgHomPrime5
import Proofs.WittVector.WittMvpolyIdeal12
import Proofs.WittVector.WittMvpolyAlgHom8
import Proofs.Prime.PrimeMod14
import Proofs.WittVector.WittMvpolySubmodule77
import Proofs.WittVector.WittMvpolySubmoduleEq50
import Proofs.MvPolynomial.MvpolySubmodulePrime18
import Proofs.WittVector.WittMvpolyPrimeIff

section

namespace aux_sym_4781.aux_sym_9190.AuxNs896

theorem aux_sym_7066 : auxDef_8382 := aux_lem_28970

theorem aux_lem_19362 : primeEnnrealFinsuppDef := aux_lem_846

theorem aux_decl_614 : auxDef_3656 :=
  aux_lem_30035 of_prime_lem_94 aux_lem_19362

theorem aux_lem_12331 : wittMvpolyMatrixDef_4 := aux_lem_25359

theorem aux_lem_3626 : wittMvpolyPrimeDef_41 :=
  aux_lem_5417
    (fun p _ K _ _ => ⟨of_prime_lem_56 p K,
      aux_sym_8528.prime_lem_18 p K aux_sym_8528.aux_decl_867,
      aux_sym_8528.prime_lem_25 p K (aux_sym_8528.prime_lem_6 p) aux_sym_8528.aux_decl_867,
      aux_sym_8528.prime_lem_12 p K (aux_sym_8528.prime_lem_6 p) aux_sym_8528.aux_decl_867⟩)
    aux_decl_614 aux_lem_12331

theorem aux_lem_8569 : primeDef_129 := aux_lem_13316

theorem aux_sym_5650 : sumDef_148 := aux_lem_18265

theorem aux_lem_33329 : wittMvpolyPrimeDef_8 := aux_lem_31555 aux_sym_5650

theorem aux_lem_29914 : AuxNs4966 := aux_lem_22034 aux_lem_33329

theorem aux_sym_1397 : AuxNs440 := aux_lem_14671 aux_sym_5650 aux_lem_8569

theorem aux_lem_2813 : wittMvpolyPrimeDef_14 := aux_lem_17873 aux_sym_5650 aux_lem_8569 aux_lem_33329

theorem aux_sym_10066 : AuxNs6727 := aux_lem_16677

theorem aux_lem_1913 : AuxNs5303 := aux_lem_32234 aux_sym_5650 aux_lem_8569

theorem aux_lem_1705 : AuxNs4217 :=
  aux_lem_1907 aux_sym_1397 aux_lem_2813 aux_sym_10066 aux_lem_1913

end aux_sym_4781.aux_sym_9190.AuxNs896
