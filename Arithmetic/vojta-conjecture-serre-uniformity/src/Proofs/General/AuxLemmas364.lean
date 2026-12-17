module
public import Proofs.General.AuxLeLemmas14
public import Proofs.Prime.PrimeEnnrealNnrealLe
public import Proofs.Prime.PrimeEnnrealNnrealLe3
public import Proofs.WittVector.WittMvpolyMatrix37
public import Proofs.General.AuxLemmas341
public import Proofs.WittVector.WittMvpolyRingHom24
public import Proofs.WittVector.WittMvpolyPolyLt
public import Proofs.WittVector.WittMvpolyMatrix9
public import Proofs.General.AuxLemmas445
public import Proofs.WittVector.WittMvpolyRingHomLt2
public import Proofs.WittVector.WittMvpolyPolyIff
public import Proofs.MvPolynomial.MvpolyAlgHomPrime
public import Proofs.WittVector.WittMvpolyIdeal2
public import Proofs.WittVector.WittMvpolyAlgHom4
public import Proofs.Prime.PrimeMod3
public import Proofs.Prime.PrimeEnnrealNnrealEq3
public import Proofs.Prime.PrimeEnnrealNnrealEq
public import Proofs.Prime.PrimeEnnrealNnrealEq2
public import Proofs.WittVector.WittMvpolySubmodule
public import Proofs.WittVector.WittPrimeCoeffIff
public import Proofs.MvPolynomial.MvpolyFinsetFinsuppEq
public import Proofs.MvPolynomial.MvpolySubmodulePrime4
public import Proofs.WittVector.WittMvpolySubmodule13
public import Proofs.WittVector.WittMvpolySubmodule15

@[expose] public section

namespace aux_sym_5167.V.AuxNs391

theorem aux_sym_7066 : auxDef_8382 := aux_lem_28970

theorem aux_lem_19362 : primeEnnrealFinsuppDef := aux_lem_846

theorem aux_decl_614 : auxDef_3656 :=
  aux_lem_30035
    (fun p _ => aux_sym_5167.aux_sym_10678.AuxNs27.aux_lem_21226 p (aux_sym_5167.aux_sym_10678.AuxNs27.prime_lem_7 p)
      (aux_sym_5167.aux_sym_10678.AuxNs27.prime_lem_11 p) (aux_sym_5167.aux_sym_10678.AuxNs27.prime_lem_22 p))
    aux_lem_19362

theorem aux_lem_12331 : wittMvpolyMatrixDef_4 := aux_lem_25359

theorem aux_lem_3626 : wittMvpolyPrimeDef_41 :=
  aux_lem_5417
    (fun p _ K _ _ => ⟨aux_sym_5167.aux_sym_10678.AuxNs27.aux_decl_568 p K,
      aux_sym_5167.aux_sym_10678.AuxNs5246.prime_lem_18 p K aux_sym_5167.aux_sym_10678.AuxNs5246.aux_decl_911,
      aux_sym_5167.aux_sym_10678.AuxNs5246.prime_lem_25 p K (aux_sym_5167.aux_sym_10678.AuxNs5246.aux_decl_661 p) aux_sym_5167.aux_sym_10678.AuxNs5246.aux_decl_911,
      aux_sym_5167.aux_sym_10678.AuxNs5246.prime_lem_12 p K (aux_sym_5167.aux_sym_10678.AuxNs5246.aux_decl_661 p) aux_sym_5167.aux_sym_10678.AuxNs5246.aux_decl_911⟩)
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

end aux_sym_5167.V.AuxNs391
