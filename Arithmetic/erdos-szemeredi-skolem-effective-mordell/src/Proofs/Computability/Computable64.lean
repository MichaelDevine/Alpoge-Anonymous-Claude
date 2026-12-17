import Proofs.MvPolynomial.MvpolyLogComputableLe2
import Proofs.MvPolynomial.MvpolyPrimeSqrt
import Proofs.MvPolynomial.MvpolyMatrixFinset9
import Proofs.Prime.PrimeCoprimeFinsetMem
import Proofs.General.AuxLemmas980
import Proofs.Prime.PrimeCoprimeFinset
import Proofs.Prime.PrimeLogFinsetLe3
import Proofs.General.AuxLemmas971
import Proofs.WittVector.WittMvpolyIdealEq3
import Proofs.MvPolynomial.MvpolySubmoduleFinset3
import Proofs.WittVector.WittMvpolySubmoduleMem14
import Proofs.WittVector.WittMvpolySubmoduleEq31
import Proofs.WittVector.WittMvpolyAlgHomEq6
import Proofs.MvPolynomial.MvpolySum2
import Proofs.Finset.SqrtFinsetEq
import Proofs.General.Sqrt
import Proofs.General.AuxLeLemmas85
import Proofs.MvPolynomial.MvpolyMatrixLogLe2
import Proofs.MvPolynomial.MvpolyLogFinsetLe6
import Proofs.Finset.LogFinsetSumLe9
import Proofs.MvPolynomial.MvpolyPrimeLogEqZero
import Proofs.MvPolynomial.MvpolyPolyLogEq
import Proofs.MvPolynomial.MvpolyLogSqrtEq
import Proofs.MvPolynomial.MvpolyEval6
import Proofs.Computability.Computable69
import Proofs.WittVector.WittMvpolyPoly45
import Proofs.WittVector.WittMvpolySubmoduleEqZero3
import Proofs.WittVector.WittMvpolyCoeff2
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe14
import Proofs.General.Sqrt2
import Proofs.MvPolynomial.MvpolyExpLog2
import Proofs.MvPolynomial.MvpolyPrimeFinset7
import Proofs.MvPolynomial.MvpolyPolyMatrixEq47
import Proofs.WittVector.WittMvpolyRingHom27
import Proofs.WittVector.WittMvpolySubmoduleLe14
import Proofs.WittVector.WittMvpolySubmoduleEq35
import Proofs.MvPolynomial.MvpolyPrimeFinsetEq6
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq11
import Proofs.General.AuxLemmas990
import Proofs.General.AuxLemmas116
import Proofs.General.AuxLemmas638
import Proofs.General.AuxLemmas255
import Proofs.Computability.Computable76

namespace aux_sym_5167.AuxNs191

theorem aux_lem_18871 : mvpolyPrimeSqrtDef :=
  aux_lem_27731 aux_sym_9507.aux_lem_5327 aux_sym_9507.aux_lem_2126 (aux_sym_9507.aux_lem_14606 aux_sym_9507.aux_lem_5347) aux_sym_9507.aux_lem_32317 aux_sym_9507.aux_lem_19696 aux_sym_9507.aux_lem_9984

theorem aux_lem_1911 : sqrtDef_13 :=
  aux_lem_17698 aux_lem_3735 aux_lem_2967 (aux_sym_9507.aux_lem_5714 aux_sym_9507.aux_lem_5347) aux_lem_18871 aux_lem_22093 aux_lem_7334
    (aux_lem_13373 aux_lem_11268) aux_lem_5225 aux_lem_30477 aux_lem_26974 aux_lem_2294 aux_decl_855 aux_lem_22449

theorem aux_lem_23652 : auxDef_11936 sqrtDef_29 :=
  aux_lem_5749 aux_lem_19924 aux_lem_1911 aux_lem_23409 aux_lem_14545 aux_lem_7199 aux_lem_19471 aux_lem_26882 aux_lem_17772
    aux_lem_17045 aux_lem_17694 aux_lem_29176 aux_lem_11268 aux_lem_22093 aux_lem_7334 (aux_lem_13373 aux_lem_11268) aux_lem_24579

theorem aux_lem_5123 : mvpolyDef_110 :=
  aux_lem_30922 aux_lem_27093 aux_lem_22449 aux_lem_2294 aux_lem_26974 aux_decl_855 aux_lem_17717 aux_lem_12443

theorem aux_exists_lem_323 :
    (∃ C : ℕ → ℕ → ℕ → ℕ, mvpolyDef_354 sqrtDef_29 C ∧ mvpolyDef_10 sqrtDef_29 C ∧ mvpolyDef_83 sqrtDef_29 C) ∧
      auxDef_10240 ∧ auxDef_630 :=
  aux_exists_lem_464 aux_sym_7546 aux_sym_10514.aux_lem_5447 aux_lem_23652 aux_lem_5123 aux_lem_10089 aux_lem_25553 aux_lem_26443 aux_lem_8194
    (of_mvpoly_lem_299 mvpoly_lem_44)

theorem aux_lem_29430 {B : ℕ → ℕ} (hB : cardDef_25 B) :
    mvpolyDef_354 sqrtDef_29 (auxDef_8970 B) ∧ mvpolyDef_10 sqrtDef_29 (auxDef_8970 B) ∧ mvpolyDef_83 sqrtDef_29 (auxDef_8970 B) ∧
      RidoutWithInternal (auxDef_8614 (auxDef_8970 B)) ∧ auxDef_11247 (auxDef_11950 (auxDef_8970 B)) :=
  aux_lem_12202 hB aux_lem_23652 aux_lem_5123 aux_lem_10089 aux_lem_25553 aux_lem_26443 aux_lem_8194
    (of_mvpoly_lem_299 mvpoly_lem_44)

theorem of_computable_lem_8 {B : ℕ → ℕ} (hB : cardDef_25 B) (aux_sym_519 : Computable B) : computableDef_59 ∧ computableDef_137 :=
  of_computable_lem_6 hB aux_sym_519 aux_lem_28846 aux_lem_23652 aux_lem_5123 aux_lem_10089 aux_lem_25553 aux_lem_26443 aux_lem_8194
    (of_mvpoly_lem_299 mvpoly_lem_44)

theorem aux_lem_32922 :
    mvpolyDef_354 sqrtDef_29 (auxDef_8970 E.aux_sym_9577) ∧ mvpolyDef_10 sqrtDef_29 (auxDef_8970 E.aux_sym_9577) ∧ mvpolyDef_83 sqrtDef_29 (auxDef_8970 E.aux_sym_9577) ∧
      RidoutWithInternal (auxDef_8614 (auxDef_8970 E.aux_sym_9577)) ∧ auxDef_11247 (auxDef_11950 (auxDef_8970 E.aux_sym_9577)) :=
  aux_lem_29430 aux_lem_1948

theorem aux_lem_24239 :
    mvpolyDef_351 logDef_85 (fun d t => auxDef_8970 E.aux_sym_9577 (logDef_85 d t) d (auxDef_2416 t)) ∧
      mvpolyDef_70 logDef_85 (fun d t => auxDef_8970 E.aux_sym_9577 (logDef_85 d t) d (auxDef_2416 t)) :=
  aux_lem_1391 aux_lem_1948 aux_lem_23652 aux_lem_5123 aux_lem_10089 aux_lem_25553 aux_lem_26443 aux_lem_8194
    (of_mvpoly_lem_299 mvpoly_lem_44) aux_lem_1185

theorem aux_lem_26834 : computableDef_59 ∧ computableDef_137 := of_computable_lem_8 aux_lem_1948 computable_lem_474

end aux_sym_5167.AuxNs191
