import Proofs.MvPolynomial.MvpolyLogComputableLe3
import Proofs.MvPolynomial.MvpolyPolyMatrix150
import Proofs.WittVector.WittMvpolyRingHom33
import Proofs.WittVector.WittMvpolySubmoduleLe21
import Proofs.WittVector.WittMvpolySubmoduleEq45
import Proofs.General.AuxLemmas1324
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq20
import Proofs.General.AuxLemmas1341
import Proofs.WittVector.WittMvpolyAlgHomEq8
import Proofs.MvPolynomial.MvpolyLogFinsetLe8
import Proofs.MvPolynomial.MvpolyPrimeFinset11
import Proofs.General.AuxLeLemmas140
import Proofs.MvPolynomial.MvpolyLog
import Proofs.MvPolynomial.MvpolyLogFinsetNeZero3
import Proofs.Computability.LogComputable4
import Proofs.MvPolynomial.MvpolyPolyExpLe
import Proofs.Computability.ExpComputableProd2

namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191

theorem aux_lem_12762 : auxDef_11508 auxDef_325 auxDef_6390 :=
  aux_lem_24745 aux_lem_11765 aux_lem_31352
      aux_lem_12877 aux_lem_20971
    aux_lem_21492 aux_lem_33485 aux_lem_10246 aux_lem_26634
    aux_lem_27434 aux_lem_4355 aux_lem_26716

theorem aux_lem_13050 {B : ℕ → ℕ} (hB : cardDef_25 B) : auxDef_372 (auxDef_3812 (auxDef_10364
    B)) :=
  aux_lem_13703 hB aux_lem_12762 aux_lem_10289 aux_lem_31936
    aux_lem_24744

theorem of_computable_lem_42 {B : ℕ → ℕ} (hB : cardDef_25 B) (aux_sym_519 : Computable B) : computableDef_11 :=
  of_computable_lem_50 hB aux_sym_519 aux_lem_25112 aux_lem_12762 aux_lem_10289
    aux_lem_31936 aux_lem_24744

theorem aux_lem_7950 : auxDef_372 (auxDef_3812 (auxDef_10364 auxDef_9532)) :=
  aux_lem_13050 aux_lem_18504

theorem aux_lem_7132 : computableDef_11 :=
  of_computable_lem_42 aux_lem_18504 computable_lem_538.to_comp

theorem aux_lem_9067 : auxDef_7116 := aux_lem_5596 aux_lem_7950

end aux_sym_4781.AuxNs6450
