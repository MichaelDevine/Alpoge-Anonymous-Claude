import Proofs.General.AuxLemmas1108
import Proofs.WittVector.WittMvpolyMatrix2
import Proofs.MvPolynomial.MvpolyAlgHomEq
import Proofs.MvPolynomial.MvpolyPrimeFinset4
import Proofs.MvPolynomial.MvpolySubmodulePrime
import Proofs.WittVector.WittMvpolySubmoduleMem6
import Proofs.WittVector.WittMvpolySubmodule14
import Proofs.MvPolynomial.MvpolySubmoduleLe3
import Proofs.General.AuxLeLemmas42
import Proofs.Computability.ComputableEq4
import Proofs.MvPolynomial.MvpolyEnnrealNnreal
import Proofs.WittVector.WittMvpolyMatrix24
import Proofs.MvPolynomial.MvpolySubmodulePrimeEq5

namespace aux_sym_5167.AuxNs477.AuxNs306

theorem aux_lem_19435 (q : ℕ) : auxDef_4770 q (auxDef_10092 q) (auxDef_9730 q) (auxDef_9187 q) :=
  aux_lem_5523 (aux_lem_32648 (aux_lem_15730 aux_lem_19734) aux_lem_33121) (aux_lem_4000 aux_lem_32269 aux_lem_22338)
    (fun q l => aux_sym_5167.E.AuxNs306.aux_sym_8188.aux_lem_5853 2 q _ _ l
      (aux_sym_5167.E.AuxNs306.aux_sym_8188.aux_decl_530 2 (q + 1) (auxDef_716 q) (auxDef_7654 q) (aux_lem_17149 q).1 (aux_lem_17149 q).2 l))
    (fun S N => aux_sym_5167.E.AuxNs306.aux_sym_8188.aux_lem_32418 S N) q

theorem computable_lem_370 (q : ℕ) : Computable (auxDef_9730 q) := (aux_lem_9320 q).1

theorem computable_lem_857 (q : ℕ) : Computable (auxDef_9187 q) := (aux_lem_9320 q).2

theorem computable_lem_707 :
    Computable (auxDef_9730 3) ∧ Computable (auxDef_9187 3) ∧ auxDef_4770 3 (auxDef_10092 3) (auxDef_9730 3) (auxDef_9187 3) :=
  ⟨computable_lem_370 3, computable_lem_857 3, aux_lem_19435 3⟩

end aux_sym_5167.AuxNs477.AuxNs306
