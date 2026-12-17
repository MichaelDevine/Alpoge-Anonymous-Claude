import Proofs.General.AuxLemmas1179
import Proofs.Finset.ExpLogFinsetLe6
import Proofs.MvPolynomial.MvpolyMatrixPrimeLe
import Proofs.General.LogLe8
import Proofs.WittVector.WittMvpolySubmodule42
import Proofs.Prime.PrimeCoprimeLogLe
import Proofs.Finset.ExpLogFinsetLe2
import Proofs.MvPolynomial.MvpolySubmodulePrimeMem2
import Proofs.General.Log3
import Proofs.General.AuxLeLemmas12
import Proofs.WittVector.WittMvpolyAlgHomEq5
import Proofs.WittVector.WittMvpolyRingHom6
import Proofs.General.AuxLeLemmas35
import Proofs.MvPolynomial.MvpolySubmodulePrimeMem3
import Proofs.WittVector.WittMvpolyAlgHomEq4
import Proofs.MvPolynomial.MvpolyCoprimeLogEq
import Proofs.MvPolynomial.MvpolyMatrixFinsetLe
import Proofs.MvPolynomial.MvpolySubmodulePrimeEq4

namespace aux_sym_5167
open aux_sym_6479

theorem aux_sym_6479.aux_lem_26222 (j : ℕ) (hj : 2 ≤ j) : coprimeLogDef_4 j (aux_sym_8016 auxDef_10945 j) :=
  aux_lem_1070 aux_lem_31858 aux_decl_430 (aux_lem_16254 AuxNs2379.aux_lem_7104 aux_sym_9444.elim)
    (aux_lem_13077 aux_lem_27459 (aux_lem_32516 aux_lem_18237)
      (aux_lem_16590 aux_lem_15108 (aux_lem_15182 aux_lem_15108 (aux_lem_20188 aux_lem_4590 aux_lem_1440))))
    _ aux_lem_19994 j hj

theorem aux_lem_21180 : aux_sym_4157.auxDef_3913 := (aux_lem_33442 aux_lem_26222 aux_decl_644 aux_lem_14788 aux_lem_10264).1

theorem aux_lem_7530 : aux_sym_4157.coprimeLogDef_6 := (aux_lem_33442 aux_lem_26222 aux_decl_644 aux_lem_14788 aux_lem_10264).2

end aux_sym_5167
