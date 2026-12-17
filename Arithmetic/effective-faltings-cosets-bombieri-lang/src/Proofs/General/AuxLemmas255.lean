import Proofs.General.AuxLemmas459
import Proofs.General.AuxLemmas624
import Proofs.General.AuxLemmas652
import Proofs.General.AuxLemmas244
import Proofs.General.AuxLemmas522
import Proofs.MvPolynomial.MvpolyNnreal2
import Proofs.General.Nnreal2
import Proofs.MvPolynomial.MvpolyLogNnrealLe2
import Proofs.MvPolynomial.MvpolyPrimeFinsetEq5
import Proofs.General.AuxLemmas618
import Proofs.General.AuxLemmas627
import Proofs.General.ExpLe

namespace aux_sym_5167
open E

open aux_sym_10514 in
theorem E.aux_lem_27330 : auxDef_4576 :=
  AuxNs5223.aux_lem_9968 aux_sym_173 aux_lem_8818 aux_lem_2402 aux_decl_363 (aux_lem_1944 aux_sym_7589) aux_lem_10575 aux_lem_5042 (aux_lem_31437 aux_lem_2402 aux_sym_7589 aux_lem_32573 aux_lem_1880 aux_lem_16457 aux_lem_26961 aux_lem_18418) aux_sym_6475 aux_lem_2712 aux_sym_7589
    AuxNs5223.aux_lem_2356 AuxNs5223.aux_lem_29615 AuxNs5223.aux_lem_13787

theorem aux_lem_1948 : cardDef_25 aux_sym_9577 :=
  aux_lem_9336 aux_sym_5792.aux_lem_19489 AuxStruct286.aux_lem_897 AuxNs3967.aux_lem_6545 E.aux_lem_27330 AuxNs5223.aux_sym_5556

theorem aux_lem_23775 (d n : ℕ) : aux_sym_4157.aux_sym_6738 d (1 / (n + 1)) (aux_sym_2105 d n) :=
  aux_lem_11868 aux_lem_1948 aux_lem_2367 F.aux_lem_26390 A.aux_lem_28115 AuxNs306.aux_lem_12198 d n

theorem aux_lem_23341 (n : ℕ) : aux_sym_4157.NaturalInequalityAtInternal (1 / (n + 1)) (AuxNs187 n) := AuxNs377.aux_lem_19779 n _ (aux_lem_23775 1 n)

theorem aux_lem_11609 : aux_sym_4157.auxDef_5742 := aux_lem_18851 aux_lem_23775
theorem aux_lem_10999 : aux_sym_4157.auxDef_7864 := aux_lem_2507 aux_lem_23341

theorem E.aux_lem_25360 : aux_sym_4157.computableDef_123 ∧ aux_sym_4157.computableDef_115 ∧ aux_sym_4157.computableDef_129 :=
  AuxNs377.aux_lem_19676 aux_sym_5792.aux_lem_19489 AuxStruct286.aux_lem_897 AuxNs3967.aux_lem_6545 E.aux_lem_27330 AuxNs5223.aux_sym_5556
    aux_lem_2367 F.aux_lem_26390 A.aux_lem_28115 AuxNs306.aux_lem_12198 aux_sym_5792.aux_lem_32065

theorem aux_lem_26571 : aux_sym_4157.computableDef_123 := E.aux_lem_25360.1
theorem aux_lem_7511 : aux_sym_4157.computableDef_115 := E.aux_lem_25360.2.1
theorem aux_lem_7621 : aux_sym_4157.computableDef_129 := E.aux_lem_25360.2.2

end aux_sym_5167
