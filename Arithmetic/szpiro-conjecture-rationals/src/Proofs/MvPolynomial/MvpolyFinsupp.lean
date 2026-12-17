import Proofs.MvPolynomial.MvpolyDetLinearMap2
import Proofs.MvPolynomial.MvpolyEnnrealNnreal
import Proofs.WittVector.WittMvpolyMatrix24

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444

theorem aux_lem_23797 : auxDef_13142 := by
  intro hc l
  have hpc : E.AuxNs306.primeDef_40 (E.AuxNs306.aux_sym_10311 + 2) (E.AuxNs306.auxDef_1065 l) l :=
    E.AuxNs306.aux_sym_8188.aux_lem_26480 _ _ _ (E.AuxNs306.aux_sym_8188.aux_lem_5853 2 3 _ _ _ (E.AuxNs306.aux_sym_8188.aux_decl_530 2 4 E.AuxNs306.aux_sym_10347 E.AuxNs306.aux_sym_6769
      (by norm_num [E.AuxNs306.aux_sym_10347]) (by norm_num [E.AuxNs306.aux_sym_10347, E.AuxNs306.aux_sym_6769]) l))
  refine hc (E.AuxNs306.aux_sym_10311 + 2) (E.AuxNs306.auxDef_1065 l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end aux_sym_5167.aux_sym_9444
