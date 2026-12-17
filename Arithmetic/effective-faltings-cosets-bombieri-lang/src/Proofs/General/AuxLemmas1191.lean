import Proofs.Computability.Computable87
import Proofs.Prime.CoprimeLe
import Proofs.Prime.PrimeFinsetFinsuppEq
import Proofs.Polynomial.PolyComputable
import Proofs.General.AuxLemmas1096
import Proofs.Finset.FinsetCardLe10
import Proofs.Weierstrass.WeierstrassMatrixTendstoEq
import Proofs.Norm.NormLogLe
import Proofs.Weierstrass.WeierstrassDetPrimeEq
import Proofs.MvPolynomial.MvpolyMatrixDet162
import Proofs.Weierstrass.WeierstrassFinrankLinearMapLt
import Proofs.Computability.Computable105
import Proofs.General.LogLe22
import Proofs.Weierstrass.WeierstrassPrimeFinset
import Proofs.Weierstrass.WeierstrassTendstoNhdsLe
import Proofs.General.AuxLeLemmas119
import Proofs.Prime.PrimeCoprimeLogEq2
import Proofs.Weierstrass.WeierstrassMatrixExp
import Proofs.Weierstrass.WeierstrassPrimeCoprimeLe
import Proofs.Weierstrass.WeierstrassPolyMatrixEq2
import Proofs.General.AuxEqLemmas29
import Proofs.Weierstrass.WeierstrassPrimeFinset2

namespace aux_sym_5167.AuxNs2305.AuxNs2094

open aux_sym_4157 AuxNs3019

theorem aux_lem_7654 {K : ℕ} (hK : NaturalInequalityAtInternal (1 / (((49 : ℕ) : ℝ) + 1)) K) : auxDef_2696 (1 / 50) K := by
  have aux_sym_3753 : (1 : ℝ) ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · have := hK 1 1 2 one_pos one_pos (by simp) rfl
      norm_num at this
    · exact_mod_cast h
  rw [show (1 : ℝ) / (((49 : ℕ) : ℝ) + 1) = 1 / 50 by norm_num] at hK
  exact aux_lem_9874 _ _ (by norm_num) (by norm_num) aux_sym_3753 (aux_lem_25427 _ _ hK)

theorem aux_lem_20077 : auxDef_2696 (1 / 50) (AuxNs2861.integerConstant_2 49) :=
  aux_lem_7654 (AuxNs2861.aux_lem_6070 49)

theorem aux_lem_25676 :
    auxDef_10544 (1 / (auxDef_10609 : ℝ)) (auxDef_12786 (AuxNs2861.integerConstant_2 49)) :=
  aux_lem_10171 _ aux_lem_32533.2.1
    (aux_lem_28886 aux_lem_33243 aux_lem_19079 aux_lem_1552)
    aux_lem_18506.2.1 aux_lem_18506.2.2 (aux_lem_20631 _ aux_lem_20077)

theorem aux_lem_32438 : auxDef_8933 (auxDef_9936 (AuxNs2861.integerConstant_2 49)) :=
  aux_sym_5922 aux_lem_33243 aux_lem_12487 aux_lem_19079
    aux_lem_1552 aux_lem_20631 aux_lem_10171 aux_lem_26804
    aux_lem_14617 aux_lem_27606 _ aux_lem_20077

theorem aux_lem_1151 : logDef_95 (auxDef_647 (AuxNs2861.integerConstant_2 49)) :=
  aux_sym_3371 _ aux_lem_32438

theorem aux_lem_14853 : weierstrassLogDef (auxDef_6442 (AuxNs2861.integerConstant_2 49)) :=
  aux_lem_22377 _ aux_lem_32438
    (aux_lem_23578 aux_sym_1092 aux_lem_4849) aux_lem_32533
    aux_lem_32404

theorem aux_lem_46 : auxDef_555 (auxDef_7240 (AuxNs2861.integerConstant_2 49)) :=
  aux_lem_12970 aux_lem_33243 aux_lem_12487 aux_lem_19079
    aux_lem_1552 aux_lem_20631 aux_lem_26804
    aux_lem_21606 aux_lem_10366 _ aux_lem_20077

theorem aux_lem_33021 : finsetCardDef_10 (auxDef_3712 (AuxNs2861.integerConstant_2 49)) :=
  aux_lem_11840 aux_lem_33243 aux_lem_12487 aux_lem_19079
    aux_lem_1552 aux_lem_20631 aux_lem_26804
    aux_lem_21606 aux_lem_10366 aux_sym_4712 _ aux_lem_20077

theorem aux_lem_24695 :
    finrankFinsetCardDef_3 (auxDef_13892 (AuxNs2861.integerConstant_2 49) (AuxNs482.auxDef_1773 AuxNs2861.auxDef_9218)) :=
  aux_lem_26235 aux_lem_33243 aux_lem_12487 aux_lem_19079
    aux_lem_1552 aux_lem_20631 aux_lem_10171 aux_lem_26804
    aux_lem_14617 aux_lem_27606 aux_lem_21606
    aux_lem_10366 aux_sym_4712 aux_lem_14584 _ _ aux_lem_20077
    (AuxNs482.aux_lem_17103 AuxNs2861.aux_lem_12522)

end aux_sym_5167.AuxNs2305.AuxNs2094
