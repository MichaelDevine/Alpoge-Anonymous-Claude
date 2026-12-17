import Proofs.Computability.Computable87
import Proofs.General.LogLe20
import Proofs.General.Exp3
import Proofs.Finset.FinsetCardProdLe2
import Proofs.Prime.PrimeLogFinsetLe9

namespace aux_sym_5167.AuxNs2305.AuxNs1165

open aux_sym_4157 AuxNs3019.AuxNs6292

theorem aux_lem_10679 {K : ℕ → ℕ} (hK : ∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) : logDef_90 K :=
  aux_lem_12852 aux_lem_18773 aux_lem_18876 aux_lem_8909 hK

theorem aux_lem_20636 : logDef_90 AuxNs2861.integerConstant_2 :=
  aux_lem_10679 AuxNs2861.aux_lem_6070

end aux_sym_5167.AuxNs2305.AuxNs1165
