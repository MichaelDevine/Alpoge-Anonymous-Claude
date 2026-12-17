module
public import Proofs.General.AuxLemmas1131
public import Proofs.Prime.PrimeFinsetCardLe2
public import Proofs.Prime.PrimeFinsetFinsuppEq4
public import Proofs.Finset.FinsetCardLe12
public import Proofs.Finset.FinsetProd5
public import Proofs.General.AuxLemmas1184
public import Proofs.Prime.PrimeCoprimeFinset4
public import Proofs.Finset.FinsetSumLe23
public import Proofs.General.AuxLeLemmas94
public import Proofs.Prime.PrimeSqrtFinsetLe2
public import Proofs.Prime.PrimeFinset3
public import Proofs.Prime.PrimeSqrtFinsetLe
public import Proofs.General.CardLe9
public import Proofs.General.AuxLemmas1168
public import Proofs.Finset.FinsetCardSumIff2
public import Proofs.General.AuxIffLemmas
public import Proofs.Prime.PrimeIff
public import Proofs.General.AuxLeLemmas103
public import Proofs.General.AuxLemmas1136
public import Proofs.Finset.FinsetCardSumLe11
public import Proofs.Finset.FinsetCardSumLe14
public import Proofs.Finset.FinsetSumLe24
public import Proofs.Topology.TendstoNhdsFilter18
public import Proofs.Computability.ComputableFinsetSum10

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

theorem aux_lem_5551 {c : ℕ → ℕ → ℕ} (hc : finsetProdDef_30 c) :
    tendstoNhdsFilterDef_6 c :=
  aux_lem_33165 hc aux_lem_24807 aux_lem_1671 aux_lem_21339
    aux_lem_5053 aux_lem_13203 aux_lem_21586 aux_lem_2767 aux_lem_24842 aux_lem_4169
    aux_lem_17090 aux_lem_21526 aux_lem_9429 aux_lem_2759 aux_lem_5665
    aux_lem_18565 aux_lem_3126 aux_lem_2462 aux_lem_5050 aux_lem_12624 aux_lem_27605
    aux_lem_14697 aux_lem_5711

theorem computable_lem_203 {c : ℕ → ℕ → ℕ} (hc : Computable₂ c) :
    Computable₂ (finsetSumDef_64 c) :=
  aux_lem_12965 c hc

end aux_sym_5167.AuxNs3164.AuxNs3439
