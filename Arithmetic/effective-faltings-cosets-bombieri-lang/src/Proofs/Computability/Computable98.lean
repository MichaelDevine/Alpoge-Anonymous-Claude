module
public import Proofs.General.AuxLemmas1148
public import Proofs.Prime.PrimeFinsetFinsuppEq5
public import Proofs.General.AuxEqLemmas31
public import Proofs.Finset.LogFinsetCardLe15
public import Proofs.Finset.FinsetLe7
public import Proofs.General.LogLe21
public import Proofs.General.AuxLemmas1109
public import Proofs.Computability.Computable86

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019 aux_sym_5167.AuxNs3164

theorem aux_lem_22492 {K : ℕ → ℕ} (hK : auxDef_4824 K) :
    auxDef_9726 (auxDef_12560 K) :=
  aux_lem_8418 hK aux_lem_2288 (aux_lem_3269 aux_lem_32768) aux_lem_3553
    aux_lem_28732

theorem aux_lem_13389 {K : ℕ → ℕ} (hK : auxDef_4824 K) :
    auxDef_3774 (auxDef_13259 K) :=
  aux_lem_18819 hK aux_lem_12361

theorem computable_lem_315 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (auxDef_12560 K) :=
  aux_lem_32121 K hK

end aux_sym_5167.AuxNs3164.AuxNs3439
