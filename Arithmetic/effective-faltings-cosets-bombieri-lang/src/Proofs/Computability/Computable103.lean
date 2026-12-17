module
public import Proofs.General.AuxLemmas1185
public import Proofs.General.AuxLemmas1188
public import Proofs.General.AuxLemmas1106
public import Proofs.Prime.CoprimeLe3
public import Proofs.General.AuxEqLemmas24
public import Proofs.Finset.FinsetSum23
public import Proofs.Prime.PrimeFinset2
public import Proofs.Finset.FinsetSumProdLe3
public import Proofs.General.AuxLemmas1150
public import Proofs.Computability.Computable102

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019

theorem aux_lem_17170 {K : ℕ → ℕ} {κ C : ℕ} (hK : auxDef_4824 K)
    (hN : finsetSumProdDef_9 4 κ C) : auxDef_2490 (auxDef_3678 (K 0) κ C) :=
  aux_lem_1108 aux_lem_31710 aux_lem_32549 aux_lem_24801
    aux_lem_26050 aux_lem_28501 aux_lem_9948 aux_lem_14392 hK hN

theorem aux_lem_20348 {K : ℕ → ℕ} {κ C : ℕ} (hK : auxDef_4824 K)
    (hN : finsetSumProdDef_9 4 κ C) : aux_sym_5167.AuxNs3164.auxDef_9377 :=
  ⟨_, aux_lem_17170 hK hN⟩

theorem computable_lem_438 :
    Computable fun p : ℕ × ℕ × ℕ => auxDef_3678 p.1 p.2.1 p.2.2 :=
  aux_lem_33460

end aux_sym_5167.AuxNs3164.AuxNs3439
