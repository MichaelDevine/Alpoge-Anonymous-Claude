module
public import Proofs.General.AuxLemmas1090
public import Proofs.Finset.FinsetProd4
public import Proofs.Polynomial.PolyAlgHomZmod
public import Proofs.ZMod.ZmodPrimeEq
public import Proofs.ZMod.ZmodPrimeNeZero2
public import Proofs.General.AuxLemmas1127
public import Proofs.Prime.PrimeMod8
public import Proofs.Prime.PrimeLt2
public import Proofs.Finset.FinsetMem
public import Proofs.Prime.PrimeFinsetSumLe
public import Proofs.General.SqrtEq
public import Proofs.Finset.FinsetProdEq4
public import Proofs.Finset.LogSqrtFinset
public import Proofs.Prime.PrimeLogSqrtEq
public import Proofs.Computability.Computable99

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019 aux_sym_5167.AuxNs3164

theorem computable_lem_46 {K : ℕ → ℕ} (hK : auxDef_4824 K) :
    primeLogDef_3 10 (auxDef_4102 (K 63)) ∧ Computable auxDef_4102 :=
  ⟨aux_lem_20758 hK aux_lem_15405 aux_lem_12188 aux_lem_24759
      aux_lem_25592
      (aux_lem_5685 (aux_lem_5451 aux_lem_6605 aux_lem_30638)
        (aux_lem_32376 aux_lem_16208))
      aux_lem_6901 aux_lem_29627 aux_lem_6287,
    aux_lem_13017⟩

end aux_sym_5167.AuxNs3164.AuxNs3439
