module
public import Proofs.General.AuxLemmas1180
public import Proofs.Prime.PrimeFinsetProdLe
public import Proofs.Finset.FinsetLt4
public import Proofs.Prime.PrimeFinsetFinsuppEq3
public import Proofs.Polynomial.PolyExpLogEq
public import Proofs.Polynomial.PolyFinsetCoeffLe4
public import Proofs.Polynomial.PolyFinsetEval
public import Proofs.Finset.FinsetProdEq5
public import Proofs.Polynomial.PolyFinsetCoeffLe2
public import Proofs.Polynomial.PolyPrimeEvalEq
public import Proofs.Computability.Computable96

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019 aux_sym_5167.AuxNs3164

variable {T : ℕ → ℕ → ℕ}

theorem aux_lem_17159 (hT : auxDef_10262 T) : polyCoeffEvalDef (auxDef_3431 T) :=
  aux_lem_18174 hT aux_lem_26942

theorem aux_lem_32357 (hT : auxDef_10262 T) :
    finsetProdDef_30 (auxDef_12883 T) :=
  aux_lem_28896 hT aux_lem_26942 aux_lem_32409 aux_lem_30334

theorem aux_lem_8205 (hT : auxDef_10262 T) :
    finsetProdDef_8 (auxDef_8269 T) :=
  aux_lem_26357 hT aux_lem_26942 aux_lem_32409 aux_lem_30334
    aux_lem_29965 aux_lem_10045 aux_lem_26751

theorem aux_lem_17039 (hT : auxDef_10262 T) : polyPrimeFinsetDef_11 (auxDef_8716 T) :=
  aux_lem_10523 hT aux_lem_26942 aux_lem_21217 aux_lem_25292 aux_lem_25728

theorem computable_lem_810 (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => auxDef_3431 T x.1 x.2.1 x.2.2) ∧
      Computable₂ (auxDef_12883 T) ∧ Computable₂ (auxDef_8269 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => auxDef_8716 T x.1 x.2.1 x.2.2) :=
  aux_lem_18555 T hT

end aux_sym_5167.AuxNs3164.AuxNs3439
