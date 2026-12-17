module
public import Proofs.Polynomial.PolyPrimeComputable

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019 aux_sym_5167.AuxNs3164

variable {T : ℕ → ℕ → ℕ}

theorem aux_lem_18174 (hT : auxDef_10262 T) (h : AuxNs2611) :
    polyCoeffEvalDef (auxDef_3431 T) :=
  h T hT

theorem aux_lem_28896 (hT : auxDef_10262 T) (h₁ : AuxNs2611)
    (h₂ : AuxNs906) (h₃ : AuxNs2940) :
    finsetProdDef_30 (auxDef_12883 T) :=
  h₃ h₂ _ (h₁ T hT)

theorem aux_lem_26357 (hT : auxDef_10262 T) (h₁ : AuxNs2611)
    (h₂ : AuxNs906) (h₃ : AuxNs2940) (h₄ : AuxNs5394)
    (h₅ : AuxNs5331) (h₆ : AuxNs4153) :
    finsetProdDef_8 (auxDef_8269 T) :=
  h₆ h₄ h₅ _ (aux_lem_28896 hT h₁ h₂ h₃)

theorem aux_lem_10523 (hT : auxDef_10262 T) (h₁ : AuxNs2611) (h₂ : AuxNs546)
    (h₃ : AuxNs1407) (h₄ : AuxNs1461) : polyPrimeFinsetDef_11 (auxDef_8716 T) :=
  h₄ h₂ h₃ _ (h₁ T hT)

end aux_sym_5167.AuxNs3164.AuxNs3439
