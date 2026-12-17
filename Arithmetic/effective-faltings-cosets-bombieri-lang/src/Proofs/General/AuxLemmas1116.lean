module
public import Proofs.Computability.ComputableFinsetCard
public import Proofs.General.AuxLemmas1171

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019

theorem aux_lem_24023 {K : ℕ → ℕ} (hK : auxDef_4824 K) : NaturalInequalityAtInternal 1 (K 0) := by
  simpa using hK 0

theorem aux_lem_9092 {K : ℕ → ℕ} (hK : auxDef_4824 K)
    (h₁ : auxDef_2357) (h₂ : logDef_68) (h₃ : AuxNs5231) :
    logDef_11 (auxDef_4248 (K 0)) :=
  h₃ h₁ h₂ (K 0) (aux_lem_7436 one_pos (aux_lem_24023 hK))

theorem aux_lem_7200 {K : ℕ → ℕ} (hK : auxDef_4824 K)
    (h₁ : auxDef_2357) (h₂ : AuxNs1600) :
    auxDef_1144 (auxDef_9675 (K 0)) :=
  h₂ h₁ (K 0) (aux_lem_13199 one_pos (aux_lem_24023 hK))

theorem aux_lem_25587 {K : ℕ → ℕ} (hK : auxDef_4824 K)
    (h₁ : auxDef_7384) (h₂ : finsetCardSumDef_3) (h₃ : AuxNs3327)
    (h₄ : AuxNs656) (h₅ : AuxNs1646) :
    finsetCardProdDef_3 (finsetSumDef_84 K) :=
  h₅ K (h₄ h₁ h₂ h₃ K fun k _ => aux_lem_27627 (by positivity) (hK (k - 1)))

end aux_sym_5167.AuxNs3164.AuxNs3439
