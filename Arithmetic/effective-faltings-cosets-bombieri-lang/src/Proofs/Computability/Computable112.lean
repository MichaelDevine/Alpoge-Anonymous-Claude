module
public import Proofs.General.AuxLemmas1116
public import Proofs.Prime.PrimeFinsetProd2
public import Proofs.General.ExpLe3
public import Proofs.General.ExpLogLe11
public import Proofs.General.AuxNeZeroLemmas
public import Proofs.Finset.FinsetCardSumMem3
public import Proofs.General.AuxLeLemmas112
public import Proofs.Finset.FinsetCardSumLe13
public import Proofs.Finset.FinsetCardProdEq2
public import Proofs.Computability.Computable84
public import Proofs.Computability.ComputableFinsetSum11

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019

theorem aux_lem_5410 {K : ℕ → ℕ} (hK : auxDef_4824 K) :
    logDef_11 (auxDef_4248 (K 0)) :=
  aux_lem_9092 hK aux_lem_24161 aux_lem_22846
    aux_lem_21352

theorem aux_lem_26391 {K : ℕ → ℕ} (hK : auxDef_4824 K) :
    auxDef_1144 (auxDef_9675 (K 0)) :=
  aux_lem_7200 hK aux_lem_24161 aux_lem_29765

theorem aux_lem_10645 {K : ℕ → ℕ} (hK : auxDef_4824 K) :
    finsetCardProdDef_3 (finsetSumDef_84 K) :=
  aux_lem_25587 hK aux_lem_20788 aux_lem_9137 aux_lem_27951
    aux_lem_23395 aux_lem_8456

theorem computable_lem_353 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (auxDef_4248 (K 0)) ∧ Computable₂ (auxDef_9675 (K 0)) ∧
      Computable (finsetSumDef_84 K) := by
  obtain ⟨hF, hP⟩ := aux_lem_26965
  refine ⟨(hF.comp (Primrec.const (K 0)) Primrec.id).to_comp, ?_,
    aux_lem_32604.2 K hK⟩
  exact (hP.comp (Primrec.pair (Primrec.const (K 0)) Primrec.id)).to_comp

end aux_sym_5167.AuxNs3164.AuxNs3439
