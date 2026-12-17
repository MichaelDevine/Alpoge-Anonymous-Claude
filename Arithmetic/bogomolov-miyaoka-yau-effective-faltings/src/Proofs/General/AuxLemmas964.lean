import Proofs.General.AuxLemmas825
import Proofs.NumberField.NumberFieldPlaceLogLe2
import Proofs.General.AuxLemmas736
import Proofs.Computability.ComputableEq2

namespace aux_sym_5167.aux_sym_7962
open V.aux_sym_7037 AuxNs3697.AuxNs84

theorem pairHeightDiagonal : PairHeightDiagonal2 := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[23] G = f (f (f (f^[20] G))) := fun _ _ => rfl
  have h := Cone.aux_lem_10134.aux_sym_1727.aux_sym_1727
  rw [PairHeightDiagonal2, nestedBound_2, three]
  exact ⟨aux_sym_1529 _ (aux_sym_1529 _ (aux_sym_1529 _ Cone.computable_lem_96)),
    aux_lem_29115 aux_sym_279.aux_lem_16388 aux_sym_9318 ⟨h, h.aux_sym_1554 (i := 1) (by norm_num)⟩
      (AuxNs3697.aux_sym_9103 _ Cone.aux_lem_10134 (Cone.aux_lem_29980 _ fun _ => le_rfl))⟩

theorem aux_lem_21891 : auxDef_14086 := (aux_lem_32311 aux_sym_279.aux_lem_16388 pairHeightDiagonal.2).1

theorem aux_lem_33226 : auxDef_6459 := (aux_lem_32311 aux_sym_279.aux_lem_16388 pairHeightDiagonal.2).2

end aux_sym_5167.aux_sym_7962
