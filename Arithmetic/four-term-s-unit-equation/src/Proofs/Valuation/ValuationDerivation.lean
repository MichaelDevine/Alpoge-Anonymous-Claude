import Proofs.Valuation.ValuationDerivationPoly10

namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564

def aux_sym_5257 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F)
    (u : Fin 4 → F) (k : Fin 4) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧ auxDef_4460 D w δ q (u ∘ σ) E ∧ aux_sym_344 w (u ∘ σ) E = aux_sym_5734 D w δ u

def auxDef_11994 : Prop := Loc → Val fun D u w δ q => w (u 0) < aux_sym_4 w u → w (u 1) < aux_sym_4 w u → aux_sym_5257 D w δ q u 0 →
  (pp D w u 0 1 * pp D w u 1 3) ^ 7 = aux_sym_5734 D w δ u
def auxDef_12583 : Prop := Loc → Val fun D u w δ q => aux_sym_6 D w u < aux_sym_2 D w u → w (u 0) = aux_sym_4 w u → aux_sym_5257 D w δ q u 0 →
  aux_sym_5257 D w δ q u 1
def auxDef_13108 : Prop := Loc → Val fun D u w δ q => ¬ auxDef_5698 D w u → aux_sym_5257 D w δ q u 0 → aux_sym_5257 D w δ q u 1 →
  ¬ aux_sym_5257 D w δ q u 2 → ¬ aux_sym_5257 D w δ q u 3 → w (u 0) = aux_sym_4 w u ∧ w (u 1) = aux_sym_4 w u ∧
    (w (u 2) = aux_sym_4 w u → w (u 3) = aux_sym_4 w u → w (aux_sym_165 D (u 0 / u 1)) < w (aux_sym_165 D (u 0 / u 3)))
def auxDef_4473 : Prop := aux_sym_8690 fun D u => ∀ w, aux_sym_6 D w u < aux_sym_2 D w u → w (u 0 + u 1) < aux_sym_4 w u ∧
  ((∀ i, w (u i) = aux_sym_4 w u) → w (aux_sym_165 D (u 0 / u 1)) < w (aux_sym_165 D (u 0 / u 3)))
def auxDef_1244 : Prop := auxDef_11994 → auxDef_12583 → auxDef_13108 → auxDef_4473 → auxDef_2918

end aux_sym_5167.aux_sym_6426
