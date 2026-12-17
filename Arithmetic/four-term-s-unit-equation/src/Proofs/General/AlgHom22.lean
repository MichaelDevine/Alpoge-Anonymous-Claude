import Proofs.Valuation.ValuationDerivationAlgHom4

noncomputable section
namespace aux_sym_5167.AuxNs1603
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426

def auxDef_5512 : Prop := auxDef_8836 fun {_ _} _ _ _ {D} u {_} C => (∃ x, ¬ auxDef_5698 D (C.S x).aux_sym_6643 u) →
  (∀ x d m i, (C.S x).w d (u m) < aux_sym_4 ((C.S x).w d) u → i ≠ m → (C.S x).w d (u i) = aux_sym_4 ((C.S x).w d) u) ∧
  ∃ L, L ≠ 0 ∧ aux_sym_9748 L = 0 ∧ ∀ x, (∀ i, (C.S x).aux_sym_6643 (u i) = aux_sym_4 (C.S x).aux_sym_6643 u) →
    (∀ i j, i ≠ j → (C.S x).aux_sym_6643 (aux_sym_165 D (u i / u j)) = L) ∧ (C.S x).aux_sym_6643 (aux_sym_9676 D u) ≤ (C.S x).aux_sym_6643 2 * L ∧
    ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
      (C.S x).aux_sym_6643 (aux_sym_198 D ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < L ^ 2
def algHomDef_88 : Prop := aux_sym_8690 fun {K F} _ _ _ D u => AuxNs699 K F → auxDef_14074 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ k : K,
  ∃ T₀ : Set F, T₀.Finite ∧
  ∀ B T (C : AuxNs2334 D B T) L Θ, aux_sym_3174 D u ⊆ B → (∀ δ q, finsetDef_2 D δ u ⊆ T δ q ∧ T₀ ⊆ T δ q) →
    (∀ x, auxDef_8484 u (C.S x) L Θ ∧ aux_decl_789 u (C.S x) L Θ) →
    (∃ x d v, valuationDef_6 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v ∧ v (u 0) < aux_sym_4 v u ∧
      (v (u 2) = v (u 3) → v (aux_sym_165 D (u 2 / u 3) - algebraMap K F k) < 1)) →
    (∀ x d v, valuationDef_6 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v → ∀ i, aux_sym_61 v u i = 0 ∨ aux_sym_61 v u i = 8) ∨
      ∀ x, auxDef_7717 u (C.S x) Θ ∧ ∀ d, (∃ e', C.Edge ⟨x, d⟩ e') ∨ auxDef_657 u (C.S x) Θ d
def auxDef_1482 : Prop := AuxNs1678 → auxDef_3171 → auxDef_5512
def auxDef_9141 : Prop := auxDef_13461 → algHomDef_88

end aux_sym_5167.AuxNs1603
