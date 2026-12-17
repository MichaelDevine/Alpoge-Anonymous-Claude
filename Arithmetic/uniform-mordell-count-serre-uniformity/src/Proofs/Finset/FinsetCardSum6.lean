module

public import Proofs.Scheme.SchemeNormFinsetDefs
public import Proofs.Finset.FinsetCardSumLe7

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev aux_sym_5109 (x w : ℕ) := Fin x × Fin w
def auxDef_1111 (v : Fin 4) (b : Bool) : Fin 4 := cond b (![2, 3, 3, 2] v) (![0, 0, 1, 1] v)

def sumProdDef_9 {x w : ℕ} (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ aux_sym_5109 x w ⊕ Bool × aux_sym_5109 (x + 1) w → F) → aux_sym_7418)
    (G : Bool → (Fin 4 × aux_sym_5109 x w → F) → aux_sym_7418) (X : Fin 4 × aux_sym_5109 x w → F) (s : optionDef_97) : aux_sym_7418 :=
  s.elim (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → aux_sym_5109 (x + 1) w → F,
    ∏ v, A c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (auxDef_1111 v p.1) p.2))) fun b => G b X

def aux_sym_5642 [Val] (D i : ℕ) (p : AuxNs841) (x w s : ℕ) : Prop :=
  ∃ (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ aux_sym_5109 x w ⊕ Bool × aux_sym_5109 (x + 1) w → F) → aux_sym_7418)
    (G : Bool → (Fin 4 × aux_sym_5109 x w → F) → aux_sym_7418), (∀ c v, aux_sym_5976 s (A c v)) ∧ (∀ b, aux_sym_5976 s (G b)) ∧
    (∀ c v y, AuxNs6840 i (i + 1) (A c v y) ∧ aux_sym_2804 D (A c v y) ≤ 2 ^ (2 * s)) ∧
    (∀ b y, aux_sym_2804 D (G b y) ≤ 2 ^ (2 * s)) ∧
    (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → (∀ k, y (.inl k) = y' (.inl k)) → c = c') ∧
    (∀ c v y, A c v y ≠ 0 → ∀ b j, (j.1.1 < c.1 ↔ b = true) → y (.inr (.inr (b, j))) = 0) ∧
    ∀ X, AuxNs2322 D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j)) (sumProdDef_9 A G X)

def auxDef_6937 (K x C C' β w : ℕ) : AuxNs841 := ⟨C * w / 32, (C + β) * x * w, C' * w / 32, K * w * aux_sym_6360 w⟩

def auxDef_6598 (x K C C' β n : ℕ) (φ : (Fin (8 * n + 8) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + β) * n : ℕ)) ∧ ∀ (V : Val) (D i w x' : ℕ), V.AuxNs346 i φ → (C + C' + β) * n ≤ D →
    n ∣ w → 48 * n ≤ w → x' ≤ x → aux_sym_5642 D i (auxDef_6937 K x C C' β w) x' w (K * w * aux_sym_6360 w)

end
end aux_sym_4249.AuxNs385
