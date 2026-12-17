module

public import Proofs.Finset.FinsetCardLe19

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
variable [Val]

def aux_sym_10362 {R : Type} (a : Bool ⊕ R → F) (s : optionDef_97) : Prop := ∀ c, a (.inl c) = aux_sym_294 (s = some c)
def aux_sym_6589 {R : Type} (a : Bool ⊕ R → F) : ℕ := wt fun c => a (.inl c)

def auxDef_251 (D i : ℕ) (p : AuxNs841) (x x' w s : ℕ) : Prop :=
  ∃ A : Bool → (((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × aux_sym_5109 x' w → F) → aux_sym_7418,
  (∀ b, aux_sym_5976 s (A b)) ∧ (∀ b y, AuxNs6840 i (i + 1) (A b y) ∧ aux_sym_2804 D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → (∀ j k, a j = 0 → θ (j, k) = 0) ∧ aux_sym_6589 a ≤ 1) ∧
  (∀ y : Bool × Bool × aux_sym_5109 x' w → F, AuxNs2322 D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, aux_sym_294 (aux_sym_10362 a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) ∧
  ∀ a, AuxNs200 (fun q : Bool × Bool × aux_sym_5109 x' w => q.2.1) (2 * (x' * w) + 4 * w - wt a * w + (2 * x + 2) * w * aux_sym_6589 a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

abbrev AuxStruct242 (x w : ℕ) := Bool × Σ c : Fin (x + 2), aux_sym_5109 c w
def sumProdDef_10 (D i : ℕ) (p : AuxNs841) (x w s : ℕ) : Prop :=
  ∃ A : Bool → ((((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕ (Bool ⊕ Fin (x + 1)) × Fin w) ⊕
    (aux_sym_5109 x w ⊕ AuxStruct242 x w) ⊕ Bool × aux_sym_5109 x w → F) → aux_sym_7418,
  (∀ b, aux_sym_5976 s (A b)) ∧ (∀ b y, AuxNs6840 i (i + 1) (A b y) ∧ aux_sym_2804 D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))) ∧
  (∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
    (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
    (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ aux_sym_6589 a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * aux_sym_6589 a) ∧
  (∀ (y : Bool → aux_sym_5109 x w → F) t, AuxNs2322 D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, aux_sym_294 (aux_sym_10362 a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))) ∧
  ∀ h a m, AuxNs200 (Sum.elim (fun q : Bool × (aux_sym_5109 x w ⊕ AuxStruct242 x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
      fun q : Bool × aux_sym_5109 x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))

end
end aux_sym_4249.AuxNs385
