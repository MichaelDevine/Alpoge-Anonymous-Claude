module

public import Proofs.Finset.FinsetCardOptionLe3
public import Proofs.Matrix.MatrixExpFinsetLe
import Proofs.Finset.LogFinsetCardIff2
import Proofs.Finset.FinsetCardList
import Proofs.Finset.FinsetCardSum34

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
attribute [local instance] Val.aux_sym_209

theorem card_option_le_lem_11 : ∃ c, ∀ (J aux_sym_5781 Kv : Type) [Fintype J] [Fintype aux_sym_5781] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option aux_sym_5781 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : aux_sym_5781 → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      aux_sym_5976 (c * q ^ 2 * card J * (card aux_sym_5781 + card Kv + 1)) fun x : Bool × J × Option aux_sym_5781 ⊕ J ⊕ Bool × J × Kv → F =>
        aux_sym_294 ((∀ a, x (.inr (.inl a)) = aux_sym_294 (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = aux_sym_864 (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := card_option_le_lem_10

theorem log_card_le_lem_11 : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (zmodDef T × Fin B × Fin π → Fin b → F) → zmodDef T × Fin B × Fin π → zmodDef T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | aux_sym_8261 (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, aux_sym_8261 (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → aux_sym_8261 (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv], ∃ Θ : (zmodDef T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → aux_sym_7418,
        AuxNs5964 (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : zmodDef T × Fin B × Fin π | aux_sym_8261 (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : zmodDef T × Fin B × Fin π, aux_sym_8261 (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = aux_sym_294 (∀ g p v, x g (.inr (.inr p, v)) = aux_sym_864 (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) :=
  let ⟨_, h⟩ := card_option_le_lem_11
  aux_sym_9762.log_card_le_lem_9 h

theorem card_eq_lem_170 {T' l T : ℕ} (ε : zmodDef T' × zmodDef l ≃+ zmodDef T) (Q : Type) [Fintype Q] (S : zmodDef l → Prop) :
    auxDef_2463 (1000 * (l + 1) * 2 ^ l * card Q) T fun x : zmodDef T → zmodDef l × Q ⊕ Q × {j // S j} → F =>
      aux_sym_294 (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := card_eq_lem_139 ε Q S

end
end aux_sym_4249.AuxNs385
