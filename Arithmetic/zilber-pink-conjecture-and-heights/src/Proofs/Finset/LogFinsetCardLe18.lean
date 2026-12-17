module
public import Proofs.Finset.FinsetCardOptionLe7
public import Proofs.Finset.ExpFinsetCardLe5
import Proofs.Finset.LogFinsetCardIff5
import Proofs.Finset.FinsetCardList3
import Proofs.ZMod.ZmodFinsetCard25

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
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c₁, h⟩ := card_option_le_lem_10
  exact aux_sym_9762.log_card_le_lem_9 (c₁ := c₁) h

theorem card_eq_lem_170 {T' l T : ℕ} (ε : zmodDef T' × zmodDef l ≃+ zmodDef T) (Q : Type) [Fintype Q] (S : zmodDef l → Prop) :
    auxDef_2463 (1000 * (l + 1) * 2 ^ l * card Q) T fun x : zmodDef T → zmodDef l × Q ⊕ Q × {j // S j} → F =>
      aux_sym_294 (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  exact card_eq_lem_139 ε Q S

end
end aux_sym_4249.AuxNs385
