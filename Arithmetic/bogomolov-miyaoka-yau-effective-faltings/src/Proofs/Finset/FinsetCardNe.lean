module

public import Proofs.Finset.FinsetCardOptionDefs2
public import Proofs.Finset.FinsetCardSumLe7
import Proofs.Finset.FinsetCardOptionEq5
import Proofs.Finset.FinsetCardSum18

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

theorem ne_of_card_lem_5 {𝓛 : aux_sym_4874} {x c : ℕ} (hψ : 𝓛.aux_decl_714) (hn : 𝓛.cardDef_81 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (aux_sym_10106 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.aux_sym_2428 + 1) + (c + 1) * (card 𝓛.aux_sym_4462 + 1)) * 𝓛.T ^ 5 ≤ x)
    (h_step_21241 : x ≤ 2 ^ 𝓛.T) : @aux_sym_4497 Val.aux_sym_209 _ _ _ (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : AuxNs405 𝓛 x)
      (y : zmodDef 𝓛.T → Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.aux_sym_2428 ⊕ 𝓛.aux_sym_4462 × Fin 𝓛.b ⊕ Fin 𝓛.aux_sym_9152 → F) =>
      aux_sym_294 (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.aux_sym_8509 fun g k => y g (.inl k)).aux_sym_6388 c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.aux_sym_8509 fun g k => y g (.inl k)).aux_sym_110 (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          aux_sym_294 ((P.aux_sym_8509 fun g k => y g (.inl k)).aux_sym_935 (g, .inr (.inl (r, false))) ≠ none)) :=
  ne_of_card_lem_4 hψ hn hb h5 aux_sym_10106 h7 h_step_21241

theorem card_lem_134 [V : Val] {𝓛 : aux_sym_4874} {x c s α : ℕ} (hψ : 𝓛.aux_decl_714) (hn : 𝓛.cardDef_81 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
    (h5 : 10 ^ 8 ≤ 𝓛.T) (aux_sym_10106 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.aux_sym_2428 + 1) + (c + 1) * (card 𝓛.aux_sym_4462 + 1)) * 𝓛.T ^ 5 ≤ x) (h_step_21241 : x ≤ 2 ^ 𝓛.T)
    (aux_sym_8115 : Fin (𝓛.H + 1) → (zmodDef 𝓛.T → 𝓛.aux_sym_8690 ⊕ Bool × 𝓛.aux_sym_6941 → F) → aux_sym_7418) (hB : ∀ c, auxDef_2463 s α (aux_sym_8115 c)) :
    aux_sym_4497 (20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
             10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.aux_sym_4462 + (𝓛.l + 2) * card 𝓛.auxDef_12035))
      (3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * α) fun (P : AuxNs405 𝓛 x) (y : zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) =>
      P.aux_sym_198 (fun a => 𝓛.auxDef_5156 y (a.1, .inr a.2)) (fun c z a b => aux_sym_8115 c (aux_decl_351 z a b)) (𝓛.aux_sym_8482 0 y) (𝓛.aux_sym_8482 1 y) := by
  have aux_sym_6388 : AuxNs2139.auxDef_9976 𝓛 x (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) :=
    @aux_sym_4497.mono Val.aux_sym_209 _ _ _ _ _ _ _ _ _ (ne_of_card_lem_5 hψ hn hb h5 aux_sym_10106 h7 h_step_21241) le_rfl le_rfl fun P y =>
      aux_eq_lem_4920 (and_congr_right' (AuxNs2139.aux_iff_lem_1025 (y := fun g k => y g (.inr k))).symm)
  exact (AuxNs2139.card_lem_154 aux_sym_6388 hn hb hB).mono (AuxNs2139.aux_lem_23 h5 aux_sym_10106 h7) (AuxNs2139.aux_le_lem_7449 h5 h7) fun _ _ => rfl

end
end aux_sym_4249.AuxNs385
