module

public import Proofs.ZMod.ZmodFinsetCard4
import Proofs.Finset.FinsetCardOption44
import Proofs.Finset.FinsetCardOption4
import Proofs.ZMod.ZmodFinsetCard2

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

open AuxNs429

def cardOptionSumDef_7 (P : AuxStruct66) (k σ₁ nR : ℕ) (aux_sym_9502 sz : Bool → ℕ) {X aux_sym_1456 : Type} [Fintype X] [Fintype aux_sym_1456] (E : (aux_sym_1456 → F) → aux_sym_7418)
    (f : (X → F) → aux_sym_7418) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (aux_sym_5829 : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → aux_sym_7418), AuxNs62 P k f aux_sym_5829 V ∧
    card R ≤ nR ∧ ∀ aux_sym_7269, ∃ aux_sym_3464 : ((R ⊕ X) ⊕ Fin (aux_sym_9502 aux_sym_7269) × aux_sym_1456 → F) → aux_sym_7418, auxDef_9346 (sz aux_sym_7269) aux_sym_3464 ∧ (∀ x, AuxNs5954 (aux_sym_3464 x)) ∧
      ∀ κ, aux_sym_7269 = true ∨ aux_sym_8606 σ₁ aux_sym_5829 κ → ∀ x,
        V κ x = ∑ w, aux_sym_3464 (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem card_lem_161 {P : AuxStruct66} {k σ₁ nR aux_sym_10039 G q₀ u l Λ : ℕ} {aux_sym_8227 : Bool → ℕ} {X aux_sym_5128 aux_sym_899 aux_sym_9112 : Type} [Fintype X] [Fintype aux_sym_5128]
    [Fintype aux_sym_899] [Fintype aux_sym_9112] (e : X ≃ aux_sym_5128 × zmodDef l) {E : (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l → F) → aux_sym_7418} {f : (X → F) → aux_sym_7418}
    (h : AuxNs55 P k σ₁ nR aux_sym_10039 G q₀ u aux_sym_8227 E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (aux_sym_8227 b * (u + card (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l)) + card X + 1) ≤ 2 ^ Λ) (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    cardOptionSumDef_7 P k σ₁ nR aux_sym_8227 (fun b => 2 * aux_sym_8227 b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (aux_sym_8227 b * card (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, aux_sym_3127, _, _, aux_sym_5829, V, h_step_35311, hR, h_step_7668, H⟩ := h
  have hX : card X = card (aux_sym_5128 × zmodDef l) := Fintype.card_congr e
  let ε : (X → F) ≃ (aux_sym_5128 → aux_sym_7815 l) := (e.arrowCongr (.refl F)).trans (Equiv.curry ..)
  refine ⟨R, ‹_›, aux_sym_5829, fun κ x => V κ (ε x), ?_, hR, fun aux_sym_7269 => ?_⟩
  · simpa [ε] using h_step_35311.aux_decl_377 ε
  have h1 := h1 aux_sym_7269
  rw [mul_add (aux_sym_8227 aux_sym_7269)] at h1
  have h_step_48459 : card aux_sym_5128 ≤ card X := by
    rw [hX, Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  obtain ⟨aux_sym_9065, h0⟩ := option_eq_zero_of_card_lem (A := aux_sym_5128) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨aux_sym_4323, h_step_51736⟩ := option_eq_zero_of_card_lem (A := aux_sym_3127) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨aux_sym_2767, tg, hF, -, h_step_1921⟩ := H aux_sym_7269 (Fin (aux_sym_8227 aux_sym_7269)) (Fin Λ) (Fin Λ) aux_sym_9065 aux_sym_4323 (aux_sym_8227 aux_sym_7269 * u) (q₀ + 3 * Λ) Λ h0 h_step_51736
    (by simp) (by simp) (by simp only [Fintype.card_fin]; omega) (by omega) h3
  have hΛ := FinsetCardNs6.card_le_lem_61 (aux_sym_5128 := aux_sym_5128) (aux_sym_2924 := Fin (aux_sym_8227 aux_sym_7269)) (aux_sym_899 := aux_sym_899) (aux_sym_9112 := aux_sym_9112) (l := l)
  have h_step_18200 := FinsetCardNs6.aux_sym_10171 e h0 h_step_51736 hF (hΛ.trans (by rw [Fintype.card_fin]; omega))
  rw [Fintype.card_fin, ← hX] at h_step_18200
  refine ⟨_, @aux_lem_18852 .aux_sym_209 _ _ _ _ h_step_18200 ?_, fun _ => AuxNs5954.aux_sym_294 _, fun κ hκ x => FinsetCardNs6.sum_prod_eq_of_option_lem (h_step_1921 κ hκ) (ε x)⟩
  simp only [mul_assoc]
  omega

theorem card_lem_119 [Val] {P : AuxStruct66} {k σ₁ nR T aux_sym_1473 x : ℕ} {aux_sym_9502 sz : Bool → ℕ} {X aux_sym_1456 Q : Type} [Fintype X] [Fintype aux_sym_1456]
    [Fintype Q] {E : (aux_sym_1456 → F) → aux_sym_7418} {f : (X → F) → aux_sym_7418} (h : cardOptionSumDef_7 P k σ₁ nR aux_sym_9502 sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (aux_sym_1473 * 2 ^ T))
    (h3 : (card Q + aux_sym_1473 + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    AuxStruct28 P.aux_sym_2504 P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + aux_sym_9502 false * card aux_sym_1456 + nR + (k + 1) * T) +
            aux_sym_1473 * (sz true + aux_sym_9502 true * card aux_sym_1456 + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
            card Q * (nR + aux_sym_9502 false * card aux_sym_1456 + 3 * T) + aux_sym_1473 * (nR + card X + aux_sym_9502 true * card aux_sym_1456 + 3 * T)⟩
      (prodDef_15 (T := T) (J := Q) f) (both (auxDef_5452 (J := Q ⊕ Fin aux_sym_1473) (AuxStruct224 := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (prodDef_15 (J := Q × Fin (aux_sym_9502 false) ⊕ Fin aux_sym_1473 × Fin (aux_sym_9502 true)) E)) :=
  let ⟨_, _, _, _, hV, hR, H⟩ := h
  card_of_option_sum_lem hV hR H h0 hT h1 h2 h3 h4 h5

def auxDef_945 (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (aux_sym_8261 v : ℤ) - 2 ^ d)

theorem aux_sym_5799 [V : Val] {aux_sym_2504 : Frame} {T i c h D₁ m d k W : ℕ} {J aux_sym_1456 : Type} [Fintype J] [Fintype aux_sym_1456] {E : (aux_sym_1456 → F) → aux_sym_7418}
    (hE : ∀ x, aux_sym_2804 D₁ (E x) ≤ 2 ^ m ∧ AuxNs6840 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d) (h2 : 2 ^ d ≤ aux_sym_2504.D)
    (hV : ∀ j ≤ i, V.AuxNs346 j (auxDef_945 d)) (h3 : card aux_sym_1456 + (i + 1) * (d + 1) + 3 ≤ k) (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : aux_sym_2504.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + aux_sym_2504.s ≤ h) :
    AuxStruct28 aux_sym_2504 i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (prodDef_15 (T := T) (J := J) E)
      (prodDef_32 (Q := Fin W) (J := Fin (2 ^ (2 * k))) (AuxStruct224 := Fin (k - 2)) (Kv := Fin 2)) :=
  AuxNs2943.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end aux_sym_4249.AuxNs385
