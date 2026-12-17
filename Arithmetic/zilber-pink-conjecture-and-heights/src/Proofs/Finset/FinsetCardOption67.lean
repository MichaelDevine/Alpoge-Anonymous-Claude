module

public import Proofs.ZMod.ZmodFinsetCard24
import Proofs.Finset.FinsetCardOption94
import Proofs.Finset.FinsetCardOption52
import Proofs.ZMod.ZmodFinsetCard16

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

def cardOptionSumDef_7 (P : AuxStruct66) (k σ₁ nR : ℕ) (aux_sym_9502 sz : Bool → ℕ) {X aux_sym_1456 : Type} [Fintype X] [Fintype aux_sym_1456]
    (E : (aux_sym_1456 → F) → aux_sym_7418) (f : (X → F) → aux_sym_7418) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (aux_sym_5829 : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → aux_sym_7418),
    AuxNs62 P k f aux_sym_5829 V ∧
    card R ≤ nR ∧ ∀ aux_sym_7269, ∃ aux_sym_3464 : ((R ⊕ X) ⊕ Fin (aux_sym_9502 aux_sym_7269) × aux_sym_1456 → F) → aux_sym_7418,
      auxDef_9346 (sz aux_sym_7269) aux_sym_3464 ∧ (∀ x, AuxNs5954 (aux_sym_3464 x)) ∧
      ∀ κ, aux_sym_7269 = true ∨ aux_sym_8606 σ₁ aux_sym_5829 κ → ∀ x,
        V κ x = ∑ w, aux_sym_3464 (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem card_lem_161 {P : AuxStruct66} {k σ₁ nR aux_sym_10039 G q₀ u l Λ : ℕ} {aux_sym_8227 : Bool → ℕ} {X aux_sym_5128 aux_sym_899 aux_sym_9112 : Type}
    [Fintype X] [Fintype aux_sym_5128] [Fintype aux_sym_899] [Fintype aux_sym_9112] (e : X ≃ aux_sym_5128 × zmodDef l)
    {E : (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l → F) → aux_sym_7418} {f : (X → F) → aux_sym_7418}
    (h : AuxNs55 P k σ₁ nR aux_sym_10039 G q₀ u aux_sym_8227 E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (aux_sym_8227 b * (u + card (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l)) + card X + 1) ≤ 2 ^ Λ)
    (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    cardOptionSumDef_7 P k σ₁ nR aux_sym_8227 (fun b => 2 * aux_sym_8227 b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (aux_sym_8227 b * card (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, aux_sym_3127, _, _, aux_sym_5829, V, hV, hR, h_step_7668, hS⟩ := h
  let ε : (X → F) ≃ (aux_sym_5128 → aux_sym_7815 l) := (e.arrowCongr (Equiv.refl F)).trans (Equiv.curry _ _ _)
  have hX : card X = card (aux_sym_5128 × zmodDef l) := Fintype.card_congr e
  have h_step_48459 : card aux_sym_5128 ≤ card X := by
    rw [hX, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  refine ⟨R, inferInstance, aux_sym_5829, fun κ x => V κ (ε x), ?_, hR, fun aux_sym_7269 => ?_⟩
  · convert hV.aux_decl_377 ε using 1
    funext x
    simp [ε]
  have hb := h1 aux_sym_7269
  obtain ⟨aux_sym_9065, hL⟩ := option_eq_zero_of_card_lem (A := aux_sym_5128) (K := Fin Λ) (by simp only [Fintype.card_fin]; omega)
  obtain ⟨aux_sym_4323, hw⟩ := option_eq_zero_of_card_lem (A := aux_sym_3127) (K := Fin Λ) (by simpa using h_step_7668.trans_lt h2)
  obtain ⟨aux_sym_2767, tg, hF, -, h_step_1921⟩ := hS aux_sym_7269 (Fin (aux_sym_8227 aux_sym_7269)) (Fin Λ) (Fin Λ) aux_sym_9065 aux_sym_4323
    (aux_sym_8227 aux_sym_7269 * u) (q₀ + 3 * Λ) Λ hL hw (by simp) (by simp) (by simp only [Fintype.card_fin]; omega)
    (by linarith [Nat.zero_le (aux_sym_8227 aux_sym_7269 * card (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l))]) h3
  have hI : card (FinsetCardNs6.AuxNs5020 (Fin (aux_sym_8227 aux_sym_7269) × aux_sym_9112) aux_sym_5128 l) ≤ 2 ^ Λ := by
    refine (FinsetCardNs6.card_le_lem_61 (aux_sym_5128 := aux_sym_5128) (aux_sym_2924 := Fin (aux_sym_8227 aux_sym_7269)) (aux_sym_899 := aux_sym_899) (aux_sym_9112 := aux_sym_9112)
      (l := l)).trans ?_
    rw [Fintype.card_fin, ← hX]
    linarith [Nat.zero_le (aux_sym_8227 aux_sym_7269 * u)]
  have hA : aux_sym_8227 aux_sym_7269 * u * (q₀ + 3 * Λ) ^ 1020 ≤ 2 * aux_sym_8227 aux_sym_7269 * u * (q₀ + 3 * Λ) ^ 1020 := by
    rw [mul_assoc 2, mul_assoc 2]
    exact Nat.le_mul_of_pos_left _ two_pos
  let := Val.aux_sym_209
  refine ⟨_, aux_lem_18852 (FinsetCardNs6.aux_sym_10171 e hL hw hF hI) ?_, fun x => AuxNs5954.aux_sym_294 _, fun κ hκ x => ?_⟩
  · refine (Nat.add_le_add_right hA _).trans ?_
    rw [Fintype.card_fin, ← hX]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  · exact FinsetCardNs6.sum_prod_eq_of_option_lem (h_step_1921 κ hκ) (ε x)

theorem card_lem_119 [Val] {P : AuxStruct66} {k σ₁ nR T aux_sym_1473 x : ℕ} {aux_sym_9502 sz : Bool → ℕ} {X aux_sym_1456 Q : Type}
    [Fintype X] [Fintype aux_sym_1456] [Fintype Q] {E : (aux_sym_1456 → F) → aux_sym_7418} {f : (X → F) → aux_sym_7418}
    (h : cardOptionSumDef_7 P k σ₁ nR aux_sym_9502 sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (aux_sym_1473 * 2 ^ T))
    (h3 : (card Q + aux_sym_1473 + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    AuxStruct28 P.aux_sym_2504 P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + aux_sym_9502 false * card aux_sym_1456 + nR + (k + 1) * T) +
            aux_sym_1473 * (sz true + aux_sym_9502 true * card aux_sym_1456 + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4,
            x * T ^ 2,
            card Q * (nR + aux_sym_9502 false * card aux_sym_1456 + 3 * T) + aux_sym_1473 * (nR + card X + aux_sym_9502 true * card aux_sym_1456 + 3 * T)⟩
      (prodDef_15 (T := T) (J := Q) f)
      (both (auxDef_5452 (J := Q ⊕ Fin aux_sym_1473) (AuxStruct224 := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (prodDef_15 (J := Q × Fin (aux_sym_9502 false) ⊕ Fin aux_sym_1473 × Fin (aux_sym_9502 true)) E)) := by
  obtain ⟨R, _, aux_sym_5829, V, hV, hR, h⟩ := h
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left aux_sym_1473 hR
  have aux_sym_3044 : card (zmodDef T × Fin aux_sym_1473) = aux_sym_1473 * 2 ^ T := by simp [mul_comm]
  have hW : aux_sym_1473 ≤ 2 ^ T := by
    have := Nat.le_mul_of_pos_right aux_sym_1473 (pow_pos (by omega : 0 < T) 5)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  open AuxNs3306 in
  refine ⟨AuxNs27 Q (Fin aux_sym_1473) R X (Fin T ⊕ Fin T) (Fin (aux_sym_9502 false)) (Fin (aux_sym_9502 true)) aux_sym_1456, inferInstance,
    aux_sym_21 (aux_sym_293 finSumFinEquiv) aux_sym_5829 P.σ σ₁ R₀ R₁, aux_sym_249 e, ?_,
    (card_lem_65 hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl
      fun _ _ => rfl,
    fun z => ⟨by simpa using (aux_lem_19749 s₀ s₁ z).aux_sym_9458, (aux_lem_19749 s₀ s₁ z).aux_sym_2⟩,
    aux_lem_11008 e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T),
      Nat.mul_le_mul_left aux_sym_1473 (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      nlinarith [Nat.mul_le_mul_left k (by nlinarith : (T + 1) ^ 2 ≤ 4 * T ^ 2)]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c,
      2 * k * (T + 1) ^ 2 = d,
      aux_sym_9502 false * card aux_sym_1456 = u, aux_sym_9502 true * card aux_sym_1456 = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm aux_sym_1473, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := zmodDef T × Q)
      (by simpa [mul_comm] using h1)
      (fun (_ : zmodDef T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => AuxNs5954.aux_sym_62.aux_sym_2) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [prodDef_15, Fintype.prod_prod_type]
    · open AuxNs3306 in
      rw [sum_prod_le_of_card_lem_3 hV.1 (aux_sym_3044 ▸ h2)
        (aux_lem_21362 _ (by rw [aux_sym_3044, pow_add]; exact Nat.mul_le_mul_right _ hW)) e h0
        (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      simp

def auxDef_945 (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (aux_sym_8261 v : ℤ) - 2 ^ d)

theorem aux_sym_5799 [V : Val] {aux_sym_2504 : Frame} {T i c h D₁ m d k W : ℕ} {J aux_sym_1456 : Type} [Fintype J] [Fintype aux_sym_1456]
    {E : (aux_sym_1456 → F) → aux_sym_7418}
    (hE : ∀ x, aux_sym_2804 D₁ (E x) ≤ 2 ^ m ∧ AuxNs6840 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ aux_sym_2504.D)
    (hV : ∀ j ≤ i, V.AuxNs346 j (auxDef_945 d)) (h3 : card aux_sym_1456 + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : aux_sym_2504.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + aux_sym_2504.s ≤ h) :
    AuxStruct28 aux_sym_2504 i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (prodDef_15 (T := T) (J := J) E)
      (prodDef_32 (Q := Fin W) (J := Fin (2 ^ (2 * k))) (AuxStruct224 := Fin (k - 2)) (Kv := Fin 2)) := by
  exact AuxNs2943.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end aux_sym_4249.AuxNs385
