module

public import Proofs.Finset.FinsetCardSum25
import Proofs.Finset.FinsetCardOption21
import Proofs.Finset.FinsetCardOption13
import Proofs.Finset.FinsetCardOptionEq3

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

abbrev auxDef_263 (J AuxStruct224 : Type) (x w : ℕ) := J × ((Bool ⊕ AuxStruct224) ⊕ aux_sym_5109 x w) ⊕ Bool × J × aux_sym_5109 x w

def AuxNs6609 (D i : ℕ) (p : AuxNs841) (x w s C : ℕ) : Prop := ∀ (J AuxStruct224 : Type) [Fintype J] [Fintype AuxStruct224] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card AuxStruct224 ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ (A₁ A₂ J' aux_sym_6424 AuxStruct196 : Type) (_ : Fintype A₁) (_ : Fintype A₂) (_ : Fintype J') (_ : Fintype aux_sym_6424) (_ : Fintype AuxStruct196)
    (F₁ : (auxDef_263 J AuxStruct224 x w → F) → (A₁ → F) → aux_sym_7418) (aux_sym_9593 : ((auxDef_263 J AuxStruct224 x w ⊕ A₁) ⊕ A₂ → F) → aux_sym_7418)
    (r : ((auxDef_263 J AuxStruct224 x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F)
    (f₁ : Bool → aux_sym_6424 → A₁) (f₂ : Bool → aux_sym_6424 → A₂) (nm : ((auxDef_263 J AuxStruct224 x w ⊕ A₁) ⊕ A₂ → F) → AuxStruct196 → F),
    card A₁ + card A₂ ≤ C * N * w ∧ card J' ≤ 100 * (x + 2) ^ 2 * N ∧ card aux_sym_6424 ≤ C * N ∧ card AuxStruct196 ≤ C * N * (τ + 1) ∧
    aux_sym_5976 (C * N * (s + w)) aux_sym_9593 ∧ (∀ z, AuxNs6840 i (i + 2) (aux_sym_9593 z) ∧ aux_sym_2804 D (aux_sym_9593 z) ≤ 2 ^ (C * N * (s + w))) ∧
    (∀ j, aux_sym_9419 (r · j)) ∧
    AuxNs408 D i p N (C * N * w) (fun z : auxDef_263 J AuxStruct224 x w → F => aux_sym_7730 (fun j => z (.inl j)) *
      aux_sym_294 (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁ (fun _ a c => wt fun j => a (f₁ c j)) ∧
    AuxNs408 D (i + 1) p (C * N) (C * N * (s + w)) (fun z : (auxDef_263 J AuxStruct224 x w → F) × (A₁ → F) => F₁ z.1 z.2)
      (fun z a => aux_sym_9593 (Sum.elim (Sum.elim z.1 z.2) a) * aux_sym_7730 (r (Sum.elim (Sum.elim z.1 z.2) a)))
      (fun _ a c => wt fun j => a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧ z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b : Bool → ℝ, (∀ h, AuxNs200 (Sum.elim (fun _ => false) fun q : Bool × J × aux_sym_5109 x w => q.1 == h) (b h)
        fun z : auxDef_263 J AuxStruct224 x w → F => ∑ a₁, ∑ a₂, aux_sym_294 (nm (Sum.elim (Sum.elim z a₁) a₂) = ν) *
          (aux_sym_9593 (Sum.elim (Sum.elim z a₁) a₂) * aux_sym_7730 (r (Sum.elim (Sum.elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → aux_sym_9593 z * aux_sym_7730 (r z) ≠ 0 → b false + b true ≤ 2 * (card J * (x * w)) + 9 * N * w -
        wt (fun j => r z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
          ∑ c, (wt (fun j => z (.inl (.inr (f₁ c j)))) + wt fun j => z (.inr (f₂ c j)) : ℕ)

open AuxNs5553 in
theorem aux_le_lem_1430 (x C₁ : ℕ) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : AuxNs841) (w s : ℕ), sumProdDef_10 D i p x w s →
    (∀ x' ≤ x + 1, aux_sym_10769 D (i + 1) p (x + 1) x' w s (2 * (x + 2)) C₁) → AuxNs6609 D i p x w s C := by
  refine ⟨2000 * (x + 2) ^ 2 * (C₁ + 1),
    fun V D i p w s ⟨A, r1, r2, aux_sym_1252, aux_sym_8663, aux_sym_1726, aux_sym_9842⟩ tr J AuxStruct224 _ _ N k τ aux_sym_5952 hN hT hk hw => ?_⟩
  have q := aux_le_lem_9918 (x := x)
  have c1 : 3 * x + 8 + C₁ ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.mul_le_mul_right C₁ q]
  have c2 : 100 * (x + 2) ^ 2 ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.zero_le ((x + 2) ^ 2 * C₁)]
  have n1 := aux_lem_23 (C₁ := C₁) (s := s) (x := x) (w := w) aux_sym_5952
  have aux_sym_6544 := aux_lem_491 (C₁ := C₁) (s := s) (x := x) (w := w) aux_sym_5952
  generalize 2000 * (x + 2) ^ 2 * (C₁ + 1) = C at *
  have aux_sym_3055 : C + τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 1 ≤ C by omega)]
  choose aux_sym_9593 t1 t2 aux_sym_9222 using fun c : Fin (x + 2) => tr c (Nat.le_of_lt_succ c.2) J AuxStruct224 N k τ aux_sym_5952 hN hT hk
    ((Nat.mul_le_mul_right _ (by omega)).trans hw)
  obtain ⟨aux_sym_4369⟩ := Function.Embedding.nonempty_of_card_le (α := AuxStruct224) (β := Fin (τ + C₁)) (by simp; omega)
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := aux_sym_7954 x) (β := Fin w) (by simp; omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := (Option (aux_sym_5734 x) ⊕ aux_sym_2821 x) ⊕ Fin (τ + C₁))
    (β := Fin (τ + C)) (by simp; omega)
  have aux_sym_6077 : sumDef_43 aux_sym_9593 (N * w / (2 * (x + 2))) := fun κ c v α => ((aux_sym_9222 κ c v).2.2.2 α).mono (le_of_eq (by
    simp only [aux_sym_5421]; push_cast; ring))
  refine ⟨AuxNs76 J x w, aux_sym_10 J (Fin (τ + C₁)) x w, aux_sym_733 J x, aux_sym_6424 J x, AuxStruct196 J AuxStruct224 x, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, aux_sym_9571 A, aux_sym_2217 A aux_sym_9593, aux_sym_74 aux_sym_4369 em e, fun c j => .inr (c, j), fun c j => .inr (c, j),
    fun z q => z (auxDef_2628 q), (card_le_lem_251 aux_sym_5952 (by omega) (by omega)).trans (by gcongr), card_le_lem_294 aux_sym_5952,
    (card_le_lem_400 aux_sym_5952).trans (Nat.mul_le_mul_right _ (by omega)), (card_le_lem_145 aux_sym_5952 hT).trans (by gcongr),
    aux_lem_18852 (card_lem_48 r1 t1) (n1 (by omega)), fun z => (card_le_lem_421 r2 t2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two aux_sym_6544.1), aux_lem_3670 aux_sym_4369 em e, (card_eq_lem_136 aux_sym_1252 aux_sym_8663 aux_sym_1726).mono aux_sym_5952 (Nat.zero_le _),
    (card_lem_62 aux_sym_9593 aux_sym_4369 em e aux_sym_8663 r2 fun κ c v => (aux_sym_9222 κ c v).1).mono ?_ aux_sym_6544.2, aux_eq_lem_424 aux_sym_4369 em e, fun ν =>
    ⟨_, card_sum_eq_lem_20 aux_sym_9593 aux_sym_4369 em e aux_sym_1252 aux_sym_8663 aux_sym_9842 aux_sym_6077 (fun κ c v => (aux_sym_9222 κ c v).2.2.1) ν, fun z hz h => ?_⟩⟩
  · rw [card_eq_lem_125, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · subst hz
    have := card_sum_le_lem_66 aux_sym_4369 em e aux_sym_8663 (fun κ c v => (aux_sym_9222 κ c v).2.1) aux_sym_5952 h
    rw [Fintype.sum_bool, add_comm] at this
    exact this

end
end aux_sym_4249.AuxNs385
