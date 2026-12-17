module

public import Proofs.ZMod.ZmodFinsetCard6

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs135
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {J AuxStruct224 Kg : Type} [Fintype J] [Fintype AuxStruct224] [Fintype Kg]

def aux_sym_2044 {L : Type} (c : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F) (y : J × L → F) (p : J × ((Bool ⊕ AuxStruct224) ⊕ Kg ⊕ L)) : F :=
  p.2.elim (fun k => c (p.1, .inl k)) (Sum.elim (fun g => c (p.1, .inr g)) fun t => y (p.1, t))

lemma aux_sym_5742 {σ : ℕ} (aux_sym_5952 : card J ≤ 2 ^ σ) (η : ℕ) : ∃ col : (J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F) → J × Fin η → F,
    aux_sym_6047 (η * (10 ^ 8 * card J * (card AuxStruct224 + card Kg + η + σ + 1) ^ 3)) col ∧ ∀ c, aux_sym_1152 (fun j k => c (j, .inl k)) →
      (∀ i j, auxDef_73 (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
      ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
        2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
          ∀ t, col c (j, t) = m t} <
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η := by
  induction η with
  | zero => exact ⟨0, aux_lem_33111 aux_lem_2250 fun x => by simp [funext_iff], fun c _ => ⟨by simp, by simp⟩⟩
  | succ η ih =>
    obtain ⟨col, aux_sym_10171, hcol⟩ := ih
    obtain ⟨bit, h_step_45042, h_step_26685⟩ := aux_decl_82 (AuxStruct224 := AuxStruct224) (Kg := Kg ⊕ Fin η) aux_sym_5952
    refine ⟨fun c p => Fin.cons (α := fun _ => F) (bit (aux_sym_2044 c (col c)) p.1) (fun t => col c (p.1, t)) p.2, ?_,
      fun c hc => ?_⟩
    · refine aux_lem_33111 (aux_lem_18852 (aux_lem_26413 (aux_lem_20789 aux_sym_10171 (Sum.map id fun p => (p.1, p.2.succ))) (aux_lem_20789 h_step_45042 (Sum.elim
        (fun p => p.2.elim (fun k => .inl (p.1, .inl k)) (Sum.elim (fun g => .inl (p.1, .inr g))
          fun t => .inr (p.1, t.succ))) fun j => .inr (j, 0)))) ?_) fun x => aux_eq_lem_4920 ?_
      · rw [add_mul η 1, one_mul, Fintype.card_sum, Fintype.card_fin]
        exact Nat.add_le_add (by gcongr; omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
      have e : (fun p : J × ((Bool ⊕ AuxStruct224) ⊕ Kg ⊕ Fin η) => x (p.2.elim (fun k => .inl (p.1, .inl k))
          (Sum.elim (fun g => .inl (p.1, .inr g)) fun t => .inr (p.1, t.succ)))) =
          aux_sym_2044 (fun i => x (.inl i)) fun p => x (.inr (p.1, p.2.succ)) := by
        ext ⟨j, k | g | t⟩ <;> rfl
      simp only [Sum.map_inl, Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, e]
      refine Iff.trans ?_ (and_congr_right fun h => by rw [h])
      simp only [funext_iff, Prod.forall, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, forall_and, and_comm]
    obtain ⟨c1, c2⟩ := hcol c hc
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := h_step_26685 (aux_sym_2044 c (col c)) hc
    refine ⟨fun i j h => Fin.forall_fin_succ.2 ⟨aux_sym_8407 i j h, c1 i j h⟩, fun γ m ρ => ?_⟩
    have a := c2 γ (fun t => m t.succ) ρ
    have b := aux_sym_6691 (Sum.elim γ fun t => m t.succ) ρ (m 0)
    simp only [aux_sym_2044, Sum.forall, Sum.elim_inl, Sum.elim_inr, and_assoc, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, and_comm (a := bit _ _ = m 0)] at a b ⊢
    have := Nat.mul_le_mul_left (2 ^ η) b
    rw [pow_succ, mul_assoc]
    rw [mul_add] at this
    omega

lemma aux_le_lem_9273 {n k σ η : ℕ} (hη : η ≤ σ) :
    η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ 10 ^ 12 * n * (k + σ + 1) ^ 5 := by
  obtain ⟨β, hβ⟩ : ∃ β, β = k + σ + 1 := ⟨_, rfl⟩
  have a : η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ β * (10 ^ 8 * n * (2 * β) ^ 3) := by gcongr <;> omega
  have b : n * β ^ 4 ≤ n * β ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  rw [← hβ]
  nlinarith [Nat.zero_le (n * β ^ 5)]

end
end aux_sym_4249.AuxNs385.AuxNs135
