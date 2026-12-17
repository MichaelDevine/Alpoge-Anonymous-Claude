import Proofs.General.AuxLeLemmas21

namespace aux_sym_5167.AuxNs2305.AuxNs6858

open aux_sym_5167.V.aux_sym_7037

abbrev auxDef_8520 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ) : Prop := ∀ ⦃n x⦄, x ≤ H^[n] b → F x ≤ H^[n + c] b

abbrev auxDef_7806 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y⦄, x ≤ H^[n] b → y ≤ H^[n] b → F x y ≤ H^[n + c] b

abbrev auxDef_6400 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y z⦄, x ≤ H^[n] b → y ≤ H^[n] b → z ≤ H^[n] b → F x y z ≤ H^[n + c] b

abbrev auxDef_9335 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y z u⦄, x ≤ H^[n] b → y ≤ H^[n] b → z ≤ H^[n] b → u ≤ H^[n] b → F x y z u ≤ H^[n + c] b

variable {H F : ℕ → ℕ} {b n x y m : ℕ}

theorem aux_lem_490 (hx : x ≤ m) : x - y ≤ m := (Nat.sub_le _ _).trans hx

theorem aux_le_lem_62 (hx : x ≤ m) : x / y ≤ m := (Nat.div_le_self _ _).trans hx

variable (h : aux_sym_8606 H)
include h

theorem aux_le_lem_6237 (hx : x ≤ 1000) (hn : 2 ≤ n) : x ≤ H^[n] b := h.up (hx.trans (h.aux_le_lem_4309 b)) hn

theorem aux_lem_504 (c : ℕ) (hm : m ≤ H^[n] b) (hF : ∀ i, i ≤ H^[n] b → F i ≤ H^[n + c] b) :
    ∑ i ∈ Finset.range m, F i ≤ H^[n + c + 1] b := by
  have := Finset.sum_le_card_nsmul _ F _ fun i hi => hF i ((Finset.mem_range.1 hi).le.trans hm)
  rw [Finset.card_range, smul_eq_mul] at this
  exact this.trans (h.aux_sym_351 (h.up hm (Nat.le_add_right _ _)) le_rfl)

theorem aux_lem_2614 (hF : ∀ t, F t ≤ H t) : auxDef_8520 H b 1 F := fun _ _ hx => (hF _).trans (h.aux_le_lem_6 hx)

end aux_sym_5167.AuxNs2305.AuxNs6858
