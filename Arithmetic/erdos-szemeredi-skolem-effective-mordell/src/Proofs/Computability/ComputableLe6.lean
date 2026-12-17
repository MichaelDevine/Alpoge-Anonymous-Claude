module
public import Proofs.Finset.FinsetCardSumLe8

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8606
variable {G : ℕ → ℕ} (h : aux_sym_8606 G) {i k l n b x : ℕ}
include h

theorem aux_le_lem_8421 (hx : x ≤ aux_sym_7037.aux_sym_1727^[k] G b) (aux_sym_8910 : k ≤ l) : x ≤ aux_sym_7037.aux_sym_1727^[l] G b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le aux_sym_8910
  exact hx.trans (h.aux_sym_4452 k j b)

theorem aux_le_lem_10429 (aux_sym_8910 : k ≤ l) (hx : x ≤ aux_sym_7037.aux_sym_1727^[k] G ((aux_sym_7037.aux_sym_1727^[l] G)^[i] b)) : x ≤ (aux_sym_7037.aux_sym_1727^[l] G)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.aux_le_lem_8421 hx aux_sym_8910

theorem aux_le_lem_498 (hn : n ≤ 10 ^ 9) (hx : x ≤ G^[n] b) : x ≤ aux_sym_7037.aux_sym_1727 G b :=
  hx.trans (h.aux_le_lem_5661 (hn.trans (h.up (h.aux_le_lem_152 b) (by norm_num))))

theorem aux_le_lem_2422 (hn : n ≤ 10 ^ 9) (hx : x ≤ (aux_sym_7037.aux_sym_1727^[k] G)^[n] b) : x ≤ aux_sym_7037.aux_sym_1727^[k + 1] G b := by
  rw [Function.iterate_succ_apply']
  exact (h.aux_sym_9103 k).aux_le_lem_498 hn hx

theorem aux_le_lem_1728 (k : ℕ) (hx : x ≤ b) : x ≤ aux_sym_7037.aux_sym_1727^[k] G b := hx.trans ((h.aux_sym_9103 k).aux_sym_117 b).le

end aux_sym_5167.V.aux_sym_7037.aux_sym_8606

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037

theorem computable_lem_724 {G : ℕ → ℕ} (hG : Computable G) : Computable (aux_sym_1727 G) := by
  have aux_sym_6565 : ∀ {n x : ℕ → ℕ}, Computable n → Computable x → Computable fun b => G^[n b] (x b) := by
    intro n x hn hx
    refine (Computable.nat_rec hn hx (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b => ?_
    induction n b with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ← ih]
  exact aux_sym_6565 (aux_sym_6565 (Computable.const 99) Computable.id) Computable.id

theorem computable_lem_286 {G : ℕ → ℕ} (hG : Computable G) (k : ℕ) : Computable (aux_sym_1727^[k] G) := by
  induction k with
  | zero => exact hG
  | succ k ih => rw [Function.iterate_succ_apply']; exact computable_lem_724 ih

end aux_sym_5167.aux_sym_3096
