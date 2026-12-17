import Proofs.General.AuxLemmas484
import Proofs.General.ExpLe

namespace aux_sym_5167.AuxStruct14
open E aux_sym_349 E.AuxNs6786

def auxDef_9273 : Prop := ∀ d t : ℕ, 1 ≤ aux_sym_16 d t ∧ aux_sym_16 d t ≤ 2 ^ (aux_sym_349.aux_sym_9989 E.AuxNs306.aux_decl_149 d t + 8) ∧ 1 ≤ size d t ∧ size d t ≤ 2 ^ 2 ^ (8 * aux_sym_16 d t)

theorem aux_lem_6451 {y c a b j : ℕ} (ha : AuxNs1162 0 y c a) (hb : b ≤ 2 ^ j) : AuxNs1162 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)

theorem aux_le_lem_6805 (l : ℕ) : l ≤ AuxNs306.auxDef_1065 l + 1 ∧ AuxNs306.auxDef_1065 l + 1 ≤ 2 ^ (l + 7) := by
  have e : AuxNs306.auxDef_1065 l + 1 = 2 ^ (2 * ((l + 6 + 1) / 2)) := by
    rw [AuxNs306.auxDef_1065, AuxNs306.aux_sym_8287, AuxNs306.aux_sym_10347, pow_mul, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)),
      show 4 = 2 ^ 2 from rfl]
  rw [e]
  exact ⟨Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)), Nat.pow_le_pow_right two_pos (by omega)⟩

theorem aux_le_lem_8390 {d r : ℕ} (hr : 1 ≤ r) (hd : d ≤ r) : (17 + 3 * r ^ 2) * d ≤ 2 ^ (100 * r + 8) := by
  have h₁ : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
  calc (17 + 3 * r ^ 2) * d ≤ 2 ^ 5 * r ^ 2 * r := Nat.mul_le_mul (by omega) hd
    _ = 2 ^ 5 * r ^ 3 := by ring
    _ ≤ 2 ^ 5 * (2 ^ r) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
    _ = 2 ^ (5 + r * 3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (100 * r + 8) := Nat.pow_le_pow_right two_pos (by omega)

theorem aux_lem_30572 {d r l S : ℕ} (hl : 20 ≤ l) (hr : r ≤ l) (hd : d ≤ l) (hS : AuxNs306.auxDef_1065 l + 1 = S) :
    AuxNs1162 0 (S + 2 * S) 40 (aux_sym_5822 d r AuxNs306.aux_decl_149 l (AuxNs306.auxDef_1065 l) (AuxNs306.auxDef_11609 l)) := by
  have h_step_34078 : l ≤ S := hS ▸ (aux_le_lem_6805 l).1
  have small : ∀ {y a : ℕ}, a ≤ y → AuxNs1162 0 y 0 a := fun h => aux_lem_13695 (h.trans Nat.lt_two_pow_self.le)
  have n₀ := @aux_lem_2205 0 S (by omega)
  have n := @aux_lem_2205 0 (S + 2 * S) (by omega)
  have N := ((n₀ 2).mul (((n₀ 8).mul ((small hS.le).pow 2)).mul
    ((small h_step_34078).add (n₀ (AuxNs306.aux_sym_10311 + 2) (by decide))))).add (n₀ 1)
  have κ : AuxNs1162 0 (S + 2 * S) 20 (AuxNs306.auxDef_11609 l + 1) :=
    ((aux_lem_6451 N (Nat.pow_le_pow_right two_pos (show 2 * AuxNs306.auxDef_1065 l ≤ 2 * S by omega))).aux_sym_224
      (aux_le_lem_8394 _ _)).mono (by decide)
  have P : AuxNs1162 0 (S + 2 * S) 2 ((8 * d) ^ (d + 1)) :=
    aux_lem_6451 ((n₀ 8).mul (small (hd.trans h_step_34078)))
      ((show d + 1 ≤ 2 * S by omega).trans Nat.lt_two_pow_self.le)
  have D : AuxNs1162 0 (S + 2 * S) 0 d := small (by omega)
  have R : AuxNs1162 0 (S + 2 * S) 0 r := small (by omega)
  have L : AuxNs1162 0 (S + 2 * S) 0 l := small (by omega)
  have M : AuxNs1162 0 (S + 2 * S) 0 (AuxNs306.auxDef_1065 l + 1) := small (by omega)
  exact ((((n 100).mul D).mul (R.pow 4)).mul ((((n 8).mul (M.pow 2)).mul ((L.add (n AuxNs306.aux_decl_149 (by decide))).add (n 1))).add
    (P.mul κ))).mono (by decide)

theorem aux_lt_lem_759 (k : ℕ) : 0 < aux_sym_10515 k :=
  Nat.mul_pos (by positivity) (Nat.add_pos_right _ (Nat.mul_pos (by norm_num) (Nat.pow_pos k.succ_pos)))

theorem aux_lem_1034 : auxDef_9273 := by
  intro d t
  have e : aux_sym_9989 AuxNs306.aux_decl_149 d t = 100 * aux_sym_9056 d t := by rw [aux_sym_9989, aux_sym_9056, AuxNs306.aux_eq_lem_6356]; ring
  have h1 := aux_le_lem_6752 d t
  have h2 := aux_le_lem_5011 d t
  rw [aux_sym_16, size, auxDef_12660]
  generalize aux_sym_9989 AuxNs306.aux_decl_149 d t = l at e ⊢
  generalize aux_sym_9056 d t = r at e h1 h2 ⊢
  obtain ⟨m₁, m₂⟩ := aux_le_lem_6805 l
  have K := aux_lem_30572 (d := d) (r := r) (l := l) (by omega) (by omega) (by omega) rfl
  have O : _ ≤ 2 ^ 2 ^ (_ + _) := (aux_lem_13562 (by omega) K.aux_sym_4025).mono (c' := 100) (by decide)
  exact ⟨le_max_of_le_right (by omega), max_le (e ▸ aux_le_lem_8390 (by omega) (by omega))
    (m₂.trans (Nat.pow_le_pow_right two_pos (by omega))), aux_lt_lem_759 _,
    O.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))⟩

end aux_sym_5167.AuxStruct14
