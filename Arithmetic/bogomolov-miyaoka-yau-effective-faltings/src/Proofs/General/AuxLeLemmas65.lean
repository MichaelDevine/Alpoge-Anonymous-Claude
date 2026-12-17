import Proofs.General.AuxLemmas756
import Proofs.General.AuxLemmas468
import Proofs.General.ExpLogLe5

namespace aux_sym_5167.Flat
open E E.AuxNs6786 aux_sym_5167.aux_sym_10058.AuxNs21
open AuxNs258 (aux_lem_22129)
open AuxStruct14 (aux_lem_6451)

theorem aux_le_lem_8012 {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : auxDef_5922 n ≤ 2 ^ (3 * x + 56) :=
  calc auxDef_5922 n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((AuxNs6095.aux_le_lem_8880 h₀).trans (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem aux_lem_27272 {x n b k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x) (a₁ : b ≤ 2 ^ (2 * x + 6))
    (hk : AuxNs1162 0 (2 * x + 100) 16 k) : AuxNs1162 0 (36 * x + 430) 0 (auxDef_4753 n b k) := by
  have c := @aux_lem_2205 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  unfold auxDef_4753 auxDef_427 auxDef_3501 auxDef_10138
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have T : AuxNs1162 0 (9 * x + 145) 0 (aux_sym_6479.auxDef_11267 b b n k) :=
    aux_lem_22129 (aux_lem_6451 ((((c 2).mul hk).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize aux_sym_6479.auxDef_11267 b b n k = R at T
  have c₁ := @aux_lem_2205 0 (9 * x + 145) (by omega)
  have h2 : AuxNs1162 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega) (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := AuxNs258.aux_lem_29463 (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (aux_lem_22129 (aux_lem_6451 h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).aux_sym_4025
  have m := ((aux_lem_22129 (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((aux_lem_22129 (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := aux_lem_22129 (aux_lem_6451 Q (aux_le_lem_8012 h₀ hn)) (show _ ≤ 36 * x + 420 by omega)
  have u := @aux_lem_2205 0 (36 * x + 420) (by omega) 1
  exact aux_lem_22129 (((M.add u).mul (aux_lem_22129 T (by omega))).mono (c' := 10) (by decide)) (by omega)

end aux_sym_5167.Flat
