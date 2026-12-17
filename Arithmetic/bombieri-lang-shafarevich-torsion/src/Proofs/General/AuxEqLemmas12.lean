import Proofs.Derivation.DerivationMvpolyMatrixLe3
import Proofs.NumberField.NumberFieldPlaceMvpoly27

namespace aux_sym_5167.V.AuxNs1303.AuxNs2438
open aux_sym_4157 (aux_sym_8097)

theorem aux_lem_29836 (h k x : ℕ) : aux_sym_8097 (h + k) x = aux_sym_8097 h (aux_sym_8097 k x) := by
  induction h with
  | zero => simp [aux_sym_4157.aux_sym_8097]
  | succ h ih => rw [Nat.add_right_comm, aux_sym_4157.aux_sym_8097, ih, aux_sym_4157.aux_sym_8097]

theorem aux_lem_28060 (h : ℕ) : Monotone (aux_sym_8097 h) := by
  induction h with
  | zero => exact fun _ _ hab => hab
  | succ h ih => exact fun _ _ hab => Nat.pow_le_pow_right (by norm_num) (ih hab)

theorem aux_le_lem_8039 (h x : ℕ) : x ≤ aux_sym_8097 h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

def aux_sym_408 (g : ℕ) : ℕ := g + 1 + aux_sym_4185 (g + 1) 1 + aux_sym_4185 (g + 1) 2

theorem aux_lem_33159 {g d : ℕ} (hd : d ≤ g) :
    10 ^ 4 * (g + d + 1) ^ 3 + 4 * (aux_sym_408 g + 1) ≤ 10 ^ 8 * (g + 1) ^ 3 := by
  have h1 : (g + d + 1) ^ 3 ≤ 8 * (g + 1) ^ 3 := by
    calc (g + d + 1) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (g + 1) ^ 3 := by ring
  have h2 : 1 ≤ g + 1 := by omega
  have aux_sym_10106 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right h2 (by norm_num)
  have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 2) ^ 2 ≤ 4 * (g + 1) ^ 3 := by nlinarith
  have h4 : g + 2 ≤ 2 * (g + 1) ^ 3 := by linarith
  have h5 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ h2
  simp only [aux_sym_408, aux_sym_4185, pow_one]
  nlinarith

theorem aux_le_lem_3578 {g d : ℕ} (hd : d ≤ g) : auxDef_2572 (g + d) (2 ^ aux_sym_408 g) ≤ auxDef_9291 g := by
  have he := aux_lem_33159 hd
  unfold auxDef_2572 auxDef_9291
  rw [show (5 : ℕ) = 4 + 1 from rfl, aux_lem_29836]
  refine aux_lem_28060 4 ?_
  have hb : (2 ^ aux_sym_408 g + 1) ^ 4 ≤ 2 ^ (4 * (aux_sym_408 g + 1)) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := aux_sym_408 g); omega) 4
  calc 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) * (2 ^ aux_sym_408 g + 1)
      ≤ 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) * 2 ^ (4 * (aux_sym_408 g + 1)) :=
        Nat.mul_le_mul_left _ ((Nat.le_self_pow (by norm_num) _).trans hb)
    _ = 2 ^ (10 ^ 4 * (g + d + 1) ^ 3 + 4 * (aux_sym_408 g + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (10 ^ 8 * (g + 1) ^ 3) := Nat.pow_le_pow_right (by norm_num) he
    _ = aux_sym_8097 1 (10 ^ 8 * (g + 1) ^ 3) := rfl

theorem aux_le_lem_5066 (g : ℕ) : size (aux_sym_408 g) ≤ auxDef_9291 g := by
  have he := aux_lem_33159 (le_refl g)
  unfold auxDef_9291
  rw [show (5 : ℕ) = 2 + 3 from rfl, aux_lem_29836]
  refine aux_lem_28060 2 ?_
  exact (show aux_sym_408 g ≤ 10 ^ 8 * (g + 1) ^ 3 by omega).trans (aux_le_lem_8039 3 _)

theorem aux_lt_lem_971 (g : ℕ) : g < size (aux_sym_408 g) :=
  (show g < aux_sym_408 g by unfold aux_sym_408; omega).trans_le (aux_le_lem_131 _)

end aux_sym_5167.V.AuxNs1303.AuxNs2438
