import Proofs.General.AuxLemmas1307
import Proofs.MvPolynomial.MvpolyPrimeLog9
import Proofs.General.AuxLemmas1309

namespace aux_sym_5167.E
open aux_sym_349 aux_sym_4157

namespace AuxNs6786

theorem aux_le_lem_8774 (h y c : ℕ) : aux_sym_8097 h y + c ≤ aux_sym_8097 h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ aux_sym_8097 h y := Nat.two_pow_pos _
    rw [aux_sym_8097, pow_add]
    nlinarith

theorem aux_lem_28060 (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : aux_sym_8097 h y ≤ aux_sym_8097 h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (aux_le_lem_8774 h y c)

theorem aux_le_lem_8039 (h y : ℕ) : y ≤ aux_sym_8097 h y := by
  simpa using (Nat.le_add_left y _).trans (aux_le_lem_8774 h 0 y)

def AuxNs1162 (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ aux_sym_8097 h (y + c)

variable {h y c c' a b : ℕ}

theorem AuxNs1162.mono (ha : AuxNs1162 h y c a) (hc : c ≤ c') : AuxNs1162 h y c' a :=
  ha.trans (aux_lem_28060 (h + 2) (Nat.add_le_add_left hc y))
theorem AuxNs1162.aux_sym_224 (ha : AuxNs1162 h y c a) (hb : b ≤ a) : AuxNs1162 h y c b := hb.trans ha
theorem aux_lem_13695 (ha : a ≤ 2 ^ (y + c)) : AuxNs1162 h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (aux_le_lem_8039 (h + 1) _))
theorem aux_lem_2205 (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : AuxNs1162 h y 0 a :=
  aux_lem_13695 (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem AuxNs1162.pow (ha : AuxNs1162 h y c a) (e : ℕ) : AuxNs1162 h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (aux_le_lem_8774 h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem AuxNs1162.mul (ha : AuxNs1162 h y c a) (hb : AuxNs1162 h y c' b) : AuxNs1162 h y (max c c' + 2) (a * b) :=
  (AuxNs1162.pow (a := 2 ^ 2 ^ aux_sym_8097 h (y + max c c')) le_rfl 2).aux_sym_224
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem AuxNs1162.add (ha : AuxNs1162 h y c a) (hb : AuxNs1162 h y c' b) : AuxNs1162 h y (max c c' + 2) (a + b) := by
  refine (AuxNs1162.pow (a := 2 ^ 2 ^ aux_sym_8097 h (y + max c c')) le_rfl 2).aux_sym_224
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem AuxNs1162.exp (ha : AuxNs1162 h y c a) : AuxNs1162 (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
theorem AuxNs1162.up (ha : AuxNs1162 h y c a) : AuxNs1162 (h + 1) y c a := ha.exp.aux_sym_224 Nat.lt_two_pow_self.le
theorem AuxNs1162.aux_lem_612 (ha : AuxNs1162 (h + 1) y c a) (hb : AuxNs1162 h y c' b) : AuxNs1162 (h + 1) y (max c c' + 2) (a ^ b) :=
  (AuxNs1162.mul (a := 2 ^ 2 ^ aux_sym_8097 h (y + c)) le_rfl hb).exp.aux_sym_224
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
theorem AuxNs1162.aux_sym_4025 (ha : AuxNs1162 h y c a) : AuxNs1162 h (y + c) 0 a := ha
theorem AuxNs1162.aux_lem_17334 (ha : AuxNs1162 h (y + c) c' a) : AuxNs1162 h y (c + c') a := by
  rwa [AuxNs1162, ← add_assoc]

variable (hy : 20 ≤ y) {k : ℕ} (hk : AuxNs1162 h y 0 k)
include hy hk

omit hy hk

theorem aux_le_lem_8394 (S N : ℕ) : AuxNs306.auxDef_827 S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [AuxNs306.auxDef_827]
  | succ S ih =>
    rw [AuxNs306.auxDef_827, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [AuxNs306.aux_sym_3303, AuxNs306.auxDef_827]
    nlinarith

end AuxNs6786
open AuxNs6786

end aux_sym_5167.E
