import Proofs.General.AuxLemmas1075
set_option autoImplicit false

namespace AuxNs2186.AuxNs3504.W
open AuxNs2186.W

theorem aux_sym_4865 {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (aux_sym_7035 : ∀ n, M (n + 1) = f n (M n) * M n) (n : ℕ) :
    n + 1 + M (n + 1) ≤ aux_sym_2532 7 (100 ^ 8 + 3) (n + M n) := by
  have h1 : aux_sym_5701 7 (100 ^ 8) (n + M n) (f n (M n)) := fb n (M n)
  have h2 : aux_sym_5701 7 (100 ^ 8) (n + M n) (M n) := aux_sym_5701.aux_decl_256 (Nat.le_add_left _ _)
  have h3 : aux_sym_5701 7 (100 ^ 8 + 1) (n + M n) n := aux_sym_5701.aux_decl_256 (Nat.le_add_right _ _)
  have h4 : aux_sym_5701 7 (100 ^ 8 + 1 + 1 + 1) (n + M n) (n + f n (M n) * M n + 1) := aux_sym_5701.aux_decl_289 (aux_sym_5701.add h3 (aux_sym_5701.mul h1 h2))
  calc n + 1 + M (n + 1) = n + f n (M n) * M n + 1 := by rw [aux_sym_7035]; ring
    _ ≤ aux_sym_2532 7 (100 ^ 8 + 1 + 1 + 1) (n + M n) := h4
    _ ≤ aux_sym_2532 7 (100 ^ 8 + 3) (n + M n) := aux_le_lem_2605 le_rfl (by norm_num) le_rfl

theorem aux_le_lem_5386 : 100 ^ 8 + 12 ≤ ack 8 1 := by
  have e : ack 8 1 = ack 7 (ack 8 0) := ack_succ_succ 7 0
  have h0 : 250 ≤ ack 8 0 := (aux_sym_7269 (k := 8) (x := 0) (by norm_num)).2
  rw [e]
  calc 100 ^ 8 + 12 ≤ 252 ^ 252 := by norm_num
    _ ≤ (ack 8 0 + 2) ^ (ack 8 0 + 2) := (Nat.pow_le_pow_left (by omega) 252).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ ack 7 (ack 8 0) := (aux_sym_7269 (k := 7) (by norm_num)).1

theorem aux_decl_130 {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (M0 : M 0 = 1) (aux_sym_7035 : ∀ n, M (n + 1) = f n (M n) * M n) :
    ∀ n, aux_sym_2532 7 8 (n + 1 + M (n + 1)) ≤ ack 9 (n + 1) := by
  intro n
  induction n with
  | zero =>
    have s := aux_sym_4865 fb aux_sym_7035 0
    rw [M0] at s
    have e1 : ack 9 (0 + 1) = ack 8 (ack 9 0) := ack_succ_succ 8 0
    have e0 : ack 9 0 = ack 8 1 := ack_succ_zero 8
    calc aux_sym_2532 7 8 (0 + 1 + M (0 + 1)) ≤ aux_sym_2532 7 8 (aux_sym_2532 7 (100 ^ 8 + 3) (0 + 1)) := aux_le_lem_2605 le_rfl le_rfl s
      _ = aux_sym_2532 7 (8 + (100 ^ 8 + 3)) (0 + 1) := aux_eq_lem_4279
      _ ≤ ack 8 (8 + (100 ^ 8 + 3) + (0 + 1)) := aux_le_lem_9641
      _ ≤ ack 8 (ack 8 1) := ack_mono_right 8 (by linarith [aux_le_lem_5386])
      _ = ack 9 (0 + 1) := by rw [e1, e0]
  | succ n ih =>
    have s := aux_sym_4865 fb aux_sym_7035 (n + 1)
    have t : aux_sym_5701 7 (0 + 1 + 1) (n + 1 + M (n + 1)) (100 ^ 8) := aux_sym_5701.pow (aux_sym_5701.aux_sym_373 (j := 0)) (aux_sym_5701.aux_sym_373 (j := 0))
    have u : aux_sym_5701 7 (0 + 1 + 1 + 1 + 1) (n + 1 + M (n + 1)) (100 ^ 8 + (n + 1 + M (n + 1)) + 11) :=
      aux_sym_5701.add (aux_sym_5701.add t (aux_sym_5701.aux_decl_256 le_rfl)) (aux_sym_5701.aux_sym_373 (j := 0 + 1 + 1))
    have hx : 8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1)) ≤ aux_sym_2532 7 8 (n + 1 + M (n + 1)) := by
      calc 8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1)) = 100 ^ 8 + (n + 1 + M (n + 1)) + 11 := by ring
        _ ≤ aux_sym_2532 7 8 (n + 1 + M (n + 1)) := aux_sym_5701.mono u (by norm_num)
    have e : ack 9 (n + 1 + 1) = ack 8 (ack 9 (n + 1)) := ack_succ_succ 8 (n + 1)
    calc aux_sym_2532 7 8 (n + 1 + 1 + M (n + 1 + 1)) ≤ aux_sym_2532 7 8 (aux_sym_2532 7 (100 ^ 8 + 3) (n + 1 + M (n + 1))) := aux_le_lem_2605 le_rfl le_rfl s
      _ = aux_sym_2532 7 (8 + (100 ^ 8 + 3)) (n + 1 + M (n + 1)) := aux_eq_lem_4279
      _ ≤ ack 8 (8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1))) := aux_le_lem_9641
      _ ≤ ack 8 (ack 9 (n + 1)) := ack_mono_right 8 (le_trans hx ih)
      _ = ack 9 (n + 1 + 1) := e.symm

theorem aux_sym_2926 {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (M0 : M 0 = 1) (aux_sym_7035 : ∀ n, M (n + 1) = f n (M n) * M n) (n : ℕ) :
    (n + 2) * (M (n + 1) + 1) ^ 2 ≤ ack 9 (n + 1) := by
  have a : aux_sym_5701 7 (0 + 1 + 1) (n + 1 + M (n + 1)) (n + 1 + 1) := aux_sym_5701.mono (aux_sym_5701.aux_decl_289 (j := 0) (aux_sym_5701.aux_decl_256 (Nat.le_add_right _ _))) (by norm_num)
  have b : aux_sym_5701 7 (0 + 1) (n + 1 + M (n + 1)) (M (n + 1) + 1) := aux_sym_5701.aux_decl_289 (j := 0) (aux_sym_5701.aux_decl_256 (Nat.le_add_left _ _))
  have h : aux_sym_5701 7 (0 + 1 + 1 + 1) (n + 1 + M (n + 1)) ((n + 1 + 1) * ((M (n + 1) + 1) * (M (n + 1) + 1))) := aux_sym_5701.mul a (aux_sym_5701.mul b b)
  calc (n + 2) * (M (n + 1) + 1) ^ 2 = (n + 1 + 1) * ((M (n + 1) + 1) * (M (n + 1) + 1)) := by ring
    _ ≤ aux_sym_2532 7 (0 + 1 + 1 + 1) (n + 1 + M (n + 1)) := h
    _ ≤ aux_sym_2532 7 8 (n + 1 + M (n + 1)) := aux_le_lem_2605 le_rfl (by norm_num) le_rfl
    _ ≤ ack 9 (n + 1) := aux_decl_130 fb M0 aux_sym_7035 n
end AuxNs2186.AuxNs3504.W
