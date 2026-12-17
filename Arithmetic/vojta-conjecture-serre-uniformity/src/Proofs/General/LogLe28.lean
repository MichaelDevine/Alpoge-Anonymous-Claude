import Proofs.Sheaf.SheafNumberFieldDerivation
import Proofs.Derivation.DerivationMvpolyMatrixLe3

namespace aux_sym_5167.AuxNs2703.AuxNs6695
open aux_sym_5167.V.AuxNs1303

theorem aux_le_lem_1571 (n : ℕ) : 2 * n ≤ 2 ^ n := by
  rcases n with _ | n
  · simp
  · have h : n < 2 ^ n := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

theorem aux_le_lem_3890 (g : ℕ) : auxDef_13656 g ≤ aux_decl_128 g := by
  have h : auxDef_13656 g < 2 ^ auxDef_13656 g := Nat.lt_two_pow_self
  show auxDef_13656 g ≤ 2 ^ (auxDef_13656 g + 1)
  rw [pow_succ]
  omega

theorem aux_le_lem_1099 (g : ℕ) : (aux_sym_217 g + aux_sym_4185 (g + 1) 2) ^ 2 ≤ auxDef_13656 g := by
  show _ ≤ 2 ^ 2 ^ (aux_sym_217 g + aux_sym_4185 (g + 1) 2)
  generalize aux_sym_217 g + aux_sym_4185 (g + 1) 2 = U
  have h1 : U ≤ 2 ^ U := Nat.lt_two_pow_self.le
  calc U ^ 2 ≤ (2 ^ U) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 2 ^ (U * 2) := (pow_mul 2 U 2).symm
    _ ≤ 2 ^ 2 ^ U := Nat.pow_le_pow_right two_pos (by have := aux_le_lem_1571 U; omega)

theorem aux_le_lem_1576 (g : ℕ) : g + 1 + aux_sym_4185 (g + 1) 4 ≤ aux_decl_128 g ∧ aux_sym_217 g + aux_sym_4185 (g + 1) 3 ≤ aux_decl_128 g ∧
    g + 2 + aux_sym_4185 (g + 1) 1 + aux_sym_4185 (g + 1) 1 ≤ aux_decl_128 g ∧ g + 1 + aux_sym_4185 (g + 1) 1 ≤ aux_sym_217 g := by
  have hU := (aux_le_lem_1099 g).trans (aux_le_lem_3890 g)
  have hc : ∀ k, aux_sym_4185 (g + 1) k = (1000 * (g + 2)) ^ k := fun k => rfl
  have hl : aux_sym_217 g = 10 ^ 10 * (g + 2) ^ 2 := rfl
  rw [hc, hl] at hU
  rw [hc, hc, hc, hl]
  rw [pow_one]
  generalize aux_decl_128 g = r at hU
  generalize hx : g + 2 = x at hU ⊢
  have hd : g + 1 + 1000 * x ≤ 10 ^ 10 * x ^ 2 :=
    calc g + 1 + 1000 * x ≤ 1001 * x := by omega
      _ ≤ 10 ^ 10 * x := Nat.mul_le_mul_right x (by norm_num)
      _ ≤ 10 ^ 10 * x ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero x)
  have hq : x ≤ 10 ^ 10 * x ^ 2 := by omega
  have aux_sym_4030 : (1000 * x) ^ 3 ≤ (1000 * x) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_24143 : 1000 * x ≤ (1000 * x) ^ 2 := Nat.le_self_pow two_ne_zero _
  have h4 : (1000 * x) ^ 4 = ((1000 * x) ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h4] at aux_sym_4030 ⊢
  generalize (1000 * x) ^ 3 = aux_sym_838 at aux_sym_4030 ⊢
  generalize (1000 * x) ^ 2 = p at h_step_24143 aux_sym_4030 hU ⊢
  generalize 10 ^ 10 * x ^ 2 = q at hq hd hU ⊢
  generalize 1000 * x = y at h_step_24143 hd ⊢
  have hsq : (q + p) ^ 2 = q * q + 2 * (q * p) + p * p := by ring
  have h_step_55426 : q ≤ q * q := Nat.le_mul_self q
  have hpq : p ≤ q * p := Nat.le_mul_of_pos_left p (by omega)
  rw [sq] at aux_sym_4030
  rw [hsq] at hU
  refine ⟨?_, ?_, ?_, hd⟩
  · rw [sq]; linarith
  · linarith
  · linarith

theorem aux_le_lem_5395 {g m : ℕ} (hm : m ≤ g) : (size (aux_sym_217 g) + 2) ^ (m + 3) ≤ auxDef_13656 g := by
  have hc : g + 3 ≤ aux_sym_4185 (g + 1) 2 :=
    calc g + 3 ≤ 1000 * (g + 1 + 1) := by omega
      _ ≤ (1000 * (g + 1 + 1)) ^ 2 := Nat.le_self_pow two_ne_zero _
  have aux_sym_514 := aux_le_lem_1571 (aux_sym_4185 (g + 1) 2)
  show (2 ^ 2 ^ aux_sym_217 g + 2) ^ (m + 3) ≤ 2 ^ 2 ^ (aux_sym_217 g + aux_sym_4185 (g + 1) 2)
  generalize aux_sym_4185 (g + 1) 2 = c at hc aux_sym_514
  generalize aux_sym_217 g = L
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hS : 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
    have : 2 ^ 1 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos hL
    rw [pow_succ]
    omega
  calc (2 ^ 2 ^ L + 2) ^ (m + 3) ≤ (2 ^ (2 ^ L + 1)) ^ (m + 3) := Nat.pow_le_pow_left hS _
    _ = 2 ^ ((2 ^ L + 1) * (m + 3)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ 2 ^ (L + c) := by
      refine Nat.pow_le_pow_right two_pos ?_
      rw [pow_add]
      calc (2 ^ L + 1) * (m + 3) ≤ (2 * 2 ^ L) * (g + 3) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 ^ L * (2 * (g + 3)) := by ring
        _ ≤ 2 ^ L * 2 ^ c := Nat.mul_le_mul_left _ (by omega)

theorem aux_le_lem_6501 (g n : ℕ) : auxDef_13656 g ≤ logDef_55 g n := Nat.le_add_right _ _

theorem aux_le_lem_9617 (g n : ℕ) : 2 ^ (aux_sym_217 g + aux_sym_4185 (g + 1) 2) ≤ logDef_55 g n := by
  have h : 2 ^ (aux_sym_217 g + aux_sym_4185 (g + 1) 2) < 2 ^ 2 ^ (aux_sym_217 g + aux_sym_4185 (g + 1) 2) := Nat.lt_two_pow_self
  exact h.le.trans (aux_le_lem_6501 g n)

theorem aux_le_lem_8126 (g : ℕ) : g ≤ size (aux_sym_217 g) := by
  have h := (aux_le_lem_1576 g).2.2.2
  exact (show g ≤ aux_sym_217 g by omega).trans (aux_le_lem_131 _)

theorem aux_le_lem_1535 {g s x : ℕ} (hs : s ≤ g) (hx : x ≤ 2 ^ auxDef_13656 g) : s + x ≤ aux_decl_128 g := by
  have h1 := (aux_le_lem_1576 g).2.2.2
  have h2 := aux_le_lem_1099 g
  have h3 : aux_sym_217 g ≤ (aux_sym_217 g + aux_sym_4185 (g + 1) 2) ^ 2 :=
    (Nat.le_add_right _ _).trans (Nat.le_self_pow two_ne_zero _)
  have h4 : auxDef_13656 g < 2 ^ auxDef_13656 g := Nat.lt_two_pow_self
  show s + x ≤ 2 ^ (auxDef_13656 g + 1)
  rw [pow_succ]
  omega

theorem aux_le_lem_7301 {g s m : ℕ} (hs : s ≤ g) (hm : m ≤ g) : s + s ^ m ≤ aux_decl_128 g := by
  refine aux_le_lem_1535 hs ?_
  have hg := aux_le_lem_8126 g
  calc s ^ m ≤ (size (aux_sym_217 g) + 2) ^ m := Nat.pow_le_pow_left (by omega) m
    _ ≤ (size (aux_sym_217 g) + 2) ^ (m + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ auxDef_13656 g := aux_le_lem_5395 hm
    _ ≤ 2 ^ auxDef_13656 g := Nat.lt_two_pow_self.le

theorem aux_sym_2127 (g n : ℕ) : (n + 1) * size (g + 1 + aux_sym_4185 (g + 1) 3) ≤ 2 ^ logDef_55 g n := by
  have hA : g + 1 + aux_sym_4185 (g + 1) 3 ≤ 2 ^ (aux_sym_217 g + aux_sym_4185 (g + 1) 2) := by
    have hU : 3003 * (g + 2) ≤ aux_sym_217 g + aux_sym_4185 (g + 1) 2 := by
      show 3003 * (g + 2) ≤ 10 ^ 10 * (g + 2) ^ 2 + (1000 * (g + 2)) ^ 2
      generalize g + 2 = x
      have h2 : x ≤ x ^ 2 := Nat.le_self_pow two_ne_zero x
      ring_nf
      omega
    calc g + 1 + aux_sym_4185 (g + 1) 3 ≤ (1001 * (g + 2)) ^ 3 := by
          show g + 1 + (1000 * (g + 2)) ^ 3 ≤ _
          generalize hx : g + 2 = x
          have h3 : x ≤ x ^ 3 := Nat.le_self_pow (by norm_num) x
          ring_nf
          omega
      _ ≤ (2 ^ (1001 * (g + 2))) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
      _ = 2 ^ (1001 * (g + 2) * 3) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (aux_sym_217 g + aux_sym_4185 (g + 1) 2) :=
        Nat.pow_le_pow_right two_pos (by rw [show 1001 * (g + 2) * 3 = 3003 * (g + 2) by ring]; exact hU)
  have hn : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hs : size (g + 1 + aux_sym_4185 (g + 1) 3) ≤ 2 ^ auxDef_13656 g := by
    show 2 ^ 2 ^ (g + 1 + aux_sym_4185 (g + 1) 3) ≤ 2 ^ 2 ^ 2 ^ (aux_sym_217 g + aux_sym_4185 (g + 1) 2)
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hA)
  show _ ≤ 2 ^ (auxDef_13656 g + (Nat.log 2 (n + 1) + 1))
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul hs hn.le

end aux_sym_5167.AuxNs2703.AuxNs6695
