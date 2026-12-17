import Proofs.WittVector.WittNumberFieldPlaceDefs3

namespace aux_sym_5167.AuxNs1036.AuxNs2894
open Fintype (card)

abbrev AuxNs4230 (s r W : ℕ) : Type :=
  Fin 3 × Bool × ((Fin s ⊕ Fin r) → Fin (2 * W + 1)) × (Fin s ⊕ Fin r) × (Fin (s + 1) → Equiv.Perm (Fin (s + r)))

def AuxNs4230.aux_sym_203 {s r W : ℕ} (c : AuxNs4230 s r W) (l : Fin s ⊕ Fin r) : ℤ :=
  if c.1 = 0 then 0 else ((c.2.2.1 l : ℕ) : ℤ) - W

def AuxNs4230.kind {s r W : ℕ} (c : AuxNs4230 s r W) : Fin 3 :=
  if c.1 = 1 ∧ c.aux_sym_203 c.2.2.2.1 = 0 then 2 else c.1

def AuxNs4230.aux_sym_16 {s r W : ℕ} (c : AuxNs4230 s r W) : AuxNs38 (Fin s ⊕ Fin r) :=
  ⟨c.kind, c.2.1, c.aux_sym_203, c.2.2.2.1⟩

theorem AuxNs4230.aux_lem_32870 {s r W : ℕ} (c : AuxNs4230 s r W) : c.aux_sym_16.auxDef_3529 W := by
  refine ⟨fun l => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [aux_sym_16, aux_sym_203]
    split_ifs
    · simp
    · have := (c.2.2.1 l).isLt
      omega
  · funext l
    simp only [aux_sym_16, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · simp [aux_sym_203, h]
  · simp only [aux_sym_16, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · intro h0
      exact h' ⟨h, h0⟩

theorem card_eq_lem_152 (s r W : ℕ) :
    card (AuxNs4230 s r W) = 3 * (2 * ((2 * W + 1) ^ (s + r) * ((s + r) * (s + r).factorial ^ (s + 1)))) := by
  simp only [AuxNs4230, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_sum]

private theorem aux_le_lem_663 (K : ℕ) (hK : 2 ≤ K) : 6 * K ≤ 4 ^ (2 * K - 2) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 2 * (n + 1) - 2 = (2 * n - 2) + 2 := by omega
    rw [h, pow_add]
    omega

theorem card_le_lem_187 {K s r W : ℕ} (hs : 0 < s) (hK : s + r ≤ K) (hW : (K + 1) ^ K ≤ W) :
    card (AuxNs4230 s r W) ≤ (W + 2) ^ (4 * K) := by
  rw [card_eq_lem_152]
  rcases Nat.lt_or_ge K 2 with h1 | h2
  · obtain rfl : s = 1 := by omega
    obtain rfl : r = 0 := by omega
    obtain rfl : K = 1 := by omega
    norm_num
    nlinarith [Nat.zero_le W, sq_nonneg (W + 2), Nat.zero_le (W * W), Nat.zero_le (W * W * W)]
  · set n := s + r
    set A := W + 2
    have hA1 : 1 ≤ A := by omega
    have hKA : (K + 1) ^ K ≤ A := by omega
    have hfac : n.factorial ≤ A :=
      (Nat.factorial_le hK).trans ((Nat.factorial_le_pow K).trans
        ((Nat.pow_le_pow_left (by omega) K).trans hKA))
    have htwo : 2 ^ K ≤ A := (Nat.pow_le_pow_left (by omega) K).trans hKA
    have hbase : (2 * W + 1) ^ n ≤ A ^ (K + 1) := by
      calc (2 * W + 1) ^ n ≤ (2 * A) ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ (2 * A) ^ K := Nat.pow_le_pow_right (by omega) hK
        _ = 2 ^ K * A ^ K := mul_pow 2 A K
        _ ≤ A * A ^ K := Nat.mul_le_mul_right _ htwo
        _ = A ^ (K + 1) := by ring
    have h_step_3546 : n.factorial ^ (s + 1) ≤ A ^ (K + 1) :=
      (Nat.pow_le_pow_left hfac _).trans (Nat.pow_le_pow_right hA1 (by omega))
    have aux_sym_10106 : 6 * K ≤ A ^ (2 * K - 2) :=
      (aux_le_lem_663 K h2).trans (Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by norm_num) h2).trans htwo) _)
    calc 3 * (2 * ((2 * W + 1) ^ n * (n * n.factorial ^ (s + 1))))
        = 6 * n * ((2 * W + 1) ^ n * n.factorial ^ (s + 1)) := by ring
      _ ≤ 6 * K * (A ^ (K + 1) * A ^ (K + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 hK) (Nat.mul_le_mul hbase h_step_3546)
      _ ≤ A ^ (2 * K - 2) * (A ^ (K + 1) * A ^ (K + 1)) := Nat.mul_le_mul_right _ aux_sym_10106
      _ = A ^ (4 * K) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega

end aux_sym_5167.AuxNs1036.AuxNs2894
