import Proofs.MvPolynomial.MvpolyNnrealCard2
import Proofs.General.AuxLemmas608

namespace aux_sym_5167.AuxStruct14
open E aux_sym_349 E.AuxNs6786

theorem aux_le_lem_9229 (n : ℕ) : aux_sym_5477 2000 n ≤ 2 ^ (12 * n + 48) := by
  have hP : n < 2 ^ n := Nat.lt_two_pow_self
  have hQ : 1755 ^ n ≤ 2 ^ (11 * n) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
  have hPQ : 2 ^ n ≤ 2 ^ (11 * n) := Nat.pow_le_pow_right two_pos (by omega)
  have hP1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have e : 2 ^ (12 * n + 48) = 2 ^ 48 * (2 ^ n * 2 ^ (11 * n)) := by ring
  have hm : max (max n 10) 2000 ≤ n + 2000 := by omega
  have hB : aux_sym_2422 2000 n ≤ 2023 * 2 ^ (11 * n) := by unfold aux_sym_2422 aux_sym_5687; omega
  have hC : aux_sym_4221 2000 n ≤ aux_sym_2422 2000 n * aux_sym_3954 n + (100 * n + 610) := by unfold aux_sym_4221; omega
  unfold aux_sym_5477
  rw [e]
  have hc : aux_sym_3954 n = 1729 * 2 ^ n := rfl
  rw [hc] at hC ⊢
  generalize aux_sym_2422 2000 n = B at *
  generalize 2 ^ n = P at *
  generalize 2 ^ (11 * n) = Q at *
  nlinarith

variable {y : ℕ} (hy : 20 ≤ y)
include hy

theorem aux_lem_8830 {a : ℕ} (ha : a ≤ 2 ^ y) : AuxNs1162 0 y 6 (200 * aux_sym_5477 2000 a ^ 2) := by
  have h1 : 200 * aux_sym_5477 2000 a ^ 2 ≤ 2 ^ (24 * a + 104) := by
    calc 200 * aux_sym_5477 2000 a ^ 2 ≤ 2 ^ 8 * (2 ^ (12 * a + 48)) ^ 2 := 
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (aux_le_lem_9229 a) 2)
      _ = 2 ^ (24 * a + 104) := by ring
  have h_step_41701 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
  have e : 2 ^ (y + 6) = 64 * 2 ^ y := by ring
  have h2 : 24 * a + 104 ≤ 2 ^ (y + 6) := by omega
  exact h1.trans (Nat.pow_le_pow_right two_pos h2)

theorem aux_lem_27036 {a : ℕ} (ha : a ^ 2 ≤ 2 ^ y) : AuxNs1162 0 y 3 (3 ^ (a ^ 2 + a + 8)) := by
  have h1 : 3 ^ (a ^ 2 + a + 8) ≤ 2 ^ (2 * (a ^ 2 + a + 8)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have h_step_41701 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
  have e : 2 ^ (y + 3) = 8 * 2 ^ y := by ring
  have aux_sym_9233 : a ≤ a ^ 2 := by nlinarith
  have h2 : 2 * (a ^ 2 + a + 8) ≤ 2 ^ (y + 3) := by omega
  exact h1.trans (Nat.pow_le_pow_right two_pos h2)

theorem aux_lem_32122 {a k : ℕ} (ha : a ^ 2 ≤ 2 ^ y) (hk : AuxNs1162 1 y 0 k) :
    AuxNs1162 1 y 6 (auxDef_11267 a k) := by
  have n := @aux_lem_2205 1 y hy
  unfold auxDef_11267
  exact ((((n 2).mul hk).add (n 2)).aux_lem_612 (aux_lem_27036 hy ha)).mono (c' := 6) (by decide)

theorem aux_lem_29463 {a K : ℕ} (ha : a ≤ 2 ^ y) (hK : AuxNs1162 1 y 0 K) : AuxNs1162 1 y 80 (aux_sym_5792.aux_decl_712 (a ^ 2) a K) := by
  have n₀ := @aux_lem_2205 0 y hy
  have n := @aux_lem_2205 1 y hy
  have A : AuxNs1162 0 y 0 a := aux_lem_13695 ha
  have b₀ := A.pow 2
  have b := b₀.up
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).aux_lem_612 b₀)).mul hK).add (n 1)))).mono (c' := 20) (by decide)
  have Ab := (((n 4).mul A.up).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).aux_lem_612 ((n₀ 25).add b₀)).mul (E.aux_lem_612 (b₀.add (n₀ 2)))).aux_lem_612 ((n₀ 8).mul (A.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul A.up).mul H).mul b).mul (E.pow 3)).mul (Ab.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul A.up).mul (E.pow 3)).mul Ab).mul (Y.aux_lem_612 ((n₀ 2).mul b₀))).add (n 100)).mono
    (by decide)

theorem aux_lem_8880 {a m : ℕ} (ha : a ≤ 2 ^ y) (hm : AuxNs1162 1 y 0 m) : AuxNs1162 1 y 8 (AuxStruct286.aux_sym_10695 a m) := by
  have n := @aux_lem_2205 1 y hy
  unfold AuxStruct286.aux_sym_10695
  exact (((n 100).mul (hm.pow 3)).aux_lem_612 (aux_lem_8830 hy ha)).mono (c' := 8) (by decide)

theorem aux_lem_21854 {a k : ℕ} (ha : a ≤ 2 ^ y) (hk : AuxNs1162 1 y 0 k) : AuxNs1162 1 y 96 (AuxStruct286.auxDef_4038 a k) := by
  have n := @aux_lem_2205 1 y hy
  have K := ((n 20).mul (hk.pow 4)).mono (c' := 6) (by decide)
  have D := (aux_lem_29463 (le_add_right hy) (ha.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right y 6)))
    K.aux_sym_4025).aux_lem_17334
  have m := (((n 2).mul hk).mul D).mono (c' := 88) (by decide)
  have P := (aux_lem_8880 (le_add_right hy) (ha.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right y 88)))
    m.aux_sym_4025).aux_lem_17334
  unfold AuxStruct286.auxDef_4038
  exact P.mono (by decide)

theorem aux_lem_33164 {a k : ℕ} (ha : a ^ 2 ≤ 2 ^ y) (hk : AuxNs1162 1 y 0 k) :
    AuxNs1162 1 y 106 (aux_sym_3224 AuxStruct286.auxDef_4038 a k) := by
  have n := @aux_lem_2205 1 y hy
  have T := aux_lem_32122 hy ha hk
  have h5 : 5 * a ^ 2 ≤ 2 ^ (y + 6) := by
    have e : 2 ^ (y + 6) = 64 * 2 ^ y := by ring
    omega
  have M := (aux_lem_21854 (le_add_right hy) h5 T.aux_sym_4025).aux_lem_17334
  unfold aux_sym_3224
  exact ((M.add (n 1)).mul T).mono (by decide)

theorem aux_lem_3605 {a k : ℕ} (ha : a ^ 4 ≤ 2 ^ y) (hk : AuxNs1162 1 y 0 k) : AuxNs1162 1 y 122 (auxDef_10945 a k) := by
  have n := @aux_lem_2205 1 y hy
  have K := ((n 1000).mul (hk.pow 8)).mono (c' := 10) (by decide)
  have aux_sym_10106 : (6 * a ^ 2) ^ 2 ≤ 2 ^ (y + 10) := by
    have e : (6 * a ^ 2) ^ 2 = 36 * (a ^ 2 * a ^ 2) := by ring
    have aux_sym_755 : a ^ 4 = a ^ 2 * a ^ 2 := by ring
    have h_step_41701 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
    have e' : 2 ^ (y + 10) = 1024 * 2 ^ y := by ring
    rw [e, e']
    rw [aux_sym_755] at ha
    linarith
  have L := (aux_lem_33164 (le_add_right hy) aux_sym_10106 K.aux_sym_4025).aux_lem_17334
  have A := ((n (10 ^ 4)).mul (hk.pow 8)).mono (c' := 10) (by decide)
  have B := ((A.mul (L.add (n 1))).pow 2).mono (c' := 122) (by decide)
  exact B

omit hy in
theorem aux_lem_17463 (h : auxDef_9273) : AuxNs6786 := by
  intro d t
  obtain ⟨-, hs, -, aux_sym_5944⟩ := h d t
  obtain ⟨y, aux_sym_5223⟩ : ∃ y, y = 4 * aux_sym_9989 AuxNs306.aux_decl_149 d t + 32 := ⟨_, rfl⟩
  have el : aux_sym_9989 AuxNs306.aux_decl_149 d t = 8800 * (2 ^ d * (t + 2)) := by rw [aux_sym_9989, AuxNs306.aux_eq_lem_6356]; ring
  have aux_sym_5656 : aux_sym_9056 d t = 88 * (2 ^ d * (t + 2)) := by rw [aux_sym_9056]; ring
  have hP : 2 ^ d ≤ 2 ^ d * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdP : d < 2 ^ d := Nat.lt_two_pow_self
  have hy : 20 ≤ y := by omega
  have h_step_18595 : 2 ^ (aux_sym_9989 AuxNs306.aux_decl_149 d t + 11) ≤ 2 ^ y := Nat.pow_le_pow_right two_pos (by omega)
  have hll : aux_sym_9989 AuxNs306.aux_decl_149 d t < 2 ^ (aux_sym_9989 AuxNs306.aux_decl_149 d t + 11) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have h_step_6837 : aux_sym_16 d t ^ 4 ≤ 2 ^ y := by
    calc aux_sym_16 d t ^ 4 ≤ (2 ^ (aux_sym_9989 AuxNs306.aux_decl_149 d t + 8)) ^ 4 := Nat.pow_le_pow_left hs 4
      _ = 2 ^ (4 * aux_sym_9989 AuxNs306.aux_decl_149 d t + 32) := by ring
      _ = 2 ^ y := by rw [aux_sym_5223]
  have h_step_21241 : 8 * aux_sym_16 d t ≤ 2 ^ y := by
    have e : 2 ^ (aux_sym_9989 AuxNs306.aux_decl_149 d t + 11) = 8 * 2 ^ (aux_sym_9989 AuxNs306.aux_decl_149 d t + 8) := by ring
    omega
  have Z : AuxNs1162 1 y 0 (size d t) :=
    aux_sym_5944.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h_step_21241))
  have B := aux_lem_3605 hy h_step_6837 Z
  have R : AuxNs1162 0 y 0 (aux_sym_9056 d t) := aux_lem_13695 (by rw [Nat.add_zero]; omega)
  have D : AuxNs1162 0 y 0 d := aux_lem_13695 (by rw [Nat.add_zero]; omega)
  have n₀ := @aux_lem_2205 0 y hy
  have one := @aux_lem_2205 1 y hy 1
  have C : AuxNs1162 0 y 20 (aux_sym_9056 d t * F.auxDef_4394 d (aux_sym_9056 d t)) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono
      (by decide)
  have X : auxDef_9218 d t + 1 ≤ aux_sym_4157.aux_sym_8097 3 (y + 132) :=
    ((((C.up.add B).add ((B.add one).mul Z)).add one).add one).mono (c' := 132) (by decide)
  have aux_sym_6595 : 10 ^ 5 * 2 ^ d * (t + 2) = 100000 * (2 ^ d * (t + 2)) := by ring
  calc auxDef_9218 d t < auxDef_9218 d t + 1 := Nat.lt_succ_self _
    _ ≤ aux_sym_4157.aux_sym_8097 3 (y + 132) := X
    _ ≤ aux_sym_4157.aux_sym_8097 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1) := aux_lem_28060 3 (by rw [aux_sym_6595]; omega)

end aux_sym_5167.AuxStruct14
