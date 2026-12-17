import Proofs.General.Card27
import Proofs.General.LogSqrtLe
import Proofs.General.ExpLogLe13

namespace aux_sym_5167.AuxNs6095
open E AuxNs2379

section auxDef_2810
variable {x y a b : ℕ}
private theorem aux_lem_563 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem aux_lem_194 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem aux_lem_32471 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem aux_lem_398 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := aux_lem_32471 h' hab
  rw [pow_succ]
  omega
private theorem aux_le_lem_44 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := aux_lem_398 h (b := 0) le_rfl (Nat.zero_le a)
end auxDef_2810

private theorem aux_lem_22474 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem aux_le_lem_8958 {k x : ℕ} (hx : 1 ≤ x) (hk : k ≤ 2 ^ x) : aux_sym_4781.AuxNs4956.auxDef_10304 k ≤ 2 ^ (9 * x + 23) := by
  have aux_sym_5555 : k + 2 ≤ 2 ^ (x + 1) := aux_lem_398 hk (show 2 ≤ 2 ^ 1 by norm_num) hx
  have aux_sym_5336 : k + 1 ≤ 2 ^ (x + 1) := aux_le_lem_44 hk
  have c : 16 ≤ 2 ^ 4 := by norm_num
  exact aux_lem_32471 (aux_lem_563 (aux_lem_563 (show 32 ≤ 2 ^ 5 by norm_num) (aux_lem_194 aux_sym_5336 2)) (aux_lem_398 (aux_lem_398
    (aux_lem_563 (aux_lem_563 (show 128 ≤ 2 ^ 7 by norm_num) (aux_lem_194 aux_sym_5555 2)) (aux_lem_194 aux_sym_5555 5)) (aux_lem_563 c (aux_lem_194 aux_sym_5555 5)) (by omega))
    (aux_lem_563 c (aux_lem_194 aux_sym_5336 3)) (by omega))) (by omega)

theorem aux_le_lem_9107 {l : ℕ} (hl : 16 ≤ l) : 4 * l ≤ auxDef_9730 l ∧ 4 * (auxDef_9730 l + 1) ≤ 2 ^ l := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 8 := ⟨l - 8, by omega⟩
  have h := aux_lem_22474 j
  rw [auxDef_9730, show j + 8 - 3 = j + 5 from rfl, pow_add, pow_add]
  omega

theorem aux_le_lem_7311 {l : ℕ} (hl : 16 ≤ l) : auxDef_14221 l ≤ 2 ^ (10 * (l * (auxDef_9730 l + 1))) := by
  obtain ⟨h₁, h₂⟩ := aux_le_lem_9107 hl
  have hN : auxDef_9395 l ≤ 2 ^ (1 + l + l * 2) :=
    aux_lem_563 (show 16 * l + 34 ≤ 2 ^ (1 + l) by rw [pow_add]; omega) (aux_lem_194 (show auxDef_9730 l + 1 ≤ 2 ^ l by omega) 2)
  unfold auxDef_14221 aux_sym_9444.aux_decl_936
  generalize auxDef_9730 l = m at *
  refine aux_lem_32471 (aux_lem_563 (aux_lem_563 (aux_lem_563 (show 2 * (m + 1) + 2 ≤ 2 ^ l by omega) hN)
    ((Nat.factorial_le_pow _).trans (aux_lem_194 (show 2 * m ≤ 2 ^ l by omega) _))) (aux_lem_194 (aux_le_lem_44 hN) _)) ?_
  have : 2 * m ≤ l * m := Nat.mul_le_mul_right m (by omega)
  nlinarith

theorem aux_lem_23 {d P : ℕ} (hP : 2 ≤ P) (hd : d + 1 ≤ P) :
    aux_sym_4781.AuxNs4956.auxDef_10304 (aux_sym_349.aux_sym_5822 d (88 * P) 4 (800 * P) (auxDef_9730 (800 * P)) (auxDef_14221 (800 * P))) ≤
      2 ^ (2 ^ 17 * (P * (auxDef_9730 (800 * P) + 1))) := by
  obtain ⟨h₁, h₂⟩ := aux_le_lem_9107 (show 16 ≤ 800 * P by omega)
  have hκ := aux_le_lem_7311 (show 16 ≤ 800 * P by omega)
  rw [mul_assoc 800] at hκ
  unfold aux_sym_349.aux_sym_5822 aux_sym_349.aux_sym_4230 aux_sym_349.aux_sym_4202
  generalize auxDef_14221 (800 * P) = κ at *
  generalize auxDef_9730 (800 * P) = m at *
  have u : P * 6401 ≤ P * (m + 1) := Nat.mul_le_mul_left P (by omega)
  have h₃ : (3 + d) * (d + 1) ≤ P * (m + 1) := (mul_comm _ _).trans_le (Nat.mul_le_mul hd (by omega))
  have hT := aux_lem_563 (aux_lem_563 (show 8 ≤ 2 ^ 3 by norm_num) (aux_lem_194 (show m + 1 ≤ 2 ^ (800 * P) by omega) 2))
    (aux_lem_22474 (800 * P + 4 + 1))
  have hG := aux_lem_563 (aux_lem_32471 (aux_lem_194 (aux_lem_563 (show 8 ≤ 2 ^ 3 by norm_num) (aux_lem_22474 d)) (d + 1)) h₃) (aux_le_lem_44 hκ)
  have hk := aux_lem_563 (aux_lem_563 (aux_lem_563 (show 100 ≤ 2 ^ 7 by norm_num) (aux_lem_22474 d)) (aux_lem_194 (aux_lem_22474 (88 * P)) 4))
    ((add_comm _ _).trans_le (aux_lem_398 hG hT (by omega)))
  exact aux_lem_32471 (aux_le_lem_8958 (by omega) hk) (by omega)

theorem aux_le_lem_9840 {a s n k P : ℕ} (hP : 2 ≤ P) (hs : s ≤ P) (ha : a ≤ 2 ^ 15 * P ^ 3) (hn : 0 < n)
    (hn' : 4 * n ≤ 2 ^ (800 * P)) (hk : k ≤ 2 ^ (2 ^ 17 * (P * n))) :
    auxDef_10945 auxDef_3990 a s n k ≤ 2 ^ (2 ^ 85 * (P ^ 7 * n ^ 2 * n)) := by
  simp only [auxDef_10945, aux_sym_6479.auxDef_13421, aux_sym_3224, auxDef_10039, aux_sym_6479.auxDef_11267]
  obtain ⟨c, hc, c₁⟩ : ∃ c, (2 * s + 3) * ((4 * s + 2) * a) = c ∧ c ≤ 2 ^ 20 * P ^ 5 := by
    refine ⟨_, rfl, (Nat.mul_le_mul (show _ ≤ 4 * P by omega) (Nat.mul_le_mul (show _ ≤ 8 * P by omega) ha)).trans_eq ?_⟩
    ring
  rw [hc]
  have aux_sym_1545 : n ≤ 2 ^ (800 * P) := by omega
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P hn
  have h_step_36518 : P * n ≤ P * n * P := Nat.le_mul_of_pos_right _ (by omega)
  have aux_sym_7587 := aux_lem_194 hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (2 ^ 21 * (P * n)) :=
    aux_lem_32471 (aux_lem_398 (aux_lem_563 (show 2 ≤ 2 ^ 1 by norm_num) (aux_lem_563 (show 1000 ≤ 2 ^ 10 by norm_num) aux_sym_7587))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) ≤ 2 ^ (2 ^ 45 * (P ^ 7 * n ^ 2)) := by
    have h₁ : (4 * s + 14) * (c * n) ≤ 11 * 2 ^ 20 * (P * n * P ^ 5) :=
      (Nat.mul_le_mul (show _ ≤ 11 * P by omega) (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    have h₂ : P * n ≤ P * n * P ^ 5 := Nat.le_mul_of_pos_right _ (by positivity)
    have h₃ : (4 * s + 14) * (c * n) + 10 * (s + 2) ≤ 2 ^ 24 * (P * n * P ^ 5) := by omega
    exact aux_lem_32471 (aux_lem_194 hX _) ((Nat.mul_le_mul_left _ h₃).trans_eq (by ring))
  have hE : auxDef_9770 s (1000 * k ^ 8) ≤ 2 ^ (2 ^ 25 * (P * n * P)) :=
    aux_lem_32471 (aux_lem_194 hX _) ((Nat.mul_le_mul_left _ (show 4 * s + 12 ≤ 16 * P by omega)).trans_eq (by ring))
  have aux_sym_5737 : 0 < P ^ 7 * n ^ 2 := by positivity
  have hD : logDef_136 c n (auxDef_9770 s (1000 * k ^ 8)) ≤ 2 ^ (2 ^ 49 * (P ^ 7 * n ^ 2)) := by
    have hb := aux_lem_563 (c₁.trans (aux_lem_563 (le_refl (2 ^ 20)) (aux_lem_194 (aux_lem_22474 P) 5))) aux_sym_1545
    have hd : logSqrtDef_11 (c * n) ^ 2 ≤ 2 ^ 13 * P :=
      (aux_le_lem_588 (aux_lem_563 (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 2 ^ 10 * P := by
      have := (Nat.log_mono_right (b := 2) aux_sym_1545).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : c * (Nat.log 2 n + 2) * n ^ 2 * logSqrtDef_11 (c * n) ^ 2 ≤ 2 ^ 43 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul c₁ hl)) hd).trans_eq (by ring)
    have h₂ := aux_lem_32471 (b := 2 ^ 28 * (P * n * P)) (aux_lem_563 (aux_lem_563 (aux_lem_563 (aux_lem_563 (show 128 ≤ 2 ^ 7 by norm_num)
      (aux_lem_194 aux_sym_1545 3)) (hd.trans (aux_lem_22474 _))) (aux_lem_194 hb 4)) (aux_lem_194 hE 4)) (by omega)
    have h₃ : 2 ^ 28 * (P * n * P) * (c * n) ≤ 2 ^ 48 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    exact aux_lem_32471 (aux_lem_563 (aux_lem_563 (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁)) (aux_lem_194 h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) = R at hR ⊢
  generalize logDef_136 c n (auxDef_9770 s (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 7 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  have w₂ : P * n ≤ P ^ 7 * n ^ 2 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) P) (Nat.le_self_pow two_ne_zero n)
  generalize P ^ 7 * n ^ 2 = W at *
  have hQ := aux_lem_32471 (b := 2 ^ 62 * W) (aux_lem_563 (aux_lem_194 (aux_lem_563 (show 100 ≤ 2 ^ 7 by norm_num)
    (aux_lem_194 (aux_lem_563 (aux_le_lem_44 hR) (aux_lem_194 hD 2)) 3)) 200) (aux_lem_194 (show 3 ≤ 2 ^ 2 by norm_num) (100 * n ^ 2))) (by omega)
  have hL : auxDef_3990 n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 83 * (W * n)) :=
    aux_lem_32471 (aux_lem_194 hQ _) ((Nat.mul_le_mul_left _ (aux_le_lem_8880 hn)).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W hn
  exact aux_lem_32471 (aux_lem_194 (aux_lem_563 (aux_lem_563 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) aux_sym_7587) (aux_le_lem_44 (aux_lem_563 (aux_le_lem_44 hL) hR))) 2)
    (by omega)

theorem aux_lem_3052 : auxDef_5251 := by
  intro d t
  obtain ⟨P, aux_sym_2418⟩ : ∃ P, P = 2 ^ d * (t + 2) := ⟨_, rfl⟩
  have el : aux_sym_349.aux_sym_9989 4 d t = 800 * P := by rw [aux_sym_349.aux_sym_9989, aux_sym_2418]; ring
  have aux_sym_5656 : aux_sym_349.aux_sym_9056 d t = 88 * P := by rw [aux_sym_349.aux_sym_9056, aux_sym_2418]; ring
  have hd : 2 * (d + 1) ≤ P := aux_sym_2418 ▸ (mul_comm _ _).trans_le (Nat.mul_le_mul Nat.lt_two_pow_self (by omega))
  have hk := aux_lem_23 (d := d) (P := P) (by omega) (by omega)
  obtain ⟨-, hn⟩ := aux_le_lem_9107 (show 16 ≤ 800 * P by omega)
  have ha : (17 + 3 * (88 * P) ^ 2) * d ≤ 2 ^ 15 * P ^ 3 := by
    have : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact (Nat.mul_le_mul (show _ ≤ 2 ^ 15 * P ^ 2 by rw [mul_pow]; omega) (show d ≤ P by omega)).trans_eq (by ring)
  have hB := aux_le_lem_9840 (s := d + 1) (n := auxDef_9730 (800 * P) + 1) (by omega) (by omega) ha (Nat.succ_pos _) hn hk
  simp only [auxDef_4400, auxDef_3927, auxDef_13322, auxDef_6295, auxDef_12660, aux_sym_349.aux_sym_5446, aux_sym_4781.AuxNs3872.auxDef_4765, aux_sym_4781.AuxNs3872.auxDef_12330, el, aux_sym_5656]
  rw [mul_assoc 2500, ← aux_sym_2418]
  generalize auxDef_10945 auxDef_3990 _ _ _ _ = B at hB ⊢
  generalize aux_sym_4781.AuxNs4956.auxDef_10304 _ = k at hk ⊢
  have n0 : 0 < auxDef_9730 (800 * P) + 1 := Nat.succ_pos _
  generalize auxDef_9730 (800 * P) + 1 = n at *
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P n0
  have w : P * n ≤ P ^ 7 * n ^ 2 * n :=
    Nat.mul_le_mul_right n ((Nat.le_self_pow (by norm_num) P).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have aux_sym_1545 : n ≤ 2 ^ (800 * P) := by omega
  have top : 2 ^ 86 * (P ^ 7 * n ^ 2 * n) ≤ 2 ^ (2500 * P) :=
    aux_lem_32471 (aux_lem_563 (le_refl (2 ^ 86)) (aux_lem_563 (aux_lem_563 (aux_lem_194 (aux_lem_22474 P) 7) (aux_lem_194 aux_sym_1545 2)) aux_sym_1545)) (by omega)
  generalize P ^ 7 * n ^ 2 * n = V at *
  have c : 100 ≤ 2 ^ 7 := by norm_num
  have hC := aux_lem_563 (aux_lem_22474 (88 * P)) (aux_lem_563 c ((add_comm _ _).trans_le (aux_lem_398
    (aux_lem_563 (aux_lem_22474 (d + 1)) (aux_lem_194 (aux_lem_22474 (88 * P)) 4)) (aux_lem_563 c (aux_lem_194 (aux_lem_22474 (d + 1)) 3)) (by omega))))
  have h₁ := (add_comm _ _).trans_le (aux_lem_398 hB hC (by omega))
  have h₂ := (add_comm _ _).trans_le (aux_lem_398 (aux_lem_563 (aux_le_lem_44 hB) hk) h₁ (by omega))
  exact aux_lem_32471 (aux_le_lem_44 h₂) (le_trans (by omega) top)

end aux_sym_5167.AuxNs6095
