import Proofs.Computability.Computable138
import Proofs.General.AuxLemmas1320

namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs6095

section auxDef_2810
variable {x y a b : ℕ}
private theorem aux_lem_563 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem aux_lem_194 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem aux_lem_32471 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right
    two_pos hab)
private theorem aux_lem_398 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := aux_lem_32471 h' hab
  rw [pow_succ]
  omega
private theorem aux_le_lem_44 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := aux_lem_398 h (b := 0) le_rfl
    (Nat.zero_le a)
end auxDef_2810

private theorem aux_lem_22474 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem aux_le_lem_6981 {n k P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n) (aux_sym_1545 : n ≤ 2 ^ (5 * P))
    (hk : k ≤ 2 ^ (45 * (P * n))) : auxDef_10945 auxDef_3990 3 2 n k ≤ 2 ^ (2 ^ 51 * (P ^ 2 * n ^ 2 *
        n)) := by
  simp only [auxDef_10945, aux_sym_6479.auxDef_13421, aux_sym_3224, auxDef_10039, aux_sym_6479.auxDef_11267]
  rw [show (2 * 2 + 3) * ((4 * 2 + 2) * 3) = 210 from rfl]
  have u : 26 * P ≤ P * n := by nlinarith
  have v : 3 * (P * n * n) ≤ P ^ 2 * n ^ 2 := by nlinarith [Nat.zero_le (P * n * n)]
  have v' : P * n ≤ P * n * n := Nat.le_mul_of_pos_right _ (by omega)
  have aux_sym_7587 := aux_lem_194 hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (361 * (P * n)) :=
    aux_lem_32471 (aux_lem_398 (aux_lem_563 (show 2 ≤ 2 ^ 1 by norm_num) (aux_lem_563 (show 1000 ≤ 2 ^ 10 by norm_num) aux_sym_7587))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) ≤ 2 ^ (1668542 *
      (P * n * n)) :=
    aux_lem_32471 (aux_lem_194 hX _) ((Nat.mul_le_mul_left _ (show _ ≤ 4622 * n by omega)).trans_eq (by ring))
  have hE : auxDef_9770 2 (1000 * k ^ 8) ≤ 2 ^ (7220 * (P * n)) := aux_lem_32471 (aux_lem_194 hX _) (by omega)
  have hD : logDef_136 210 n (auxDef_9770 2 (1000 * k ^ 8)) ≤ 2 ^ (2130000 * (P ^ 2 * n ^ 2))
      := by
    have hb := aux_lem_563 (show 210 ≤ 2 ^ 8 by norm_num) aux_sym_1545
    have hd : logSqrtDef_11 (210 * n) ^ 2 ≤ 78 * P :=
      (aux_le_lem_588 (aux_lem_563 (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 6 * P := by
      have := (Nat.log_mono_right (b := 2) aux_sym_1545).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : 210 * (Nat.log 2 n + 2) * n ^ 2 * logSqrtDef_11 (210 * n) ^ 2 ≤ 98280 * (P ^ 2 * n ^ 2)
        :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)) hd).trans_eq (by ring)
    have h₂ := aux_lem_32471 (b := 28890 * (P * n)) (aux_lem_563 (aux_lem_563 (aux_lem_563 (aux_lem_563 (show 128 ≤ 2 ^ 7 by
        norm_num)
      (aux_lem_194 aux_sym_1545 3)) (hd.trans (aux_lem_22474 _))) (aux_lem_194 hb 4)) (aux_lem_194 hE 4)) (by omega)
    have h₃ : 28890 * (P * n) * (210 * n) = 6066900 * (P * n * n) := by ring
    exact aux_lem_32471 (aux_lem_563 (aux_lem_563 (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁))
        (aux_lem_194 h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) = R at hR ⊢
  generalize logDef_136 210 n (auxDef_9770 2 (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 2 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  generalize P ^ 2 * n ^ 2 = W at *
  have hQ := aux_lem_32471 (b := 2 ^ 32 * W) (aux_lem_563 (aux_lem_194 (aux_lem_563 (show 100 ≤ 2 ^ 7 by norm_num)
    (aux_lem_194 (aux_lem_563 (aux_le_lem_44 hR) (aux_lem_194 hD 2)) 3)) 200) (aux_lem_194 (show 3 ≤ 2 ^ 2 by norm_num) (100
        * n ^ 2))) (by omega)
  have hK : E.AuxNs6720.auxDef_154 n * 530 ≤ 2 ^ 17 * n := by
    unfold E.AuxNs6720.auxDef_154 auxDef_12177
    omega
  have hL : auxDef_3990 n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 49 * (W * n)) :=
    aux_lem_32471 (aux_lem_194 hQ _) ((Nat.mul_le_mul_left _ hK).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W (by omega)
  exact aux_lem_32471 (aux_lem_194 (aux_lem_563 (aux_lem_563 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) aux_sym_7587) (aux_le_lem_44 (aux_lem_563
      (aux_le_lem_44 hL) hR))) 2)
    (by omega)

theorem aux_le_lem_4683 {n d t P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n) (aux_sym_1545 : n ≤ 2 ^ (5 * P)) (hd : d ≤ 2 ^ P)
    (hdt : d * (t + 1) ≤ 2 ^ P) : auxDef_325 n d (auxDef_2416 t) ≤ 2 ^ (45 * (P * n)) := by
  have u : 26 * P ≤ P * n := by nlinarith
  have he : auxDef_12719 n d (auxDef_2416 t) ≤ 2 ^ (9 + 5 * P + P + P) :=
    (show auxDef_12719 n d (auxDef_2416 t) = 384 * n * d * (d * (t + 1)) by unfold auxDef_12719 auxDef_2416; ring).trans_le
      (aux_lem_563 (aux_lem_563 (aux_lem_563 (show 384 ≤ 2 ^ 9 by norm_num) aux_sym_1545) hd) hdt)
  have aux_sym_9071 := aux_lem_563 (show 4 ≤ 2 ^ 2 by norm_num) aux_sym_1545
  have hE : auxDef_13050 (2 * (n - 1)) (auxDef_12719 n d (auxDef_2416 t)) ≤ 2 ^ (44 * (P * n)) :=
    aux_lem_32471 (aux_lem_194 (aux_lem_32471 (b := 11 * P) ((show _ ≤ _ + 4 * n by omega).trans (aux_lem_398 he aux_sym_9071 (by
        omega))) (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hK : auxDef_5366 n d (auxDef_2416 t) ≤ 2 ^ (44 * (P * n)) :=
    aux_lem_32471 (aux_lem_563 (aux_lem_563 ((Nat.sub_le d 1).trans hd) ((show n + 2 ≤ 4 * n by omega).trans aux_sym_9071))
        (aux_le_lem_44 he)) (by omega)
  have h₁ := aux_lem_32471 (b := 44 * (P * n)) aux_sym_9071 (by omega)
  have h₂ := aux_lem_32471 (b := 44 * (P * n)) he (by omega)
  have h₃ := aux_lem_32471 (b := 44 * (P * n)) (aux_lem_563 (show 8 ≤ 2 ^ 3 by norm_num) (aux_le_lem_44 (aux_le_lem_44 hd)))
      (by omega)
  refine aux_lem_32471 (a := 44 * (P * n) + 5) ?_ (by omega)
  unfold auxDef_325 auxDef_12712
  rw [pow_add]
  omega

theorem log_lem_70 :
    auxDef_372 fun d t => 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5) := by
  intro d t hd f h₁ h₂ α h₃ x y hy hC
  refine aux_lem_24744 _ (aux_lem_5818 (J₀ := auxDef_10945 auxDef_3990 3 2) (Q :=
      auxDef_10945 auxDef_3990 3 2)
    (fun n d t hn _ => aux_lem_26819 (Fin 3) Unit (Fin 2) n 2 3 _ (by simp) (by simp) (by simp) (by
        norm_num)
      (aux_le_lem_3241 n d t).2.1 (by omega) (aux_le_lem_3241 n d t).1 (by
          have := (aux_le_lem_3241 n d t).2.1; omega))
    aux_lem_12762 aux_lem_10289 aux_lem_31936) d t hd f h₁ h₂ α h₃ x y hy
        (le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ?_) ?_) hC)
  · have hdt := (Nat.lt_pow_succ_log_self one_lt_two (d * (t + 1))).le
    have d₁ : d ≤ d * (t + 1) := Nat.le_mul_of_pos_right d t.succ_pos
    have t₁ : t + 1 ≤ d * (t + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have l₁ : 1 ≤ Nat.log 2 d := Nat.log_pos one_lt_two hd
    have l₂ : Nat.log 2 d ≤ Nat.log 2 (d * (t + 1)) := Nat.log_mono_right d₁
    have sq : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ t.succ_pos
    obtain ⟨P, aux_sym_2418⟩ : ∃ P, P = Nat.log 2 (d * (t + 1)) + 2 := ⟨_, rfl⟩
    have hP : 3 ≤ P := by omega
    replace hdt : d * (t + 1) ≤ 2 ^ P := aux_lem_32471 hdt (by omega)
    have n₁ : 26 ≤ logDef_85 d t := by unfold logDef_85; nlinarith
    have n₂ : logDef_85 d t ≤ 12 * P * (t + 1) ^ 2 := by unfold logDef_85; nlinarith
    have aux_sym_1545 : logDef_85 d t ≤ 2 ^ (5 * P) := aux_lem_32471 (n₂.trans (aux_lem_563 (aux_lem_563 (show 12 ≤ 2 ^ 4 by
        norm_num) (aux_lem_22474 P))
      (aux_lem_194 (t₁.trans hdt) 2))) (by omega)
    have hk := aux_le_lem_4683 hP n₁ aux_sym_1545 (d₁.trans hdt) hdt
    have hB := aux_le_lem_6981 hP n₁ aux_sym_1545 hk
    have top : P ^ 2 * logDef_85 d t ^ 2 * logDef_85 d t ≤ 1728 * ((t + 1) ^ 6 * P ^ 5) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n₂ 2)) n₂).trans_eq (by ring)
    have low : P * logDef_85 d t ≤ P ^ 2 * logDef_85 d t ^ 2 * logDef_85 d t :=
      Nat.mul_le_mul_right _ ((Nat.le_self_pow two_ne_zero P).trans (Nat.le_mul_of_pos_right _ (by
          positivity)))
    have u : 26 * P ≤ P * logDef_85 d t := by nlinarith
    have h_step_25487 : d + 4 ≤ 2 ^ (P + 1) := aux_lem_398 (d₁.trans hdt) (show 4 ≤ 2 ^ 2 by norm_num) (by omega)
    have d₂ : d + 2 ≤ 2 ^ (P + 1) := by omega
    change _ ≤ 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5)
    rw [← aux_sym_2418, mul_assoc]
    exact aux_lem_32471 (aux_lem_563 h_step_25487 (aux_lem_398 (aux_lem_563 (aux_le_lem_44 (aux_lem_563 (aux_le_lem_44 (aux_lem_398 hB hB le_rfl)) (aux_lem_194
        (aux_le_lem_44 hk) 2)))
      (aux_lem_194 d₂ 2)) (aux_lem_563 (aux_lem_563 (show 8 ≤ 2 ^ 3 by norm_num) d₂) (t₁.trans hdt)) (by omega)))
          (by omega)
  · have : AuxNs382 f = ((∑ i ∈ f.support, |f.coeff i| : ℤ) : ℝ) := by simp [AuxNs382]
    rw [this]
    exact add_nonneg zero_le_one (Real.log_intCast_nonneg _)

end aux_sym_4781.AuxNs6450
