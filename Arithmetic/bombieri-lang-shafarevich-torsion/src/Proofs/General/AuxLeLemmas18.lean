import Proofs.WittVector.WittNumberFieldPlace7

namespace aux_sym_5167.AuxNs108
open aux_sym_5167.V.AuxNs391

section auxDef_2810
variable {M x y i j : ℕ}

private theorem aux_le_lem_7807 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem aux_le_lem_3342 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

private theorem aux_le_lem_4216 (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j

end auxDef_2810

section AuxNs896
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem aux_le_lem_22 (hG : AuxNs6762 a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have h_step_40367 : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans h_step_40367)
    _ ≤ G b := hG.2 b

private theorem aux_le_lem_9850 (hG : AuxNs6762 a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact aux_le_lem_22 hG hE hx

private theorem aux_lem_7427 (hG : AuxNs6762 a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => aux_le_lem_9850 hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem aux_le_lem_2720 (hG : AuxNs6762 a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem aux_le_lem_7051 {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem aux_le_lem_8231 {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem aux_le_lem_4541 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem aux_le_lem_9570 {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega

private theorem aux_le_lem_9634 {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this

end AuxNs896

theorem aux_lem_10979 : auxDef_12658 := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : AuxNs6762 a G := hS.1
  have mono := aux_lem_7427 (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have aux_sym_6142 : k ≤ G^[0] s := hk
  have h_step_32916 : s + a ≤ G^[1] s :=
    aux_le_lem_9850 hG 0 (by norm_num) (aux_le_lem_7807 (by omega) (aux_le_lem_7051 hs0) (aux_le_lem_4541 le_rfl))
  have h_step_9514 : s + n * k ≤ G^[1] s :=
    aux_le_lem_9850 hG 0 (by norm_num) (aux_le_lem_7807 (by omega) (aux_le_lem_7051 hs0)
      (aux_le_lem_3342 (aux_le_lem_4541 hn) (aux_le_lem_7051 aux_sym_6142)))
  have h_step_18046 : G (s + a) ≤ G^[2] s := aux_le_lem_2720 hG h_step_32916
  have h_step_12071 : G (s + n * k) ≤ G^[2] s := aux_le_lem_2720 hG h_step_9514
  have h_step_40575 : s + a ≤ G^[2] s := h_step_32916.trans (mono (by norm_num))
  have aux_sym_969 : k ≤ G^[2] s := aux_sym_6142.trans (mono (by norm_num))
  have aux_sym_7296 : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := aux_le_lem_7051 (a := a) h_step_40575
  have h_step_26904 := aux_le_lem_8231 (a := a) h_step_40575
  have aux_sym_1208 := aux_le_lem_7051 (a := a) h_step_18046
  have ta := aux_le_lem_3342 aux_sym_1208 (aux_le_lem_4216 h_step_26904 2)
  have aux_sym_6077 := aux_le_lem_7807 aux_sym_7296 (aux_le_lem_7807 aux_sym_7296 p1 ta) (aux_le_lem_3342 pS h_step_26904)
  have aux_sym_7413 := aux_le_lem_7807 aux_sym_7296 (aux_le_lem_3342 h_step_26904 aux_sym_6077) ta
  have hq3 : V.aux_sym_7037.AuxNs207.AuxNs3555.auxDef_3738 G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    aux_le_lem_9850 hG 2 (by norm_num) (aux_le_lem_7807 aux_sym_7296 (aux_le_lem_7807 aux_sym_7296 aux_sym_7413 pS)
      (aux_le_lem_3342 (aux_le_lem_4541 hn) (aux_le_lem_7051 aux_sym_969)))
  have h_step_33395 : G (s + n * k) + (s + a) ≤ G^[3] s :=
    aux_le_lem_9850 hG 2 (by norm_num) (aux_le_lem_7807 aux_sym_7296 (aux_le_lem_7051 h_step_12071) pS)
  have aux_sym_9796 : N ≤ G^[4] s := hN.trans (aux_le_lem_2720 hG hq3)
  have h_step_28170 : G (G (s + n * k) + (s + a)) ≤ G^[4] s := aux_le_lem_2720 hG h_step_33395
  have h_step_1035 : s + a ≤ G^[4] s := h_step_32916.trans (mono (by norm_num))
  have h_step_25279 : G (s + n * k) ≤ G^[4] s := h_step_12071.trans (mono (by norm_num))
  have h_step_6837 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have h_step_8279 : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have aux_sym_6115 : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have h_step_52390 := aux_le_lem_8231 (a := a) h_step_1035
  have aux_sym_9056 := aux_le_lem_7051 (a := a) aux_sym_9796
  have h_step_27404 : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    aux_le_lem_9850 hG 4 (by norm_num) (aux_le_lem_7807 aux_sym_6115 (aux_le_lem_7807 aux_sym_6115 (aux_le_lem_7807 aux_sym_6115
      (aux_le_lem_7807 aux_sym_6115 (aux_le_lem_7051 h_step_28170) aux_sym_9056) (aux_le_lem_4216 h_step_52390 4)) (aux_le_lem_7051 h_step_25279))
      (aux_le_lem_3342 aux_le_lem_9634 (aux_le_lem_4216 h_step_52390 2)))
  have h_step_32850 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    aux_le_lem_9850 hG 4 (by norm_num) (aux_le_lem_7807 aux_sym_6115 (aux_le_lem_7807 aux_sym_6115 (aux_le_lem_7807 aux_sym_6115 (aux_le_lem_7051 h_step_8279)
      (aux_le_lem_9570 (by norm_num))) (aux_le_lem_3342 (aux_le_lem_7807 aux_sym_6115
        (aux_le_lem_3342 (aux_le_lem_9570 (by norm_num)) aux_sym_9056) r1) (aux_le_lem_7051 h_step_6837))) r1)
  have h_step_45785 := aux_le_lem_2720 hG h_step_27404
  have h_step_31488 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := h_step_32850.trans (mono (by norm_num))
  have h7 := aux_le_lem_9850 hG 6 (by norm_num) (aux_le_lem_7807 (by omega) (aux_le_lem_7051 h_step_45785) (aux_le_lem_7051 h_step_31488))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)

end aux_sym_5167.AuxNs108
