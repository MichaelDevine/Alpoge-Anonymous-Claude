import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23

namespace aux_sym_5167.aux_sym_7962.Cone.AuxNs3185
open aux_sym_5167.V.aux_sym_7037

private theorem aux_lt_lem_1121 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b < G b := by
  have : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b; omega

private theorem aux_sym_582 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (aux_lt_lem_1121 hG _).le

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (aux_sym_582 hG k b'))

private theorem aux_le_lem_11 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (aux_le_lem_5421 hG hij le_rfl)

private theorem aux_le_lem_2132 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (hG.2 _)

private theorem aux_sym_32 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b := aux_le_lem_2132 hG (by omega) (by omega)

private theorem aux_sym_351 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy]) (aux_le_lem_2132 hG (i := i) (b := b) (y := 2) le_rfl (by omega))

private theorem aux_sym_266 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  le_trans (by nlinarith) (aux_le_lem_2132 hG (i := i) (b := b) (y := 2) le_rfl (by omega))

private theorem aux_le_lem_55 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (aux_sym_32 hG hx hx)

private theorem aux_le_lem_6 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem aux_le_lem_9747 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {s : ℕ} (hs : 1 ≤ s) : s + 5 ≤ G s := by
  refine le_trans ?_ (hG.2 s)
  have h2 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem aux_le_lem_2007 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {Q : System} {s n i : ℕ} (hQ : Q.AuxNs32 s) (hn : n ≤ s)
    (hi : i ≤ (n + 3) * Q.W) (hW : 0 < Q.W) :
    0 < (s * ((n + 5) * Q.E + 1) * Q.aux_sym_217 s + (n + 5) * Q.E + 1) * Q.W ∧
    0 < (s * ((n + 5) * Q.E + 1) * Q.aux_sym_217 s + i) * Q.W ∧
    s * ((s * ((n + 5) * Q.E + 1) * Q.aux_sym_217 s + (n + 5) * Q.E + 1) * Q.W) ≤
      (s + 1) * ((s * ((n + 5) * Q.E + 1) * Q.aux_sym_217 s + i) * Q.W) ∧
    (s * ((n + 5) * Q.E + 1) * Q.aux_sym_217 s + (n + 5) * Q.E + 1) * Q.W ≤ G^[10] s ∧
    G (s + Q.W + (s * ((n + 5) * Q.E + 1) * Q.aux_sym_217 s + i) * Q.W) ≤ G^[10] s ∧
    ∀ L ≤ G^[11] s, (s * ((n + 5) * Q.E + 1) * Q.aux_sym_217 s + (n + 5) * Q.E + 1) * Q.W * L +
      (s * ((n + 5) * Q.E + 1) * Q.aux_sym_217 s + i) * Q.W * L + L ≤ G^[14] s := by
  obtain ⟨aux_sym_2965, -⟩ := hQ
  have hWs : Q.W ≤ s := by omega
  have h_step_38299 : Q.N ≤ s := by omega
  have h_step_47734 : Q.E ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have h_step_40404 : 0 < Q.aux_sym_217 s := Nat.mul_pos hW (Nat.factorial_pos _)
  set K := (n + 5) * Q.E + 1 with hK
  set lv := Q.aux_sym_217 s with hlv
  have aux_sym_1654 : s + 5 ≤ G^[1] s := aux_le_lem_9747 hG hs1
  have l1 : ∀ x, x ≤ s + 5 → x ≤ G^[1] s := fun x hx => hx.trans aux_sym_1654
  have hA1 : (Q.N + 1) ^ (s + 1) ≤ G^[2] s := aux_sym_32 hG (l1 _ (by omega)) (l1 _ (by omega))
  have hA2 : (Q.N + 1) ^ (s + 1) * (s + 1) ≤ G^[3] s := aux_sym_351 hG hA1 (aux_le_lem_11 hG (l1 _ (by omega)) (by norm_num))
  have aux_sym_5044 : ((Q.N + 1) ^ (s + 1) * (s + 1)).factorial ≤ G^[4] s := aux_le_lem_55 hG hA2
  have hL : lv ≤ G^[5] s := aux_sym_351 hG (aux_le_lem_11 hG (l1 _ (by omega)) (by norm_num)) aux_sym_5044
  have hK1 : (n + 5) * Q.E ≤ G^[2] s := aux_sym_351 hG (l1 _ (by omega)) (l1 _ (by omega))
  have hK2 : K ≤ G^[3] s := aux_sym_266 hG hK1 (aux_le_lem_11 hG (l1 _ (by omega)) (by norm_num))
  have aux_sym_5952 : s * K ≤ G^[4] s := aux_sym_351 hG (aux_le_lem_11 hG (l1 _ (by omega)) (by norm_num)) hK2
  have h_step_25441 : s * K * lv ≤ G^[6] s := aux_sym_351 hG (aux_le_lem_11 hG aux_sym_5952 (by norm_num)) hL
  have hM1 : s * K * lv + (n + 5) * Q.E + 1 ≤ G^[7] s := by
    have := aux_sym_266 hG h_step_25441 (aux_le_lem_11 hG hK2 (by norm_num))
    rw [hK] at this; omega
  have hM : (s * K * lv + (n + 5) * Q.E + 1) * Q.W ≤ G^[8] s :=
    aux_sym_351 hG hM1 (aux_le_lem_11 hG (l1 _ (by omega)) (by norm_num))
  have aux_sym_3241 : i ≤ G^[6] s := aux_le_lem_11 hG (hi.trans (aux_sym_351 hG (l1 _ (by omega)) (l1 _ (by omega)))) (by norm_num)
  have he : (s * K * lv + i) * Q.W ≤ G^[8] s :=
    aux_sym_351 hG (aux_sym_266 hG h_step_25441 aux_sym_3241) (aux_le_lem_11 hG (l1 _ (by omega)) (by norm_num))
  have h_step_23248 : s + Q.W + (s * K * lv + i) * Q.W ≤ G^[9] s :=
    aux_sym_266 hG (aux_le_lem_11 hG (aux_sym_266 hG (l1 _ (by omega)) (l1 _ (by omega))) (by norm_num)) he
  refine ⟨Nat.mul_pos (by omega) hW, Nat.mul_pos ?_ hW, ?_, aux_le_lem_11 hG hM (by norm_num), aux_le_lem_6 hG h_step_23248, ?_⟩
  · have : 0 < s * K * lv := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h_step_40404
    omega
  · have h1 : s * K ≤ s * K * lv := Nat.le_mul_of_pos_right _ h_step_40404
    have h2 : s * (s * K * lv + (n + 5) * Q.E + 1) ≤ (s + 1) * (s * K * lv + i) := by
      have : s * (s * K * lv + (n + 5) * Q.E + 1) = s * (s * K * lv) + s * K := by rw [hK]; ring
      rw [this]; nlinarith
    calc s * ((s * K * lv + (n + 5) * Q.E + 1) * Q.W) = s * (s * K * lv + (n + 5) * Q.E + 1) * Q.W := by ring
      _ ≤ (s + 1) * (s * K * lv + i) * Q.W := Nat.mul_le_mul_right _ h2
      _ = (s + 1) * ((s * K * lv + i) * Q.W) := by ring
  · intro L aux_sym_7102
    have h_step_53895 := aux_le_lem_11 hG hM (show 8 ≤ 11 by norm_num)
    have h_step_36947 := aux_le_lem_11 hG he (show 8 ≤ 11 by norm_num)
    have := aux_sym_266 hG (aux_sym_266 hG (aux_sym_351 hG h_step_53895 aux_sym_7102) (aux_sym_351 hG h_step_36947 aux_sym_7102)) (aux_le_lem_11 hG aux_sym_7102 (show 11 ≤ 13 by norm_num))
    exact this

end aux_sym_5167.aux_sym_7962.Cone.AuxNs3185
