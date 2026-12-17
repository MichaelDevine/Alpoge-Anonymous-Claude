module

public import Proofs.Finset.FinsetCardEq

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5106
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
noncomputable section

lemma aux_lt_lem_1002 (w : ℕ) : 0 < aux_sym_6360 w := pow_pos (Nat.succ_pos _) 3

lemma aux_le_lem_1915 {w w' : ℕ} (e : w ≤ w') : aux_sym_6360 w ≤ aux_sym_6360 w' :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right e)) 3

lemma aux_le_lem_5781 (w : ℕ) : aux_sym_6360 (2 * w) ≤ 8 * aux_sym_6360 w := by
  have : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases w.eq_zero_or_pos with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base one_lt_two hw.ne']
  calc aux_sym_6360 (2 * w) ≤ (2 * (Nat.log 2 w + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8 * aux_sym_6360 w := by rw [mul_pow, aux_sym_6360]; norm_num

lemma log_le_lem_329 {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.eq_or_lt_of_le h with e | e
  · simp [← e]
  · have := Nat.pow_pred_clog_lt_self one_lt_two e
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two e), pow_succ]; omega

variable [V : Val] {aux_sym_2504 : Frame} {T h i : ℕ} {p q : AuxNs6451} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma aux_lem_25252 (H : aux_sym_207 aux_sym_2504 T h i p W N τ u) (e : p.Le q) (hF : aux_sym_2504.Flat i (i + q.aux_sym_2) h) : aux_sym_207 aux_sym_2504 T h i q W N τ u :=
  fun Q J AuxStruct224 Kv _ _ _ _ a b c d => (H Q J AuxStruct224 Kv a b c d).mono e hF

lemma aux_lem_4395 (H : aux_sym_9382 aux_sym_2504 T h i p N τ u) (e : p.Le q) (hF : aux_sym_2504.Flat i (i + q.aux_sym_2) h) : aux_sym_9382 aux_sym_2504 T h i q N τ u :=
  fun J AuxStruct224 Kv _ _ _ b c d => (H J AuxStruct224 Kv b c d).mono e hF

lemma aux_lem_1040 (H : aux_sym_207 aux_sym_2504 T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    aux_sym_207 aux_sym_2504 T h i p W' N' τ' u' :=
  fun Q J AuxStruct224 Kv _ _ _ _ a' b' c' d' => H Q J AuxStruct224 Kv (a'.trans a) (b'.trans b) (c'.trans c) (d'.trans d)

lemma aux_lem_21600 (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    aux_sym_207 aux_sym_2504 T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J AuxStruct224 Kv _ _ _ _ hQ aux_sym_5952 hτ hu
  refine Box.aux_decl_157 ?_ fun x => AuxNs5954.aux_decl_100 fun g => AuxNs5954.aux_decl_100 fun q => AuxNs5954.aux_sym_294 _
  let := Val.aux_sym_209
  have one : aux_sym_5976 (1002 * (N * b * (k + 1) ^ 2)) (aux_sym_7730 (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv)) := of_card_lem_8 aux_sym_5952 hN (by omega)
  exact aux_sym_4497.aux_decl_367 (aux_lem_18852 (card_prod_lem_3 fun q : Q => aux_lem_20789 one (q, ·)) (Nat.mul_le_mul_right _ hQ))

lemma aux_lem_17872 (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : aux_sym_207 aux_sym_2504 T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    aux_sym_207 aux_sym_2504 T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J AuxStruct224 Kv _ _ _ _ hQ aux_sym_5952 hτ aux_sym_6589
  have h5 : (card AuxStruct224 + η + 1) ^ 5 ≤ u := (Nat.pow_le_pow_left (by omega) 5).trans hu
  have h1 : card AuxStruct224 + η + 1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have h_step_30683 : card Q * 2 ^ (2 * η) * u ≤ m := le_trans (by gcongr) hm
  refine Box.use ((card_lem_140 T η Q J AuxStruct224 Kv (aux_sym_5952.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ ?_ ?_ ?_ aux_sym_6589)
  · calc 10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card AuxStruct224 + η + 1) ^ 5)
        ≤ 10 ^ 15 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * 10 ^ 15 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 2 * 10 ^ 15 * m := Nat.mul_le_mul_left _ h_step_30683
  · calc 20 * card Q * 2 ^ (2 * η) * (card Kv + card AuxStruct224 + η + 1)
        ≤ 20 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 40 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 40 * m := Nat.mul_le_mul_left _ h_step_30683
  · simpa [zmodDef] using hQ
  · simp [zmodDef]
  · simp

lemma aux_lem_5788 (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu : (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : aux_sym_207 aux_sym_2504 T h i p 3 (16 * N') T u) :
    aux_sym_9382 aux_sym_2504 T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J AuxStruct224 Kv _ _ _ aux_sym_5952 hτ aux_sym_6589
  have aux_sym_9569 : ∀ e ≤ 12, (card AuxStruct224 + T) ^ e ≤ u := fun e he =>
    (Nat.pow_le_pow_right (by omega) he).trans ((Nat.pow_le_pow_left (by omega) 12).trans hu)
  have aux_sym_4185 : ∀ r ≤ u, 100 * N' * (card Kv + r) ≤ 200 * m := fun r hr =>
    calc 100 * N' * (card Kv + r) ≤ 100 * N' * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 200 * (N' * u) := by ring
      _ ≤ 200 * m := Nat.mul_le_mul_left _ hm
  refine Box.use ((card_lem_45 T N' J AuxStruct224 Kv hT (aux_sym_5952.trans hN) h1 ?_).mono (aux_sym_4185 _ (aux_sym_9569 12 le_rfl)) ?_ ?_)
    (H _ _ _ _ (by simp) (by simp) (by simp) aux_sym_6589)
  · exact (Nat.mul_le_mul_left _ (aux_sym_9569 8 (by norm_num))).trans (hm.trans hm')
  · exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
  · rw [add_assoc]; exact aux_sym_4185 _ (by simpa using aux_sym_9569 1 (by norm_num))

end
end aux_sym_4249.AuxNs385.AuxNs5106
