module
public import Proofs.Finset.FinsetCard34

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5106
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
noncomputable section

lemma aux_lt_lem_1002 (w : ℕ) : 0 < aux_sym_6360 w := by
  unfold aux_sym_6360; positivity

lemma aux_le_lem_1915 {w w' : ℕ} (e : w ≤ w') : aux_sym_6360 w ≤ aux_sym_6360 w' := by
  unfold aux_sym_6360; gcongr

lemma aux_le_lem_5781 (w : ℕ) : aux_sym_6360 (2 * w) ≤ 8 * aux_sym_6360 w := by
  unfold aux_sym_6360
  have h : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base (by norm_num) hw.ne']
  calc (Nat.log 2 (2 * w) + 1) ^ 3 ≤ (2 * (Nat.log 2 w + 1)) ^ 3 := by gcongr; omega
    _ = 8 * (Nat.log 2 w + 1) ^ 3 := by ring

lemma log_le_lem_329 {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.lt_or_ge 1 a with ha | ha
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) ha
    have h2 := Nat.clog_pos (b := 2) (by norm_num) ha
    have : 2 ^ Nat.clog 2 a = 2 * 2 ^ (Nat.clog 2 a).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
    omega
  · obtain rfl : a = 1 := by omega
    simp

variable [V : Val] {aux_sym_2504 : Frame} {T h i : ℕ} {p q : AuxNs6451} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma aux_lem_25252 (H : aux_sym_207 aux_sym_2504 T h i p W N τ u) (e : p.Le q) (hF : aux_sym_2504.Flat i (i + q.aux_sym_2) h) : aux_sym_207 aux_sym_2504 T h i q W N τ u := by
  intro Q J AuxStruct224 Kv _ _ _ _ a b c d
  exact (H Q J AuxStruct224 Kv a b c d).mono e hF

lemma aux_lem_4395 (H : aux_sym_9382 aux_sym_2504 T h i p N τ u) (e : p.Le q) (hF : aux_sym_2504.Flat i (i + q.aux_sym_2) h) : aux_sym_9382 aux_sym_2504 T h i q N τ u := by
  intro J AuxStruct224 Kv _ _ _ a b c
  exact (H J AuxStruct224 Kv a b c).mono e hF

lemma aux_lem_1040 (H : aux_sym_207 aux_sym_2504 T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    aux_sym_207 aux_sym_2504 T h i p W' N' τ' u' := by
  intro Q J AuxStruct224 Kv _ _ _ _ h1 h2 h3 h4
  exact H Q J AuxStruct224 Kv (h1.trans a) (h2.trans b) (h3.trans c) (h4.trans d)

lemma aux_lem_21600 (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    aux_sym_207 aux_sym_2504 T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J AuxStruct224 Kv _ _ _ _ hQ aux_sym_5952 h_step_12115 h_step_15930
  refine Box.aux_decl_157 ?_ fun x => AuxNs5954.aux_decl_100 fun g => AuxNs5954.aux_decl_100 fun q => AuxNs5954.aux_sym_294 _
  let := Val.aux_sym_209
  exact aux_sym_4497.aux_decl_367 (aux_lem_18852 (card_prod_lem_3 fun q => aux_lem_20789 (of_card_lem_8 (AuxStruct224 := AuxStruct224) (Kv := Kv) aux_sym_5952 hN (by omega)) fun p => (q, p))
    (Nat.mul_le_mul_right _ hQ))

lemma aux_lem_17872 (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : aux_sym_207 aux_sym_2504 T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    aux_sym_207 aux_sym_2504 T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J AuxStruct224 Kv _ _ _ _ hQ aux_sym_5952 h_step_12115 h_step_15930
  have hτ : card AuxStruct224 + η + 1 ≤ τ + η + 1 := by omega
  have h5 : (card AuxStruct224 + η + 1) ^ 5 ≤ u := (Nat.pow_le_pow_left hτ 5).trans hu
  have h1 : card AuxStruct224 + η + 1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have key : ∀ r ≤ u, card Q * 2 ^ (2 * η) * (card Kv + r) ≤ 2 * m := fun r hr =>
    calc card Q * 2 ^ (2 * η) * (card Kv + r) ≤ W * 2 ^ (2 * η) * (2 * u) := by gcongr; omega
      _ ≤ 2 * m := by linarith
  refine Box.use ((card_lem_140 T η Q J AuxStruct224 Kv (aux_sym_5952.trans hN)).mono (s' := 2 * 10 ^ 15 * m) (a' := 40 * m) ?_ le_rfl ?_)
    (H _ _ _ _ (by simp [zmodDef]; gcongr) (by simp [zmodDef]) (by simp) h_step_15930)
  · nlinarith [key _ h5]
  · nlinarith [key _ h1]

lemma aux_lem_5788 (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu : (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : aux_sym_207 aux_sym_2504 T h i p 3 (16 * N') T u) :
    aux_sym_9382 aux_sym_2504 T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J AuxStruct224 Kv _ _ _ aux_sym_5952 h_step_12115 h_step_15930
  have aux_sym_9569 : ∀ e ≤ 12, (card AuxStruct224 + T) ^ e ≤ u := fun e he =>
    (Nat.pow_le_pow_left (by omega) e).trans ((Nat.pow_le_pow_right (by omega) he).trans hu)
  have aux_sym_4185 : ∀ r ≤ u, 100 * N' * (card Kv + r) ≤ 200 * m := fun r hr =>
    calc 100 * N' * (card Kv + r) ≤ 100 * N' * (2 * u) := by gcongr; omega
      _ ≤ 200 * m := by linarith
  have h2 : N' * (card AuxStruct224 + T) ^ 8 ≤ 2 ^ T :=
    ((Nat.mul_le_mul_left _ (aux_sym_9569 8 (by norm_num))).trans hm).trans hm'
  have h_step_42554 : (card AuxStruct224 + T) ^ 10 ≤ (τ + T) ^ 11 :=
    (Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  refine Box.use ((card_lem_45 T N' J AuxStruct224 Kv hT (aux_sym_5952.trans hN) h1 h2).mono (s' := 200 * m) (α' := N' * (τ + T) ^ 11)
    (a' := 200 * m) (aux_sym_4185 _ (aux_sym_9569 12 le_rfl)) (Nat.mul_le_mul_left _ h_step_42554) ?_) (H _ _ _ _ (by simp) (by simp) (by simp) h_step_15930)
  have := aux_sym_4185 _ (by simpa using aux_sym_9569 1 (by norm_num))
  linarith

end
end aux_sym_4249.AuxNs385.AuxNs5106
