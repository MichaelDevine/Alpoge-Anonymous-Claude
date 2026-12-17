import Proofs.Computability.Computable130
import Proofs.General.Log21
import Proofs.NumberField.NumberFieldMvpolyDet4
import Proofs.General.LogCardLe6
import Proofs.NumberField.NumberFieldPlaceMatrixEq19
import Proofs.NumberField.NumberFieldPlaceIdealNeZero4
import Proofs.General.AuxEqLemmas36
import Proofs.General.AuxLeLemmas135
import Proofs.NumberField.NumberFieldPlaceMatrixLe47
import Proofs.NumberField.NumberFieldMatrixDetLe18
import Proofs.NumberField.NumberFieldPlaceIdeal7
import Proofs.NumberField.NumberFieldMvpolyDet3
import Proofs.WittVector.WittMvpolyMatrixMem12
import Proofs.General.AuxLeLemmas147
import Proofs.WittVector.WittMvpolyMatrixMem18
import Proofs.WittVector.WittMvpolyMatrixLe9
import Proofs.WittVector.WittMvpolyMatrixNeZero
import Proofs.General.AuxLemmas1320

namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open AuxNs6095 E E.AuxNs6786

theorem aux_lem_26390 : numberFieldPlaceMatrixDef_16 aux_decl_933 :=
  aux_lem_26325 _ _ _ aux_lem_15720
    (aux_lem_16466 (aux_lem_29796 aux_lem_19191 aux_lem_16338))
    (aux_lem_31995 aux_lem_22458 aux_lem_32249 aux_lem_8439) aux_lem_26198
        aux_lem_15484 aux_lem_16338

theorem aux_lem_28115 (aux : wittMatrixPrimeDef_5) (aux_sym_7565 : auxDef_2951) : wittMatrixDetDef :=
  aux_lem_23937 (aux_lem_24478 aux aux_sym_7565 aux_lem_29870 aux_lem_4455
      aux_lem_28728
    aux_lem_31809 aux_lem_32547) aux_lem_15534
        aux_lem_27354
    aux_lem_28728

def auxDef_9854 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  auxDef_8782 (aux_decl_882 fun N q d t u => (2 ^ auxDef_10145 N q d t u + 1) * (aux_decl_933 N q d t u + 1))

theorem aux_lem_3384 (alg : wittMatrixDetDef) : numberFieldPlaceMatrixDef_5 auxDef_9854 := by
  refine aux_lem_19491 _ (aux_lem_17458 _
      (aux_lem_5026 (fun N q d t u hN hd => ?_)
    aux_lem_22372 aux_lem_32899 aux_lem_17355 aux_lem_26390 alg))
  obtain ⟨hL, hR, hs, hm, -⟩ := aux_lem_32899 N q d t u hN hd
  have bound := aux_le_lem_2231 (N := N) (q := q) (d := d) (t := t) (u := u) (by omega)
  have card : Fintype.card (auxDef_4446 N q d) < Fintype.card (AuxNs2444 N q d) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have h : aux_sym_825 N q d t u ≤ 5 * aux_sym_825 N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  generalize 5 * aux_sym_825 N q d t u ^ 2 = k at bound h ⊢
  have sq : k * k ≤ AuxNs4956.auxDef_10304 k :=
      sq k ▸ AuxNs4956.aux_lem_21518.1 k
  have hk := (Nat.le_mul_self k).trans sq
  have pos := Nat.mul_pos ((Nat.zero_le _).trans_lt card) hd
  refine aux_lem_31600 (AuxNs4956.aux_lem_21518.2 d _ _ _ _ k _ _ (by omega)
      (by omega) (by omega) (Nat.succ_pos _) (by omega) (by omega)
    (aux_lem_26819 _ _ Unit _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin]) ?_ pos pos
      ((Nat.mul_le_mul (by omega) (by omega)).trans sq) (Nat.succ_pos _) (by omega) (by omega)))
    (((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))).trans bound) bound
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_right d card.le

private theorem aux_lem_24518 {x a y : ℕ} (h : x ≤ 2 ^ a) (ha : a ≤ 2 ^ y) : AuxNs1162 0 y 0 x :=
  h.trans (Nat.pow_le_pow_right two_pos ha)

theorem aux_lem_20001 {N q d t u y : ℕ} (hN : 1 ≤ N) (hy : 20 ≤ y)
    (h : auxDef_10145 N q d (2 * t + 1) u ≤ 2 ^ y) : AuxNs1162 0 y 14 (auxDef_9854 N q d t u) := by
  have s := aux_lem_724 (q := q) (d := d) (t := 2 * t + 1) (u := u) hN
  obtain ⟨s₁, s₂⟩ := aux_le_lem_1236 (q := q) (d := d) (t := 2 * t + 1) (u := u) hN
  have c := @aux_lem_2205 0 y hy
  have hQ := aux_lem_24518 le_rfl h
  rw [auxDef_10145] at h
  have hC := aux_lem_24518 (y := y) (s.aux_decl_373 aux_le_lem_6173).2 (by omega)
  have hu := aux_lem_24518 (y := y) s.aux_sym_9453 (by omega)
  have hd := aux_lem_24518 (y := y) ((Nat.le_succ d).trans s.aux_sym_1636) (by omega)
  have hN' := aux_lem_24518 (y := y) s.aux_sym_9794 (by omega)
  have hr := aux_lem_24518 (y := y) s.r_le (by omega)
  have ht := (aux_lem_24518 (y := y) s.aux_sym_3801 (by omega)).add (c 1)
  exact AuxNs1162.mono ((((((hQ.add (c 1)).mul (hC.add (c 1))).add (hu.add (c 1))).add
      (((c 6).mul (hd.pow 2)).mul
    (hN'.pow 2))).add (ht.aux_sym_224 (by omega))).add ((((c 8).mul hN').mul hr).mul ht)) (by decide)

theorem aux_le_lem_882 {n R d t : ℕ} (hn : 2 ≤ n) : auxDef_7946 auxDef_9854 aux_decl_475
    (aux_decl_637 aux_decl_688)
    (aux_decl_465 aux_decl_475) (fun _ _ d => d) aux_decl_523 n R d t ≤ singleBoundInternal n R d t := by
  obtain ⟨W, hW⟩ : ∃ W, W = (d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7 :=
      ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (16 * (n + R + 1)) ^ (3 * n + 38) * W := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 109 + (Nat.log 2 G + 1) := ⟨_, rfl⟩
  have W₁ : (d + 1) * (t + 1) ≤ W := hW ▸ (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _)
    (Nat.le_self_pow (by norm_num) _)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have W₂ : d + t + 1 ≤ W := le_trans (by nlinarith only [Nat.zero_le (d * t)]) W₁
  have g₁ : (n + R + 1) ^ 2 ≤ G := hG ▸ ((Nat.pow_le_pow_left (by omega) 2).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (Nat.le_mul_of_pos_right _ (by omega))
  have g₂ : W ≤ G := hG ▸ Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have g₃ : n * n + R * n + 2 * n + R ≤ (n + R + 1) ^ 2 := by
    nlinarith only [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have s₁ : n ^ 2 * (t + 1) - 1 + 1 = n ^ 2 * (t + 1) :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have s₂ := Nat.sub_add_cancel (show 1 ≤ 2 * (n + R + 1) * (n ^ 2 * (t + 1)) from Nat.succ_le_of_lt
      (by positivity))
  have G₁ : 2 ^ 109 * G ≤ 2 ^ y := by
    rw [hy, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self one_lt_two G).le
  have h : ∀ N t' u, 1 ≤ N → N ≤ 2 ^ n → t' + 1 ≤ 2 * (n + R + 1) * (n ^ 2 * (t + 1)) →
      u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) →
          AuxNs1162 0 y 14 (auxDef_9854 N (R ^ n) d t' u) :=
    fun N t' u h₁ h₂ h₃ h₄ => aux_lem_20001 h₁ (by omega)
      ((log_le_lem_293 hn h₁ h₂ (by linarith only [h₃]) h₄).trans (by rwa [← hW, ← hG]))
  generalize auxDef_9854 = aux_sym_10419 at h
  have sum := Finset.sum_le_card_nsmul (Finset.range n) _ _ fun k hk => h (n.choose k)
    (2 * (n + R + 1) * (n ^ 2 * (t + 1) - 1 + 1) - 1) _ (Nat.choose_pos (Finset.mem_range.1 hk).le)
    (Nat.choose_le_two_pow n k) (by rw [s₁, s₂]) (Nat.sub_le _ 1)
  rw [Finset.card_range, smul_eq_mul] at sum
  have c := @aux_lem_2205 0 y (by omega)
  have two : ∀ x : ℕ, x ≤ 2 ^ x := fun _ => Nat.lt_two_pow_self.le
  have pow : ∀ x : ℕ, x ^ n ≤ 2 ^ (x * n) := fun x =>
      (Nat.pow_le_pow_left (two x) n).trans_eq (pow_mul 2 x n).symm
  have hn' := aux_lem_24518 (y := y) (two n) (by omega)
  have hR := aux_lem_24518 (y := y) (two R) (by omega)
  have ht := aux_lem_24518 (y := y) (two t) (by omega)
  have hd := aux_lem_24518 (y := y) (two d) (by omega)
  have hq := aux_lem_24518 (y := y) (pow R) (by omega)
  have h₂ := aux_lem_24518 (y := y) (pow 2) (by omega)
  have h₄ := aux_lem_24518 (y := y) (pow 4) (by omega)
  have hF := aux_lem_24518 (y := y) ((Nat.factorial_le_pow n).trans (pow n)) (by omega)
  have hS := ((hn'.pow 2).mul (ht.add (c 1))).aux_sym_224 (Nat.sub_le _ 1)
  have hX := (hn'.mul (show AuxNs1162 0 y 14 _ from le_rfl)).aux_sym_224 sum
  have hM : AuxNs1162 0 y 12 (aux_decl_475 n R d) := AuxNs1162.mono
    ((c 6).mul ((((hn'.add (c 1)).pow 2).mul ((hd.add (c 1)).pow 2)).mul ((hq.add hd).add (c 2))))
        (by decide)
  have hΓ := AuxNs1162.mono (c' := 30)
    (((((((hM.add (((h₂.mul hn').add (hn'.pow 2)).add
        (hn'.mul (((c 2).mul hd).mul (hd.add (c 1)))))).add (c 1)).mul
    (((hn'.add hR).add (c 2)).pow 2)).mul (hd.add (c 1))).mul (hF.add (c 1))).mul
        (hS.add (c 1))).mul ((c 1).add
    hX)) (by decide)
  refine le_trans (AuxNs1162.mono (c' := 40)
    ((((((c 8).mul (hn'.pow 2)).mul (ht.add (c 1))).mul
        (((((((hM.add ((hn'.mul hM).add ((((c 16).mul (hq.add (c
    1))).mul h₂).mul ((hn'.add (c 1)).pow 3)))).add (((c 2).mul hd).add (c 2))).add (c 1)).mul
        (hd.add (c 1))).mul
    ((hn'.add hR).add (c 1))).mul (hd.add (c 1))).mul (hq.add (c 1)))).mul (hΓ.add (c 1))).add
        ((h₄.mul hn').mul
    ((((c 2).mul hd).add hn').add (c 1)))) (by decide))
    (Nat.pow_le_pow_right two_pos ?_)
  calc 2 ^ (y + 40) = (2 ^ 5) ^ 30 * 2 ^ Nat.log 2 G := by rw [hy]; ring
    _ ≤ (16 * (n + R + 1)) ^ 32 * G := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 30).trans
        (Nat.pow_le_pow_right (by omega) (by norm_num))) (Nat.pow_log_le_self 2 (by omega))
    _ = _ := by rw [hG, hW, ← mul_assoc, ← pow_add, add_comm 32]

theorem aux_lem_8163 (aux : wittMatrixPrimeDef_5) (aux_sym_7565 : auxDef_2951) : auxDef_13441 :=
  fun n R d t hn K _ _ hd L T h_step_14247 aux_sym_5389 hF x hx h₁ h₂ =>
    aux_lem_3611 (aux_lem_3384 (aux_lem_28115 aux aux_sym_7565)) aux_lem_6196
        aux_sym_5066
    aux_lem_25581 aux_lem_3939 aux_lem_32778 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065 aux_sym_2534
    aux_lem_2925 aux_lem_30800 aux_lem_6518
        aux_lem_13854 aux_lem_5927
    n R d t hn K hd L T h_step_14247 aux_sym_5389 hF x hx h₁ (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (aux_le_lem_882 hn))
      (zero_le_one.trans (aux_lem_5927.2.2.2.2.2.2.1 K n R L T).2.2.2)) h₂)

end aux_sym_4781.AuxNs4098.AuxNs2724
