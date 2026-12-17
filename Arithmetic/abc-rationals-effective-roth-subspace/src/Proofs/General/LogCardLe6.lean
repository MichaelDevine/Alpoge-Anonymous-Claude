import Proofs.General.AuxLemmas1310
import Proofs.NumberField.NumberFieldMvpolyMatrixLe46
import Proofs.General.LogLe37
import Proofs.General.ExpLe6

namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open AuxNs6095 E.AuxNs6786

section auxDef_2810
variable {x y a b : ℕ}
private theorem aux_lem_563 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem aux_lem_194 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem aux_lem_32471 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem aux_lem_398 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := aux_lem_32471 h' hab
  rw [pow_succ]
  omega
private theorem aux_le_lem_44 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) :=
  aux_lem_398 h (b := 0) le_rfl (Nat.zero_le a)
private theorem aux_le_lem_93 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x + y ≤ 2 ^ (a + b + 1) :=
  aux_lem_398 (aux_lem_32471 h (Nat.le_add_right a b)) h' (Nat.le_add_left b a)
end auxDef_2810

private theorem aux_lem_22474 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

def auxDef_8234 (N q d t u : ℕ) : ℕ :=
  3 * (Nat.log 2 (aux_sym_9521 N q t) + Nat.log 2 (q + 1) + Nat.log 2 (d + 1) + Nat.log 2 (u + 1)) + 64

def auxDef_10860 (N q : ℕ) : ℕ := 2 ^ (Nat.log 2 (N ^ 2 * (q + 1)) / 3 + 1)

def aux_sym_16 (N q d t u : ℕ) : ℕ := 1024 * (auxDef_8234 N q d t u * (d + 1)) * auxDef_10860 N q

def auxDef_10145 (N q d t u : ℕ) : ℕ := 2 ^ 86 * (aux_sym_16 N q d t u ^ 7 * (aux_sym_4757 N q t + 1) ^ 3)

structure aux_sym_270 (N q d t u z : ℕ) : Prop where
  aux_sym_9646 : 64 ≤ z
  fld_1086 : N ≤ aux_sym_4757 N q t + 1
  aux_sym_9794 : N ≤ 2 ^ z
  aux_sym_2672 : q ≤ 2 ^ z
  aux_sym_1636 : d + 1 ≤ 2 ^ z
  aux_sym_3801 : t ≤ 2 ^ z
  aux_sym_9453 : u ≤ 2 ^ z
  l_le : aux_sym_9521 N q t ≤ 2 ^ z
  aux_sym_842 : aux_decl_901 N q ≤ 2 ^ z
  r_le : aux_sym_4307 N q t ≤ 2 ^ (2 * z)
  order : aux_sym_4757 N q t + 1 ≤ 2 ^ (2 * z)
  types : auxDef_528 N q t ≤ 2 ^ (2 * z)

variable {N q d t u z P : ℕ}

theorem aux_eq_lem_6702 (hN : 1 ≤ N) : aux_sym_4757 N q t + 1 = auxDef_14030 N t ^ 2 * (2 * aux_sym_949 N q) :=
  Nat.sub_add_cancel (Nat.mul_pos (by unfold auxDef_14030; positivity) (by unfold aux_sym_949; omega))

theorem aux_lem_724 (hN : 1 ≤ N) : aux_sym_270 N q d t u (auxDef_8234 N q d t u) := by
  have log : ∀ x, x ≤ 2 ^ (Nat.log 2 x + 1) := fun x => (Nat.lt_pow_succ_log_self one_lt_two x).le
  have hs : aux_sym_949 N q + 4 ≤ aux_decl_901 N q := by unfold aux_decl_901; omega
  have hX : auxDef_14030 N t ≤ aux_sym_9521 N q t := Nat.mul_le_mul_right _ (by nlinarith)
  have X₁ : 64 * N ≤ auxDef_14030 N t := Nat.le_mul_of_pos_right _ t.succ_pos
  have X₂ : t + 1 ≤ auxDef_14030 N t := Nat.le_mul_of_pos_left _ (by omega)
  have sl : 16 * aux_decl_901 N q ≤ aux_sym_9521 N q t := le_trans (by nlinarith)
      (Nat.le_mul_of_pos_right _ t.succ_pos)
  have hl := log (aux_sym_9521 N q t)
  have hq := (Nat.le_succ q).trans (log (q + 1))
  have hm := (aux_eq_lem_6702 (q := q) (t := t) hN).trans_le
    (aux_lem_563 (aux_lem_194 (hX.trans hl) 2) ((show 2 * aux_sym_949 N q ≤ _ by omega).trans hl))
  have hr : aux_sym_4307 N q t ≤ auxDef_14030 N t * (aux_sym_4757 N q t + 1) := by
    rw [aux_sym_4307, auxDef_14030, mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hN' : N ≤ _ := (show N ≤ aux_sym_9521 N q t by omega).trans hl
  unfold auxDef_8234
  refine ⟨by omega, ?_, aux_lem_32471 hN' (by omega), aux_lem_32471 hq (by omega), aux_lem_32471 (log _) (by omega),
    aux_lem_32471 ((show t ≤ _ by omega).trans hl) (by omega),
        aux_lem_32471 (Nat.le_of_succ_le (log (u + 1))) (by omega),
    aux_lem_32471 hl (by omega), aux_lem_32471 ((show aux_decl_901 N q ≤ _ by omega).trans hl) (by omega),
    aux_lem_32471 (hr.trans (aux_lem_563 (hX.trans hl) hm)) (by omega), aux_lem_32471 hm (by omega),
        aux_lem_32471 (aux_lem_563 hq hN') (by omega)⟩
  rw [aux_eq_lem_6702 hN]
  exact (((show N ≤ _ by omega).trans X₁).trans (Nat.le_self_pow two_ne_zero _)).trans
    (Nat.le_mul_of_pos_right _ (by unfold aux_sym_949; omega))

theorem aux_le_lem_1907 {V : ℕ} (hV : auxDef_12147 N q d t + 2 + auxDef_8862 N q d t u ≤ V) :
    ∀ j, auxDef_985 N q d t u j + V ≤ (4 * (d + 1)) ^ j * V
  | 0 => by simp [auxDef_985]
  | 1 => by
    have := Nat.mul_le_mul_left d (show auxDef_12147 N q d t ≤ V by omega)
    rw [auxDef_985]
    nlinarith [Nat.zero_le (d * V)]
  | j + 2 => by
    have ih := Nat.mul_le_mul_left (4 * (d + 1)) (aux_le_lem_1907 hV (j + 1))
    have := Nat.mul_le_mul (Nat.sub_le d 1) (show 4 * (auxDef_985 N q d t u (j + 1) + auxDef_12147 N q d t) + 2 +
        auxDef_8862 N q d t u ≤
      4 * (auxDef_985 N q d t u (j + 1) + V) by omega)
    rw [auxDef_985, pow_succ', mul_assoc]
    nlinarith

theorem aux_sym_270.aux_decl_373 (h : aux_sym_270 N q d t u z) (hP : 1024 * (z * (d + 1)) ≤ P) :
    aux_sym_825 N q d t u ≤ 2 ^ (2 ^ 9 * (P * (aux_sym_4757 N q t + 1))) ∧ aux_decl_933 N q d t u ≤
        2 ^ (P * (aux_sym_4757 N q t + 1)) := by
  obtain ⟨hz, h_step_10881, hN, hq, hd', ht, hu, hl, hs, hr, hm', hy⟩ := h
  have hd := (Nat.le_succ d).trans hd'
  have hm := (Nat.le_succ _).trans hm'
  have P₂ : z ≤ z * (d + 1) := Nat.le_mul_of_pos_right z d.succ_pos
  have ha : aux_sym_5748 N q d t ≤ 2 ^ (6 * z) := aux_lem_32471
    (aux_le_lem_93 (aux_lem_563 (aux_lem_563 (aux_lem_563 (aux_lem_22474 2) hd) (aux_lem_194 hN 2)) (aux_le_lem_93 hl hs)) (aux_lem_22474 1))
        (by omega)
  have hT : aux_sym_8498 N q d t ≤ 2 ^ (13 * z) := aux_lem_32471
    (aux_le_lem_93 (aux_le_lem_93 (aux_lem_563 (aux_lem_563 (aux_le_lem_93 (aux_lem_563 (aux_lem_22474 4) hm) (aux_lem_22474 4))
        (aux_le_lem_93 hm (aux_lem_22474 1))) (aux_le_lem_93 hr
    (aux_lem_22474 1))) (aux_lem_563 (aux_lem_22474 8) ha)) (aux_lem_22474 5)) (by omega)
  have he : aux_sym_1682 N q d t ≤ 2 ^ (7 * z) := aux_lem_32471
    (aux_lem_563 hd (aux_le_lem_93 (aux_lem_563 (aux_lem_563 (aux_le_lem_93 hm (aux_lem_22474 1)) hN) (aux_le_lem_93 hl hs)) (aux_lem_22474 1)))
        (by omega)
  have hg : auxDef_7243 N q t ≤ 2 ^ (4 * z) := aux_lem_32471
    (aux_lem_563 (aux_lem_563 hl hN) hr) (by omega)
  generalize hn : aux_sym_4757 N q t + 1 = n at h_step_10881 ⊢
  have n₁ : z ≤ z * n := Nat.le_mul_of_pos_right z (by omega)
  have n₂ : z * n * 1024 ≤ P * n := (Nat.mul_right_comm _ _ _).trans_le
      (Nat.mul_le_mul_right n (by omega))
  have n₃ : P ≤ P * n := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_⟩
  swap
  · have hw : N.factorial ≤ 2 ^ (z * n) := aux_lem_32471 ((Nat.factorial_le_pow N).trans (aux_lem_194 hN N))
        (Nat.mul_le_mul_left z h_step_10881)
    exact aux_lem_32471
      (aux_lem_563 (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93 hg hr) (aux_lem_563 he hd)) hd) (aux_lem_22474 4))
          (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93
      (aux_lem_563 (aux_lem_563 (aux_lem_563 (aux_lem_22474 8) (aux_le_lem_93 hN (aux_lem_22474 1))) (aux_le_lem_93 he (aux_lem_22474 1)))
          (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93
      (aux_le_lem_93 (aux_le_lem_93 (aux_lem_563 (aux_lem_22474 16) (aux_lem_194 (aux_le_lem_93 hd (aux_lem_22474 1)) 2))
          (aux_lem_563 (aux_le_lem_93 hd (aux_lem_22474 1))
      (aux_lem_194 hN 2))) (aux_lem_563 (aux_le_lem_93 hd (aux_lem_22474 1)) hN)) (aux_lem_563 (aux_lem_22474 2) hN)) hd)
          (aux_lem_22474 3))) (aux_le_lem_93
      (aux_le_lem_93 (aux_lem_563 (aux_lem_563 (aux_lem_22474 16) (aux_lem_194 (aux_le_lem_93 hd (aux_lem_22474 1)) 2))
          (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93
      (aux_le_lem_93 (aux_le_lem_93 (aux_lem_22474 2) (aux_lem_563 hy hd)) (aux_lem_563 (aux_lem_563 (aux_le_lem_93 hd (aux_lem_22474 2)) hg) hy))
          (aux_lem_563 (aux_lem_563
      hg hy) hd)) hy) (aux_lem_563 (aux_lem_563 hr hy) hd)) (aux_lem_563 hr hd))) hN) (aux_lem_22474 1)))
          (aux_le_lem_93 (aux_lem_563 (aux_lem_22474 2) hw)
      (aux_lem_563 (aux_lem_563 (aux_lem_563 (aux_lem_22474 64) (aux_lem_194 (aux_le_lem_93 hd (aux_lem_22474 1)) 3))
          (aux_le_lem_93 hu (aux_lem_22474 1))) hN)))
      (aux_lem_22474 1))) (by omega)
  have hD : auxDef_9536 N q d t ≤ 2 ^ (17 * z) := aux_lem_32471
    (aux_lem_563 (aux_lem_563 hN (aux_le_lem_93 hl hs)) hT) (by omega)
  have hw : (auxDef_9536 N q d t + 2 * aux_sym_4757 N q t + 4) ^ (4 * aux_sym_4757 N q t + 2) ≤ 2 ^ (80 * (z * n)) :=
    aux_lem_32471 (aux_lem_194 (aux_lem_32471 (b := 20 * z) (aux_le_lem_93 (aux_le_lem_93 hD (aux_lem_563 (aux_lem_22474 2) hm)) (aux_lem_22474 4))
        (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hκ : auxDef_12147 N q d t ≤ 2 ^ (100 * (z * n)) := aux_lem_32471
    (aux_le_lem_93 hw (aux_lem_563 (aux_le_lem_93 hm (aux_lem_22474 1)) hD)) (by omega)
  have hc : auxDef_8862 N q d t u ≤ 2 ^ (150 * (z * n)) := aux_lem_32471
    (aux_lem_563 (aux_lem_563 (aux_lem_563 hd hN) (aux_le_lem_93 hu (aux_lem_22474 1)))
        (aux_le_lem_93 (aux_le_lem_93 (aux_lem_563 (aux_lem_563 (aux_lem_22474 2) hT) (aux_le_lem_93
    (aux_lem_563 (aux_lem_563 (aux_lem_22474 2) ha) he) (aux_lem_563 (aux_lem_22474 2) ha))) hT)
        (aux_lem_563 (aux_lem_563 (aux_lem_22474 2) hκ) hN))) (by
    omega)
  have hE : auxDef_985 N q d t u (d + 1) ≤ 2 ^ (3 * (P * n)) := by
    have e : (2 + z) * (d + 1) ≤ 2 * (z * (d + 1)) :=
        (Nat.mul_le_mul_right _ (show _ ≤ 2 * z by omega)).trans_eq (by ring)
    exact aux_lem_32471 (((Nat.le_add_right _ _).trans (aux_le_lem_1907 le_rfl (d + 1))).trans (aux_lem_563 (aux_lem_194
      (aux_lem_563 (show 4 ≤ 2 ^ 2 by norm_num) hd') _) (aux_le_lem_93 (aux_le_lem_93 hκ (aux_lem_22474 2)) hc))) (by omega)
  have h_step_42058 := (aux_mono_lem_129 N q d t u (Nat.le_succ d)).trans hE
  have hG : auxDef_873 N q d t u (d + 1) ≤ 2 ^ (4 * (P * n)) := aux_lem_32471
    (aux_le_lem_93 (aux_le_lem_93 (aux_lem_563 (aux_lem_22474 4) (aux_le_lem_93 h_step_42058 hκ)) (aux_lem_22474 2)) hc) (by omega)
  replace hw : aux_sym_10959 N q d t ≤ 2 ^ (30 * z) := aux_lem_32471
    (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93 (aux_lem_563 (aux_lem_563 (aux_lem_22474 4) ha) he) (aux_lem_563 (aux_lem_22474 4) ha))
        (aux_lem_563 (aux_lem_563 hg
    hy) (aux_le_lem_93 (aux_lem_563 (aux_lem_563 (aux_lem_22474 8) hd) hN) (aux_lem_22474 8)))) (aux_lem_563 (aux_lem_22474 4) hN))
        (aux_lem_22474 4)) (by omega)
  exact aux_lem_32471
    (aux_lem_194 (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93
        (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93
    (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93 (aux_le_lem_93 hN hq) hd) ht) hu) hm) hr) ha) hT) he) hg) hD) hκ) hc)
        hE) hG) hw) hy)
    (aux_lem_22474 10)) 8) (by omega)

theorem aux_le_lem_6173 : 1024 * (auxDef_8234 N q d t u * (d + 1)) ≤ aux_sym_16 N q d t u :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem aux_lem_451 (hN : 1 ≤ N) : Fintype.card (AuxNs2444 N q d) * d ≤ 2 ^ 15 * aux_sym_16 N q d t u ^ 3 := by
  have e : Fintype.card (AuxNs2444 N q d) ≤ 16 * (N ^ 2 * (q + 1)) * (d + 1) := by
    have h₁ : N * (N - 1) ≤ N ^ 2 := sq N ▸ Nat.mul_le_mul_left N (Nat.sub_le N 1)
    have h₂ : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm (N - 1) N]
    nlinarith [Nat.mul_le_mul_left d h₁, Nat.mul_le_mul_left q h₁, Nat.mul_le_mul_left q h₂,
      Nat.mul_le_mul_left d (hN.trans h₂), Nat.mul_le_mul_left q (hN.trans h₂),
          Nat.zero_le (N ^ 2 * q * d)]
  have c : N ^ 2 * (q + 1) ≤ auxDef_10860 N q ^ 3 :=
    (aux_lem_32471 (Nat.lt_pow_succ_log_self one_lt_two _).le (by omega)).trans_eq (pow_mul 2 _ 3)
  have s : (d + 1) * auxDef_10860 N q ≤ aux_sym_16 N q d t u := Nat.mul_le_mul_right _
    ((Nat.le_mul_of_pos_left _ (by unfold auxDef_8234; omega)).trans
        (Nat.le_mul_of_pos_left _ (by norm_num)))
  calc _ ≤ 16 * auxDef_10860 N q ^ 3 * (d + 1) * (d + 1) ^ 2 := Nat.mul_le_mul (e.trans (by gcongr))
        (d.le_succ.trans (Nat.le_self_pow two_ne_zero _))
    _ = 16 * ((d + 1) * auxDef_10860 N q) ^ 3 := by ring
    _ ≤ _ := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left s 3)

theorem aux_le_lem_1236 (hN : 1 ≤ N) : auxDef_8234 N q d t u * 1024 ≤ aux_sym_16 N q d t u * (aux_sym_4757 N q t + 1) ∧
    aux_sym_16 N q d t u * (aux_sym_4757 N q t + 1) ≤ aux_sym_16 N q d t u ^ 7 * (aux_sym_4757 N q t + 1) ^ 3 :=
  ⟨(((mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ d.succ_pos))).trans
      aux_le_lem_6173).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)⟩

theorem aux_le_lem_2231 (hN : 1 ≤ N) : (auxDef_10945 auxDef_3990 (Fintype.card (AuxNs2444 N q d) * d) (d + 1)
    (aux_sym_4757 N q t + 1)
    (AuxNs4956.auxDef_10304 (5 * aux_sym_825 N q d t u ^ 2)) +
        1) * AuxNs4956.auxDef_10304 (5 * aux_sym_825 N q d t u ^ 2) ≤
            2 ^ auxDef_10145 N q d t u := by
  have h := aux_lem_724 (q := q) (d := d) (t := t) (u := u) hN
  have hz := h.aux_sym_9646
  have hP := aux_le_lem_6173 (N := N) (q := q) (d := d) (t := t) (u := u)
  have z₁ : auxDef_8234 N q d t u ≤ auxDef_8234 N q d t u * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  have z₂ : d + 1 ≤ auxDef_8234 N q d t u * (d + 1) := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨s₁, s₂⟩ := aux_le_lem_1236 (q := q) (d := d) (t := t) (u := u) hN
  have hk := aux_lem_32471 (b := 2 ^ 17 * (aux_sym_16 N q d t u * (aux_sym_4757 N q t + 1)))
    (aux_le_lem_8958 (by omega) (aux_lem_563 (show 5 ≤ 2 ^ 3 by norm_num) (aux_lem_194 (h.aux_decl_373 hP).1 2))) (by omega)
  have hB := aux_le_lem_9840 (s := d + 1) (by omega) (by omega) (aux_lem_451 hN) (Nat.succ_pos _)
    (aux_lem_32471 (aux_lem_563 (show 4 ≤ 2 ^ 2 by norm_num) h.order) (by omega)) hk
  refine aux_lem_32471 (aux_lem_563 (aux_le_lem_44 hB) hk) ?_
  rw [auxDef_10145, mul_assoc (_ ^ 7), ← pow_succ]
  generalize aux_sym_16 N q d t u ^ 7 * (aux_sym_4757 N q t + 1) ^ 3 = w at s₂ ⊢
  omega

theorem log_le_lem_293 {n R t' : ℕ} (hn : 2 ≤ n) (h₁ : 1 ≤ N) (hN : N ≤ 2 ^ n)
    (ht : t' + 1 ≤ 4 * (n + R + 1) * (n ^ 2 * (t + 1)))
    (hu : u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1)) :
    auxDef_10145 N (R ^ n) d t' u ≤ 2 ^ 109 * ((16 * (n + R + 1)) ^ (3 * n + 38) *
      ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7)) := by
  have log : ∀ {x a : ℕ}, x ≤ 2 ^ a → Nat.log 2 x ≤ a := fun h =>
    (Nat.log_mono_right h).trans_eq (Nat.log_pow one_lt_two _)
  have hdt := (Nat.lt_pow_succ_log_self one_lt_two ((d + 1) * (t + 1))).le
  have hd := (Nat.le_mul_of_pos_right (d + 1) t.succ_pos).trans hdt
  have ht₀ := (Nat.le_mul_of_pos_left (t + 1) d.succ_pos).trans hdt
  have hq : R ^ n + 1 ≤ (n + R + 1) ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
  have hR := aux_lem_194 (aux_lem_22474 R) n
  have sq : R * n + 3 * n + R + 3 ≤ (n + R + 1) ^ 2 := by
    nlinarith [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have hb : aux_sym_949 N (R ^ n) ≤ (n + R + 1) ^ 2 := by
    have := log (aux_lem_563 (aux_lem_563 (show 8 ≤ 2 ^ 3 by norm_num) (aux_le_lem_44 hR)) hN)
    unfold aux_sym_949
    omega
  have hρ := aux_lem_22474 (n + R + 1)
  have hb' := hb.trans (aux_lem_194 hρ 2)
  have ht' := ht.trans (aux_lem_563 (aux_lem_563 (aux_lem_22474 4) hρ) (aux_lem_563 (aux_lem_194 (aux_lem_22474 n) 2) ht₀))
  have hl := log (x := aux_sym_9521 N (R ^ n) t') (aux_lem_563
      (aux_lem_563 (aux_lem_563 (show 16 ≤ 2 ^ 4 by norm_num) hN) (aux_le_lem_93 (aux_le_lem_93 hb'
    (aux_lem_563 (aux_lem_22474 2) (aux_le_lem_93 (aux_le_lem_93 hN (aux_lem_563 (aux_le_lem_44 hb') hN)) hb'))) (aux_lem_22474 4))) ht')
  have hu' := log (aux_le_lem_44 (hu.trans (aux_lem_563 (aux_lem_563
      (aux_lem_563 (aux_lem_563 (aux_lem_22474 2) hR) (aux_lem_194 (aux_lem_22474 n) 2)) hρ) ht₀)))
  have hY : auxDef_10860 N (R ^ n) ^ 3 ≤ 8 * (4 * (n + R + 1)) ^ n :=
    calc _ ≤ 2 ^ (3 + Nat.log 2 (N ^ 2 * (R ^ n + 1))) := aux_lem_32471 (aux_lem_194 le_rfl 3) (by omega)
      _ ≤ 8 * ((2 ^ n) ^ 2 * (n + R + 1) ^ n) := (pow_add 2 3 _).trans_le (Nat.mul_le_mul_left _
          ((Nat.pow_log_le_self 2 (by positivity)).trans
              (Nat.mul_le_mul (Nat.pow_le_pow_left hN 2) hq)))
      _ = _ := by rw [mul_pow, show 4 ^ n = 2 ^ n * 2 ^ n from mul_pow 2 2 n, pow_two]
  have hq' := log (aux_le_lem_44 hR)
  have hd' := log hd
  have h_step_19978 : n ≤ n + R + 1 := by omega
  rw [auxDef_10145, aux_sym_16, auxDef_8234, aux_eq_lem_6702 h₁, auxDef_14030]
  generalize hL : Nat.log 2 ((d + 1) * (t + 1)) + 1 = L at *
  have L₁ : (n + R + 1) ^ 2 ≤ (n + R + 1) ^ 2 * L := Nat.le_mul_of_pos_right _ (by omega)
  have L₂ : 9 * L ≤ (n + R + 1) ^ 2 * L := Nat.mul_le_mul_right _ (by omega)
  generalize hz : 3 * (_ + Nat.log 2 (u + 1)) + 64 = z
  have z₁ : z ≤ 64 * ((n + R + 1) ^ 2 * L) := by omega
  have Y₁ : auxDef_10860 N (R ^ n) ^ 7 ≤ (8 * (4 * (n + R + 1)) ^ n) ^ 3 :=
    ((Nat.pow_le_pow_right (Nat.two_pow_pos _) (by norm_num)).trans_eq (pow_mul _ 3 3)).trans
        (Nat.pow_le_pow_left hY 3)
  generalize n + R + 1 = ρ at *
  calc _ ≤ 2 ^ 86 * ((1024 * (64 * (ρ ^ 2 * L) * (d + 1))) ^ 7 * (8 * (4 * ρ) ^ n) ^ 3 *
        ((64 * 2 ^ n * (4 * ρ * (ρ ^ 2 * (t + 1)))) ^ 2 * (2 * ρ ^ 2)) ^ 3) := by
        rw [mul_pow _ (auxDef_10860 _ _)]
        gcongr
        exact ht.trans (by gcongr)
    _ = 2 ^ 106 * (((2 * 2 * (4 * ρ)) ^ n) ^ 3 * (16 * ρ) ^ 38 * ((d + 1) ^ 7 * (t +
        1) ^ 6 * L ^ 7)) := by
        simp only [mul_pow _ _ n]
        ring
    _ ≤ _ := by
        rw [show 2 * 2 * (4 * ρ) = 16 * ρ by ring, ← pow_mul, ← pow_add, mul_comm n]
        exact Nat.mul_le_mul_right _ (by norm_num)

end aux_sym_4781.AuxNs4098.AuxNs2724
