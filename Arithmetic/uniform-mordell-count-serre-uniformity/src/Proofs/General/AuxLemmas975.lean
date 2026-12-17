module
public import Proofs.General.AuxLeLemmas21

@[expose] public section

namespace AuxNs3019.Integral
open aux_sym_5167.V.aux_sym_7037

def auxDef_10657 (G : ℕ → ℕ) (d H : ℕ) : ℕ :=
  let g := 10 ^ 4 * (40400 * (G d + 1) + 1)
  let B := 25 + 6 * H + 4 * G g
  let D := G d * (1 + 10100 * (1 + B) + H)
  2 * G g + 20 + G (d + 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * D + 2 * G g + 10))) ^ 2

private lemma aux_le_lem_11 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b x i : ℕ} (j : ℕ) (hx : x ≤ G^[i] b)
    (hij : i ≤ j := by norm_num) : x ≤ G^[j] b :=
  hx.trans ((aux_lem_6251 G hG).2.2.2.1 i j b b hij le_rfl)

private lemma aux_le_lem_5423 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b c : ℕ) (hc : c ≤ 10 ^ 9 := by norm_num) :
    c ≤ G^[3] b :=
  hc.trans ((aux_lem_6251 G hG).2.2.2.2.2.1 b)

private lemma aux_le_lem_9459 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x + y ≤ G^[k + 1] b :=
  ((aux_lem_6251 G hG).2.2.2.2.1 k b x y (aux_le_lem_11 hG k hx hi) (aux_le_lem_11 hG k hy hj)).1

private lemma aux_le_lem_5201 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x * y ≤ G^[k + 1] b :=
  ((aux_lem_6251 G hG).2.2.2.2.1 k b x y (aux_le_lem_11 hG k hx hi) (aux_le_lem_11 hG k hy hj)).2.1

private lemma aux_le_lem_5100 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x ^ y ≤ G^[k + 1] b :=
  ((aux_lem_6251 G hG).2.2.2.2.1 k b x y (aux_le_lem_11 hG k hx hi) (aux_le_lem_11 hG k hy hj)).2.2.1

private lemma aux_le_lem_1331 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b x i : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hi : i ≤ k := by norm_num) : G x ≤ G^[k + 1] b :=
  ((aux_lem_6251 G hG).2.2.2.2.1 k b x x (aux_le_lem_11 hG k hx hi)
    (aux_le_lem_11 hG k hx hi)).2.2.2.2.2

theorem aux_le_lem_7422 {G G' : ℕ → ℕ} (h : Lift G G') (d H : ℕ) :
    d * (auxDef_10657 G d H + 1) + 5 ≤ G' (d + H) := by
  obtain ⟨hG, hG'⟩ := h
  have hd : d ≤ G^[0] (d + H) := Nat.le_add_right d H
  have hH : H ≤ G^[0] (d + H) := Nat.le_add_left H d
  have h_step_43943 : G d ≤ G^[0 + 1] (d + H) := aux_le_lem_1331 hG 0 hd
  have hg : 10 ^ 4 * (40400 * (G d + 1) + 1) ≤ G^[6 + 1] (d + H) :=
    aux_le_lem_5201 hG 6 (aux_le_lem_5423 hG _ (10 ^ 4)) (aux_le_lem_9459 hG 5
      (aux_le_lem_5201 hG 4 (aux_le_lem_5423 hG _ 40400) (aux_le_lem_9459 hG 3 h_step_43943 (aux_le_lem_5423 hG _ 1)))
      (aux_le_lem_5423 hG _ 1))
  have h_step_2695 : G (10 ^ 4 * (40400 * (G d + 1) + 1)) ≤ G^[7 + 1] (d + H) := aux_le_lem_1331 hG 7 hg
  have hB : 25 + 6 * H + 4 * G (10 ^ 4 * (40400 * (G d + 1) + 1)) ≤ G^[9 + 1] (d + H) :=
    aux_le_lem_9459 hG 9 (aux_le_lem_9459 hG 4 (aux_le_lem_5423 hG _ 25)
      (aux_le_lem_5201 hG 3 (aux_le_lem_5423 hG _ 6) hH)) (aux_le_lem_5201 hG 8 (aux_le_lem_5423 hG _ 4) h_step_2695)
  simp only [auxDef_10657]
  generalize 10 ^ 4 * (40400 * (G d + 1) + 1) = g at h_step_2695 hB ⊢
  generalize 25 + 6 * H + 4 * G g = B at hB ⊢
  have hB' : 10100 * (1 + B) ≤ G^[11 + 1] (d + H) :=
    aux_le_lem_5201 hG 11 (aux_le_lem_5423 hG _ 10100) (aux_le_lem_9459 hG 10 (aux_le_lem_5423 hG _ 1) hB)
  have hA : 1 + 10100 * (1 + B) ≤ G^[12 + 1] (d + H) := aux_le_lem_9459 hG 12 (aux_le_lem_5423 hG _ 1) hB'
  have hD : G d * (1 + 10100 * (1 + B) + H) ≤ G^[14 + 1] (d + H) :=
    aux_le_lem_5201 hG 14 h_step_43943 (aux_le_lem_9459 hG 13 hA hH)
  generalize G d * (1 + 10100 * (1 + B) + H) = D at hD ⊢
  have h2g : 2 * G g ≤ G^[8 + 1] (d + H) := aux_le_lem_5201 hG 8 (aux_le_lem_5423 hG _ 2) h_step_2695
  have hE : 10100 * (1 + B) + H + 2 * D + 2 * G g + 10 ≤ G^[18 + 1] (d + H) :=
    aux_le_lem_9459 hG 18 (aux_le_lem_9459 hG 17 (aux_le_lem_9459 hG 16 (aux_le_lem_9459 hG 12 hB' hH)
      (aux_le_lem_5201 hG 15 (aux_le_lem_5423 hG _ 2) hD)) h2g) (aux_le_lem_5423 hG _ 10)
  have hsq : G (d + 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * D + 2 * G g + 10))) ^ 2 ≤
      G^[23 + 1] (d + H) :=
    aux_le_lem_5100 hG 23 (aux_le_lem_1331 hG 22 (aux_le_lem_9459 hG 21 hd (aux_le_lem_5201 hG 20
      (aux_le_lem_5423 hG _ 100) (aux_le_lem_9459 hG 19 hA hE)))) (aux_le_lem_5423 hG _ 2)
  have hS := aux_le_lem_9459 hG 24 (aux_le_lem_9459 hG 9 h2g (aux_le_lem_5423 hG _ 20)) hsq
  have hT := aux_le_lem_9459 hG 27 (aux_le_lem_5201 hG 26 hd (aux_le_lem_9459 hG 25 hS
    (aux_le_lem_5423 hG _ 1))) (aux_le_lem_5423 hG (d + H) 5)
  exact (aux_le_lem_11 hG 99 hT).trans (hG' _)

end AuxNs3019.Integral
