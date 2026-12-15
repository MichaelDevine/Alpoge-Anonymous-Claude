module
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

namespace Corollaries.Integral
open Arithmetic2.V.EffectiveForm

def coreArithmeticDef_2220 (G : ℕ → ℕ) (d H : ℕ) : ℕ :=
  let g := 10 ^ 4 * (40400 * (G d + 1) + 1)
  let B := 25 + 6 * H + 4 * G g
  let D := G d * (1 + 10100 * (1 + B) + H)
  2 * G g + 20 + G (d + 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * D + 2 * G g + 10))) ^ 2

private lemma abelian_heights_le_lem_4 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b x i : ℕ} (j : ℕ) (hx : x ≤ G^[i] b)
    (hij : i ≤ j := by norm_num) : x ≤ G^[j] b :=
  hx.trans ((core_arithmetic_eq_lem_4820 G hG).2.2.2.1 i j b b hij le_rfl)

private lemma core_arithmetic_le_lem_3560 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b c : ℕ) (hc : c ≤ 10 ^ 9 := by norm_num) :
    c ≤ G^[3] b :=
  hc.trans ((core_arithmetic_eq_lem_4820 G hG).2.2.2.2.2.1 b)

private lemma artin_galois_le_lem_3310 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x + y ≤ G^[k + 1] b :=
  ((core_arithmetic_eq_lem_4820 G hG).2.2.2.2.1 k b x y (abelian_heights_le_lem_4 hG k hx hi) (abelian_heights_le_lem_4 hG k hy hj)).1

private lemma artin_galois_le_lem_1806 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x * y ≤ G^[k + 1] b :=
  ((core_arithmetic_eq_lem_4820 G hG).2.2.2.2.1 k b x y (abelian_heights_le_lem_4 hG k hx hi) (abelian_heights_le_lem_4 hG k hy hj)).2.1

private lemma matrix_linear_le_lem_1186 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x ^ y ≤ G^[k + 1] b :=
  ((core_arithmetic_eq_lem_4820 G hG).2.2.2.2.1 k b x y (abelian_heights_le_lem_4 hG k hx hi) (abelian_heights_le_lem_4 hG k hy hj)).2.2.1

private lemma artin_galois_le_lem_438 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b x i : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hi : i ≤ k := by norm_num) : G x ≤ G^[k + 1] b :=
  ((core_arithmetic_eq_lem_4820 G hG).2.2.2.2.1 k b x x (abelian_heights_le_lem_4 hG k hx hi)
    (abelian_heights_le_lem_4 hG k hx hi)).2.2.2.2.2

theorem core_arithmetic_le_lem_4798 {G G' : ℕ → ℕ} (h : Lift G G') (d H : ℕ) :
    d * (coreArithmeticDef_2220 G d H + 1) + 5 ≤ G' (d + H) := by
  obtain ⟨hG, hG'⟩ := h
  have hd : d ≤ G^[0] (d + H) := Nat.le_add_right d H
  have hH : H ≤ G^[0] (d + H) := Nat.le_add_left H d
  have h_eq_hyp_7670 : G d ≤ G^[0 + 1] (d + H) := artin_galois_le_lem_438 hG 0 hd
  have hg : 10 ^ 4 * (40400 * (G d + 1) + 1) ≤ G^[6 + 1] (d + H) :=
    artin_galois_le_lem_1806 hG 6 (core_arithmetic_le_lem_3560 hG _ (10 ^ 4)) (artin_galois_le_lem_3310 hG 5
      (artin_galois_le_lem_1806 hG 4 (core_arithmetic_le_lem_3560 hG _ 40400) (artin_galois_le_lem_3310 hG 3 h_eq_hyp_7670 (core_arithmetic_le_lem_3560 hG _ 1)))
      (core_arithmetic_le_lem_3560 hG _ 1))
  have h_le_hyp_724 : G (10 ^ 4 * (40400 * (G d + 1) + 1)) ≤ G^[7 + 1] (d + H) := artin_galois_le_lem_438 hG 7 hg
  have hB : 25 + 6 * H + 4 * G (10 ^ 4 * (40400 * (G d + 1) + 1)) ≤ G^[9 + 1] (d + H) :=
    artin_galois_le_lem_3310 hG 9 (artin_galois_le_lem_3310 hG 4 (core_arithmetic_le_lem_3560 hG _ 25)
      (artin_galois_le_lem_1806 hG 3 (core_arithmetic_le_lem_3560 hG _ 6) hH)) (artin_galois_le_lem_1806 hG 8 (core_arithmetic_le_lem_3560 hG _ 4) h_le_hyp_724)
  simp only [coreArithmeticDef_2220]
  generalize 10 ^ 4 * (40400 * (G d + 1) + 1) = g at h_le_hyp_724 hB ⊢
  generalize 25 + 6 * H + 4 * G g = B at hB ⊢
  have hB' : 10100 * (1 + B) ≤ G^[11 + 1] (d + H) :=
    artin_galois_le_lem_1806 hG 11 (core_arithmetic_le_lem_3560 hG _ 10100) (artin_galois_le_lem_3310 hG 10 (core_arithmetic_le_lem_3560 hG _ 1) hB)
  have hA : 1 + 10100 * (1 + B) ≤ G^[12 + 1] (d + H) := artin_galois_le_lem_3310 hG 12 (core_arithmetic_le_lem_3560 hG _ 1) hB'
  have hD : G d * (1 + 10100 * (1 + B) + H) ≤ G^[14 + 1] (d + H) :=
    artin_galois_le_lem_1806 hG 14 h_eq_hyp_7670 (artin_galois_le_lem_3310 hG 13 hA hH)
  generalize G d * (1 + 10100 * (1 + B) + H) = D at hD ⊢
  have h2g : 2 * G g ≤ G^[8 + 1] (d + H) := artin_galois_le_lem_1806 hG 8 (core_arithmetic_le_lem_3560 hG _ 2) h_le_hyp_724
  have hE : 10100 * (1 + B) + H + 2 * D + 2 * G g + 10 ≤ G^[18 + 1] (d + H) :=
    artin_galois_le_lem_3310 hG 18 (artin_galois_le_lem_3310 hG 17 (artin_galois_le_lem_3310 hG 16 (artin_galois_le_lem_3310 hG 12 hB' hH)
      (artin_galois_le_lem_1806 hG 15 (core_arithmetic_le_lem_3560 hG _ 2) hD)) h2g) (core_arithmetic_le_lem_3560 hG _ 10)
  have hsq : G (d + 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * D + 2 * G g + 10))) ^ 2 ≤
      G^[23 + 1] (d + H) :=
    matrix_linear_le_lem_1186 hG 23 (artin_galois_le_lem_438 hG 22 (artin_galois_le_lem_3310 hG 21 hd (artin_galois_le_lem_1806 hG 20
      (core_arithmetic_le_lem_3560 hG _ 100) (artin_galois_le_lem_3310 hG 19 hA hE)))) (core_arithmetic_le_lem_3560 hG _ 2)
  have hS := artin_galois_le_lem_3310 hG 24 (artin_galois_le_lem_3310 hG 9 h2g (core_arithmetic_le_lem_3560 hG _ 20)) hsq
  have hT := artin_galois_le_lem_3310 hG 27 (artin_galois_le_lem_1806 hG 26 hd (artin_galois_le_lem_3310 hG 25 hS
    (core_arithmetic_le_lem_3560 hG _ 1))) (core_arithmetic_le_lem_3560 hG (d + H) 5)
  exact (abelian_heights_le_lem_4 hG 99 hT).trans (hG' _)

end Corollaries.Integral
