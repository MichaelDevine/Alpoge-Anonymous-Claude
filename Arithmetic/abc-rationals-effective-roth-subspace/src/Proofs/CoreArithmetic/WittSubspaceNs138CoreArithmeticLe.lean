import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart4
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLe
import Proofs.CoreArithmetic.WittSubspaceNs696CoreArithmetic3714

namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2

section IsArtinGaloisLePred26
variable {X x z a b : ℕ}

private theorem core_arithmetic_le_lem_5840 (h : x ≤ X ^ a) (h' : z ≤ X ^ b) : x * z ≤ X ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add X a b).symm

private theorem core_arithmetic_le_lem_158 (h : x ≤ X ^ a) (k : ℕ) : x ^ k ≤ X ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul X a k).symm

private theorem core_arithmetic_le_lem_1690 (hX : 2 ≤ X) (h : x ≤ X ^ a) (hab : a ≤ b) : x ≤ X ^ b :=
  h.trans (Nat.pow_le_pow_right (by omega) hab)

private theorem core_arithmetic_le_lem_1744 (hX : 2 ≤ X) (h : x ≤ X ^ a) (h' : z ≤ X ^ b) (hab : b ≤ a) :
    x + z ≤ X ^ (a + 1) := by
  have h₁ := core_arithmetic_le_lem_1690 hX h' hab
  have h₂ : 2 * X ^ a ≤ X ^ (a + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hX
  omega

private theorem core_arithmetic_le_lem_2476 (hX : 2 ≤ X) (h : x ≤ X ^ a) : x + 1 ≤ X ^ (a + 1) :=
  core_arithmetic_le_lem_1744 hX h (b := 0) (by simp) (Nat.zero_le a)

private theorem core_arithmetic_le_lem_2158 (hX : 2 ≤ X) (h : x ≤ 2 ^ a) : x ≤ X ^ a :=
  h.trans (Nat.pow_le_pow_left hX a)

end IsArtinGaloisLePred26

private theorem core_arithmetic_le_lem_6418 (k : ℕ) : MatrixLinearNs2016.wittSubspaceDef_782 k ≤ (k + 2) ^ 23 := by
  have hX : 2 ≤ k + 2 := by omega
  have h₁ : k + 1 ≤ (k + 2) ^ 1 := by simp
  have h₂ : k + 2 ≤ (k + 2) ^ 1 := by simp
  have hR : MatrixLinearNs2016.wittSubspaceDef_344 k k ≤ (k + 2) ^ 14 := by
    unfold MatrixLinearNs2016.wittSubspaceDef_344
    exact core_arithmetic_le_lem_1690 hX (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_5840
      (core_arithmetic_le_lem_2158 hX (show 128 ≤ 2 ^ 7 by norm_num)) (core_arithmetic_le_lem_158 h₂ 2))
      (core_arithmetic_le_lem_158 h₂ 5))
      (by norm_num)
  have hN : MatrixLinearNs2016.wittSubspaceDef_982 k ≤ (k + 2) ^ 9 := by
    unfold MatrixLinearNs2016.wittSubspaceDef_982
    exact core_arithmetic_le_lem_1690 hX (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_2158 hX (show 16 ≤ 2 ^ 4 by norm_num))
      (core_arithmetic_le_lem_158 h₂ 5)) (by norm_num)
  have hT : MatrixLinearNs2016.wittSubspaceDef_212 k ≤ (k + 2) ^ 7 := by
    unfold MatrixLinearNs2016.wittSubspaceDef_212
    exact core_arithmetic_le_lem_1690 hX (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_2158 hX (show 16 ≤ 2 ^ 4 by norm_num))
      (core_arithmetic_le_lem_158 h₁ 3)) (by norm_num)
  have hS : MatrixLinearNs2016.wittSubspaceDef_344 k k + MatrixLinearNs2016.wittSubspaceDef_982 k +
      MatrixLinearNs2016.wittSubspaceDef_212 k ≤ (k + 2) ^ 16 :=
    core_arithmetic_le_lem_1744 hX (core_arithmetic_le_lem_1744 hX hR hN (by norm_num)) hT (by norm_num)
  unfold MatrixLinearNs2016.wittSubspaceDef_782
  exact core_arithmetic_le_lem_1690 hX (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_5840
    (core_arithmetic_le_lem_2158 hX (show 32 ≤ 2 ^ 5 by norm_num)) (core_arithmetic_le_lem_158 h₁ 2)) hS) (by norm_num)

private theorem core_arithmetic_le_lem_6076 {b v : ℕ} (core_arithmetic_eq_lem_15176 : 2 ≤ v) (hb : b ≤ 30 * v ^ 5) :
    EffectiveAbcEngine.coreArithmeticDef_2584 b ^ 2 ≤ 85 * v := by
  have h₁ : v ^ 5 ≤ 2 ^ (v * 5) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5).trans_eq (pow_mul 2 v 5).symm
  have h₂ : 6 * b ≤ 2 ^ (8 + v * 5) := by
    rw [pow_add]
    have : 6 * b ≤ 256 * v ^ 5 := by omega
    exact this.trans (Nat.mul_le_mul_left _ h₁)
  have := EffectiveAbcEngine.core_arithmetic_le_lem_448 h₂
  omega

private theorem core_arithmetic_le_lem_6628 {X v c n E : ℕ} (core_arithmetic_eq_lem_15176 : 2 ≤ v) (h_le_hyp_15368 : v ≤ X)
    (hc : c ≤ 30 * v ^ 4) (hn : n ≤ v) (hE : E ≤ X ^ (3136 * v)) :
    EffectiveAbcEngine.coreArithmeticDef_2604 c n E ≤ X ^ (400000 * v ^ 8) := by
  have hX : 2 ≤ X := core_arithmetic_eq_lem_15176.trans h_le_hyp_15368
  have core_arithmetic_mem_lem_832 : c * n ≤ 30 * v ^ 5 :=
    (Nat.mul_le_mul hc hn).trans_eq (by ring)
  have hd := core_arithmetic_le_lem_6076 core_arithmetic_eq_lem_15176 core_arithmetic_mem_lem_832
  have hl : Nat.log 2 n + 2 ≤ 2 * v := by have := Nat.log_le_self 2 n; omega
  have e₁ : c * (Nat.log 2 n + 2) * n ^ 2 * EffectiveAbcEngine.coreArithmeticDef_2584 (c * n) ^ 2 ≤ 5100 * v ^ 8 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc hl) (Nat.pow_le_pow_left hn 2)) hd).trans_eq
      (by ring)
  have h_le_hyp_10828 : v ≤ X ^ 1 := by simpa using h_le_hyp_15368
  have h_le_hyp_11888 : n ≤ X ^ 1 := by simpa using hn.trans h_le_hyp_15368
  have h₁ : 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * EffectiveAbcEngine.coreArithmeticDef_2584 (c * n) ^ 2) ≤
      X ^ (2 + 5100 * v ^ 8) :=
    core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_2158 hX (show 4 ≤ 2 ^ 2 by norm_num))
      (core_arithmetic_le_lem_2158 hX (Nat.pow_le_pow_right two_pos e₁))
  have hd' : EffectiveAbcEngine.coreArithmeticDef_2584 (c * n) ^ 2 ≤ X ^ (7 + 1) :=
    hd.trans (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_2158 hX (show 85 ≤ 2 ^ 7 by norm_num)) h_le_hyp_10828)
  have h_le_hyp_7820 : v ^ 5 ≤ X ^ (1 * 5) := core_arithmetic_le_lem_158 h_le_hyp_10828 5
  have h_le_hyp_5290 : c * n ≤ X ^ (5 + 1 * 5) :=
    core_arithmetic_mem_lem_832.trans (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_2158 hX (show 30 ≤ 2 ^ 5 by norm_num)) h_le_hyp_7820)
  have h₂ : 128 * n ^ 3 * EffectiveAbcEngine.coreArithmeticDef_2584 (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4 ≤
      X ^ (12600 * v) :=
    core_arithmetic_le_lem_1690 hX (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_5840
      (core_arithmetic_le_lem_2158 hX (show 128 ≤ 2 ^ 7 by norm_num)) (core_arithmetic_le_lem_158 h_le_hyp_11888 3)) hd')
      (core_arithmetic_le_lem_158 h_le_hyp_5290 4)) (core_arithmetic_le_lem_158 hE 4)) (by omega)
  have e₂ : 12600 * v * (c * n) ≤ 378000 * v ^ 6 :=
    (Nat.mul_le_mul_left _ core_arithmetic_mem_lem_832).trans_eq (by ring)
  have h₃ := core_arithmetic_le_lem_1690 hX (core_arithmetic_le_lem_158 h₂ (c * n)) e₂
  have h_le_hyp_14142 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_hyp_7926 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  unfold EffectiveAbcEngine.coreArithmeticDef_2604
  exact core_arithmetic_le_lem_1690 hX (core_arithmetic_le_lem_5840 h₁ h₃) (by omega)

private theorem core_arithmetic_le_lem_5172 {X v n m : ℕ} (core_arithmetic_eq_lem_15176 : 2 ≤ v) (h_le_hyp_15368 : v ≤ X) (hn : n ≤ v)
    (hm : m ≤ X ^ (1000000 * v ^ 8)) :
    EffectiveAbcEngine.coreArithmeticDef_850 n m ≤ X ^ (816200000000000 * v ^ 9) := by
  have hX : 2 ≤ X := core_arithmetic_eq_lem_15176.trans h_le_hyp_15368
  have h_le_hyp_9716 : v ^ 2 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_hyp_7926 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hn2 : n ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left hn 2
  have h₁ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2) ≤ X ^ (700000000 * v ^ 8) :=
    core_arithmetic_le_lem_1690 hX (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_158 (core_arithmetic_le_lem_5840
      (core_arithmetic_le_lem_2158 hX (show 100 ≤ 2 ^ 7 by norm_num)) (core_arithmetic_le_lem_158 hm 3)) 200)
      (core_arithmetic_le_lem_158 (core_arithmetic_le_lem_2158 hX (show 3 ≤ 2 ^ 2 by norm_num)) _)) (by omega)
  have ho : E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530 ≤ 1166000 * v := by
    unfold E.CoreArithmeticNs3914.coreArithmeticDef_50 coreArithmeticDef_2508
    omega
  have e : 700000000 * v ^ 8 * (E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530) ≤ 816200000000000 * v ^ 9 :=
    (Nat.mul_le_mul_left _ ho).trans_eq (by ring)
  unfold EffectiveAbcEngine.coreArithmeticDef_850
  exact core_arithmetic_le_lem_1690 hX (core_arithmetic_le_lem_158 h₁ _) e

private theorem core_arithmetic_le_lem_5194 {y s n k : ℕ} (hs : s ≤ y) (hn : n ≤ y) (hyk : y ≤ k) :
    (EffectiveAbcEngine.coreArithmeticDef_2280 EffectiveAbcEngine.coreArithmeticDef_850 (y ^ 2 + 1) s n (MatrixLinearNs2016.wittSubspaceDef_782
        k) + 1) * MatrixLinearNs2016.wittSubspaceDef_782 k ≤
      (k + 2) ^ (y + 2) ^ 100 := by
  set X := k + 2 with h_step_hyp_53260
  set v := y + 2 with h_step_hyp_52626
  have hX : 2 ≤ X := by omega
  have core_arithmetic_eq_lem_15176 : 2 ≤ v := by omega
  have h_le_hyp_15368 : v ≤ X := by omega
  have hK := core_arithmetic_le_lem_6418 k
  rw [← h_step_hyp_53260] at hK
  have h_le_hyp_9886 : v ≤ v ^ 6 := Nat.le_self_pow (by norm_num) v
  have h_le_hyp_4888 : v ^ 6 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_hyp_14142 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_hyp_7926 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have h_le_hyp_3786 : v ^ 8 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_hyp_2444 : 1 ≤ v ^ 9 := Nat.one_le_pow _ _ (by omega)
  have hA : (4 * s + 2) * (y ^ 2 + 1) ≤ 6 * v ^ 3 :=
    (Nat.mul_le_mul (show 4 * s + 2 ≤ 6 * v by omega)
      (show y ^ 2 + 1 ≤ v ^ 2 by nlinarith)).trans_eq
      (by ring)
  have hc : (2 * s + 3) * ((4 * s + 2) * (y ^ 2 + 1)) ≤ 30 * v ^ 4 :=
    (Nat.mul_le_mul (show 2 * s + 3 ≤ 5 * v by omega) hA).trans_eq (by ring)
  have hk₁ : 1000 * MatrixLinearNs2016.wittSubspaceDef_782 k ^ 8 ≤ X ^ (10 + 23 * 8) :=
    core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_2158 hX (show 1000 ≤ 2 ^ 10 by norm_num)) (core_arithmetic_le_lem_158 hK 8)
  have hY : 2 * (1000 * MatrixLinearNs2016.wittSubspaceDef_782 k ^ 8) + 2 ≤ X ^ 196 :=
    core_arithmetic_le_lem_1690 hX (core_arithmetic_le_lem_1744 hX (core_arithmetic_le_lem_5840 (show 2 ≤ X ^ 1 by simpa using hX) hk₁)
      (show 2 ≤ X ^ 1 by simpa using hX) (by norm_num)) (by norm_num)
  set k₁ := 1000 * MatrixLinearNs2016.wittSubspaceDef_782 k ^ 8 with h_step_hyp_18956
  set a₁ := (4 * s + 2) * (y ^ 2 + 1) with h_step_hyp_44778
  have eT : 196 * ((4 * s + 14) * ((2 * s + 3) * a₁ * n) + 10 * (s + 2)) ≤ 109760 * v ^ 6 := by
    have : (4 * s + 14) * ((2 * s + 3) * a₁ * n) ≤ 540 * v ^ 6 :=
      (Nat.mul_le_mul (show 4 * s + 14 ≤ 18 * v by omega) (Nat.mul_le_mul (Nat.mul_le_mul
        (show 2 * s + 3 ≤ 5 * v by omega) hA) (show n ≤ v by omega))).trans_eq (by ring)
    omega
  have hT : MatrixLinearNs1664.coreArithmeticDef_2322 a₁ s n k₁ ≤ X ^ (109760 * v ^
      6) := by
    unfold MatrixLinearNs1664.coreArithmeticDef_2322
    exact core_arithmetic_le_lem_1690 hX (core_arithmetic_le_lem_158 hY _) eT
  have hE : EffectiveAbcEngine.coreArithmeticDef_2032 s k₁ ≤ X ^ (3136 * v) := by
    unfold EffectiveAbcEngine.coreArithmeticDef_2032
    exact core_arithmetic_le_lem_1690 hX (core_arithmetic_le_lem_158 hY _) (by omega)
  have hD := core_arithmetic_le_lem_6628 (n := n) core_arithmetic_eq_lem_15176 h_le_hyp_15368 hc (by omega) hE
  have hm : (MatrixLinearNs1664.coreArithmeticDef_2322 a₁ s n k₁ + 1) *
      EffectiveAbcEngine.coreArithmeticDef_2604 ((2 * s + 3) * a₁) n (EffectiveAbcEngine.coreArithmeticDef_2032 s k₁) ^ 2 ≤
      X ^ (1000000 * v ^ 8) :=
    core_arithmetic_le_lem_1690 hX (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_2476 hX hT) (core_arithmetic_le_lem_158 hD 2)) (by omega)
  have hL := core_arithmetic_le_lem_5172 (n := n) core_arithmetic_eq_lem_15176 h_le_hyp_15368 (by omega) hm
  have hloc : EffectiveAbcEngine.coreArithmeticDef_868 (EffectiveAbcEngine.coreArithmeticDef_2104 EffectiveAbcEngine.coreArithmeticDef_850) a₁ s n k₁ ≤
      X ^ (817000000000000 * v ^ 9) := by
    unfold EffectiveAbcEngine.coreArithmeticDef_868 EffectiveAbcEngine.coreArithmeticDef_2104
    exact core_arithmetic_le_lem_1690 hX (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_2476 hX hL) hT) (by omega)
  have hB : EffectiveAbcEngine.coreArithmeticDef_2280 EffectiveAbcEngine.coreArithmeticDef_850 (y ^ 2 + 1) s n
      (MatrixLinearNs2016.wittSubspaceDef_782 k) ≤
      X ^ (1636000000000000 * v ^ 9) := by
    change (10 ^ 4 * MatrixLinearNs2016.wittSubspaceDef_782 k ^ 8 *
      (EffectiveAbcEngine.coreArithmeticDef_868 (EffectiveAbcEngine.coreArithmeticDef_2104 EffectiveAbcEngine.coreArithmeticDef_850) a₁ s n k₁ + 1)) ^ 2 ≤ _
    exact core_arithmetic_le_lem_1690 hX (core_arithmetic_le_lem_158 (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_5840
      (core_arithmetic_le_lem_2158 hX (show 10 ^ 4 ≤ 2 ^ 14 by norm_num)) (core_arithmetic_le_lem_158 hK 8))
      (core_arithmetic_le_lem_2476 hX hloc)) 2) (by omega)
  have hfin : 2 ^ 51 * v ^ 9 ≤ v ^ 100 :=
    calc 2 ^ 51 * v ^ 9 ≤ v ^ 91 * v ^ 9 := Nat.mul_le_mul_right _
          ((Nat.pow_le_pow_left core_arithmetic_eq_lem_15176 51).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
      _ = v ^ 100 := by ring
  norm_num at hfin
  exact core_arithmetic_le_lem_1690 hX (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_2476 hX hB) hK) (by omega)

private theorem core_arithmetic_le_lem_1586 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : b ≤ G b := by
  have h : b ≤ coreArithmeticDef_1626 a b := by
    unfold coreArithmeticDef_1626
    exact (show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)
  exact h.trans (hG.2 b)

private theorem core_arithmetic_le_of_abs_lem_18 {G : ℕ → ℕ} (h : ∀ b, b ≤ G b) : ∀ m b, b ≤ G^[m] b
  | 0, _ => le_rfl
  | m + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (core_arithmetic_le_of_abs_lem_18 h m b).trans (h _)

private theorem core_arithmetic_le_lem_5020 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (y : ℕ) :
    (y + 2) ^ 100 ≤ G' y := by
  have h₁ : (y + 2) ^ 100 ≤ coreArithmeticDef_1626 a y := by
    unfold coreArithmeticDef_1626
    exact (Nat.pow_le_pow_left (show y + 2 ≤ a + y + 2 by omega) 100).trans
      (Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)))
  have h₂ : G y ≤ G^[9] y := by
    rw [Function.iterate_succ_apply]
    exact core_arithmetic_le_of_abs_lem_18 (core_arithmetic_le_lem_1586 h.1) 8 _
  exact h₁.trans ((h.1.2 y).trans (h₂.trans (h.2 y)))

private theorem core_arithmetic_le_lem_2622 {y k : ℕ} (hyk : y ≤ k) : y ^ 2 + 1 ≤
    MatrixLinearNs2016.wittSubspaceDef_782 k := by
  have hS : 1 ≤ MatrixLinearNs2016.wittSubspaceDef_344 k k + MatrixLinearNs2016.wittSubspaceDef_982 k +
      MatrixLinearNs2016.wittSubspaceDef_212 k := by
    have : 0 < MatrixLinearNs2016.wittSubspaceDef_212 k :=
        by unfold MatrixLinearNs2016.wittSubspaceDef_212; positivity
    omega
  have h : (k + 1) ^ 2 ≤ MatrixLinearNs2016.wittSubspaceDef_782 k := by
    unfold MatrixLinearNs2016.wittSubspaceDef_782
    calc (k + 1) ^ 2 = 1 * (k + 1) ^ 2 * 1 := by ring
      _ ≤ 32 * (k + 1) ^ 2 * (MatrixLinearNs2016.wittSubspaceDef_344     k k +
          MatrixLinearNs2016.wittSubspaceDef_982 k + MatrixLinearNs2016.wittSubspaceDef_212     k) := by
            gcongr; omega
  exact le_trans (by nlinarith) h

theorem card_le_lem_460 : IsCoreArithmeticEqPred238 := by
  unfold IsCoreArithmeticEqPred238 MatrixLinearNs1300 IsWittSubspaceLePred112
  intro schemes_curves_prop_of_ideal_scheme_lem_152 pass a G G' step d ι κ _ _ n s y k hy hyk hn
  have hι : Fintype.card ι ≤ y := by omega
  have hκ : Fintype.card κ ≤ y := by omega
  have hd : d ≤ y := by omega
  have hny : n ≤ y := by omega
  have hs : s ≤ y := by omega
  have h_le_hyp_14978 : k ≤ MatrixLinearNs2016.wittSubspaceDef_782 k := (Nat.le_self_pow
      (by norm_num) k).trans (MatrixLinearNs2016.witt_subspace_le_lem_140 k)
  have hA := core_arithmetic_le_lem_2622 hyk
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ {α : Type} [Fintype α], Fintype.card α ≤ y →
      Fintype.card (α × Fin d) ≤ y ^ 2 + 1 := fun {α} _ h => by
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul h hd]
  have hC := schemes_curves_prop_of_ideal_scheme_lem_152 (ι × Fin d) (κ × Fin d) Unit n s (y ^ 2 + 1)
      (MatrixLinearNs2016.wittSubspaceDef_782 k) (mvpoly_poly_tot_deg_le_lem_206 hι) (mvpoly_poly_tot_deg_le_lem_206 hκ)
    (by rw [Fintype.card_unit]; omega) (by omega) hA hn (hny.trans (hyk.trans h_le_hyp_14978))
    (hs.trans (hyk.trans h_le_hyp_14978))
  have hO := pass.2 d ι κ n s k _ _ (hι.trans hyk) (hκ.trans hyk) (hd.trans hyk) hn (hny.trans hyk)
    (hs.trans hyk) hC
  have hB := (core_arithmetic_le_lem_5194 hs hny hyk).trans
    (Nat.pow_le_pow_right (by omega) (core_arithmetic_le_lem_5020 step y))
  have pos : 0 < MatrixLinearNs2016.wittSubspaceDef_782 k := by
    unfold MatrixLinearNs2016.wittSubspaceDef_782 MatrixLinearNs2016.wittSubspaceDef_982
    positivity
  exact WittSubspaceNs696.core_arithmetic_prop_lem_3714 hO
    ((Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ pos).trans hB)) hB

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
