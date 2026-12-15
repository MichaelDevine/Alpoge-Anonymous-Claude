import Proofs.CoreArithmetic.RothTheoremCoreArithmeticEq
import Proofs.CoreArithmetic.Arithmetic2PrimePart2

namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth Arithmetic2.EffectiveAbcEngine

section IsArtinGaloisLePred26
variable {x y a b : ℕ}
private theorem core_arithmetic_le_lem_110 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem core_arithmetic_le_lem_46 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem core_arithmetic_le_lem_6642 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right
    two_pos hab)
private theorem core_arithmetic_le_lem_86 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := core_arithmetic_le_lem_6642 h' hab
  rw [pow_succ]
  omega
private theorem core_arithmetic_eq_zero_lem_2 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := core_arithmetic_le_lem_86 h (b := 0) le_rfl
    (Nat.zero_le a)
end IsArtinGaloisLePred26

private theorem convex_measure_eq_lem_5070 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem core_arithmetic_le_lem_4520 {n k P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n) (matrixLinearDef_216 : n ≤ 2 ^ (5 * P))
    (hk : k ≤ 2 ^ (45 * (P * n))) : coreArithmeticDef_2280 coreArithmeticDef_850 3 2 n k ≤ 2 ^ (2 ^ 51 * (P ^ 2 * n ^ 2 *
        n)) := by
  simp only [coreArithmeticDef_2280, MatrixLinearNs1664.coreArithmeticDef_2768, coreArithmeticDef_868, coreArithmeticDef_2104, MatrixLinearNs1664.coreArithmeticDef_2322]
  rw [show (2 * 2 + 3) * ((4 * 2 + 2) * 3) = 210 from rfl]
  have u : 26 * P ≤ P * n := by nlinarith
  have v : 3 * (P * n * n) ≤ P ^ 2 * n ^ 2 := by nlinarith [Nat.zero_le (P * n * n)]
  have v' : P * n ≤ P * n * n := Nat.le_mul_of_pos_right _ (by omega)
  have core_arithmetic_eq_lem_17608 := core_arithmetic_le_lem_46 hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (361 * (P * n)) :=
    core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_86 (core_arithmetic_le_lem_110 (show 2 ≤ 2 ^ 1 by norm_num) (core_arithmetic_le_lem_110 (show 1000 ≤ 2 ^ 10 by norm_num) core_arithmetic_eq_lem_17608))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) ≤ 2 ^ (1668542 *
      (P * n * n)) :=
    core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_46 hX _) ((Nat.mul_le_mul_left _ (show _ ≤ 4622 * n by omega)).trans_eq (by ring))
  have hE : coreArithmeticDef_2032 2 (1000 * k ^ 8) ≤ 2 ^ (7220 * (P * n)) := core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_46 hX _) (by omega)
  have hD : coreArithmeticDef_2604 210 n (coreArithmeticDef_2032 2 (1000 * k ^ 8)) ≤ 2 ^ (2130000 * (P ^ 2 * n ^ 2))
      := by
    have hb := core_arithmetic_le_lem_110 (show 210 ≤ 2 ^ 8 by norm_num) matrixLinearDef_216
    have hd : coreArithmeticDef_2584 (210 * n) ^ 2 ≤ 78 * P :=
      (core_arithmetic_le_lem_448 (core_arithmetic_le_lem_110 (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 6 * P := by
      have := (Nat.log_mono_right (b := 2) matrixLinearDef_216).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : 210 * (Nat.log 2 n + 2) * n ^ 2 * coreArithmeticDef_2584 (210 * n) ^ 2 ≤ 98280 * (P ^ 2 * n ^ 2)
        :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)) hd).trans_eq (by ring)
    have h₂ := core_arithmetic_le_lem_6642 (b := 28890 * (P * n)) (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 128 ≤ 2 ^ 7 by
        norm_num)
      (core_arithmetic_le_lem_46 matrixLinearDef_216 3)) (hd.trans (convex_measure_eq_lem_5070 _))) (core_arithmetic_le_lem_46 hb 4)) (core_arithmetic_le_lem_46 hE 4)) (by omega)
    have h₃ : 28890 * (P * n) * (210 * n) = 6066900 * (P * n * n) := by ring
    exact core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁))
        (core_arithmetic_le_lem_46 h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) = R at hR ⊢
  generalize coreArithmeticDef_2604 210 n (coreArithmeticDef_2032 2 (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 2 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  generalize P ^ 2 * n ^ 2 = W at *
  have hQ := core_arithmetic_le_lem_6642 (b := 2 ^ 32 * W) (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_46 (core_arithmetic_le_lem_110 (show 100 ≤ 2 ^ 7 by norm_num)
    (core_arithmetic_le_lem_46 (core_arithmetic_le_lem_110 (core_arithmetic_eq_zero_lem_2 hR) (core_arithmetic_le_lem_46 hD 2)) 3)) 200) (core_arithmetic_le_lem_46 (show 3 ≤ 2 ^ 2 by norm_num) (100
        * n ^ 2))) (by omega)
  have hK : E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530 ≤ 2 ^ 17 * n := by
    unfold E.CoreArithmeticNs3914.coreArithmeticDef_50 coreArithmeticDef_2508
    omega
  have hL : coreArithmeticDef_850 n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 49 * (W * n)) :=
    core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_46 hQ _) ((Nat.mul_le_mul_left _ hK).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W (by omega)
  exact core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_46 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) core_arithmetic_eq_lem_17608) (core_arithmetic_eq_zero_lem_2 (core_arithmetic_le_lem_110
      (core_arithmetic_eq_zero_lem_2 hL) hR))) 2)
    (by omega)

theorem core_arithmetic_le_lem_3060 {n d t P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n) (matrixLinearDef_216 : n ≤ 2 ^ (5 * P)) (hd : d ≤ 2 ^ P)
    (hdt : d * (t + 1) ≤ 2 ^ P) : coreArithmeticDef_118 n d (polynomialRingsDef_224 t) ≤ 2 ^ (45 * (P * n)) := by
  have u : 26 * P ≤ P * n := by nlinarith
  have he : polynomialRingsDef_1134 n d (polynomialRingsDef_224 t) ≤ 2 ^ (9 + 5 * P + P + P) :=
    (show polynomialRingsDef_1134 n d (polynomialRingsDef_224 t) = 384 * n * d * (d * (t + 1)) by unfold polynomialRingsDef_1134 polynomialRingsDef_224; ring).trans_le
      (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 384 ≤ 2 ^ 9 by norm_num) matrixLinearDef_216) hd) hdt)
  have polynomial_rings_le_lem_1608 := core_arithmetic_le_lem_110 (show 4 ≤ 2 ^ 2 by norm_num) matrixLinearDef_216
  have hE : coreArithmeticDef_2692 (2 * (n - 1)) (polynomialRingsDef_1134 n d (polynomialRingsDef_224 t)) ≤ 2 ^ (44 * (P * n)) :=
    core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_46 (core_arithmetic_le_lem_6642 (b := 11 * P) ((show _ ≤ _ + 4 * n by omega).trans (core_arithmetic_le_lem_86 he polynomial_rings_le_lem_1608 (by
        omega))) (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hK : polynomialRingsDef_482 n d (polynomialRingsDef_224 t) ≤ 2 ^ (44 * (P * n)) :=
    core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 ((Nat.sub_le d 1).trans hd) ((show n + 2 ≤ 4 * n by omega).trans polynomial_rings_le_lem_1608))
        (core_arithmetic_eq_zero_lem_2 he)) (by omega)
  have h₁ := core_arithmetic_le_lem_6642 (b := 44 * (P * n)) polynomial_rings_le_lem_1608 (by omega)
  have h₂ := core_arithmetic_le_lem_6642 (b := 44 * (P * n)) he (by omega)
  have h₃ := core_arithmetic_le_lem_6642 (b := 44 * (P * n)) (core_arithmetic_le_lem_110 (show 8 ≤ 2 ^ 3 by norm_num) (core_arithmetic_eq_zero_lem_2 (core_arithmetic_eq_zero_lem_2 hd)))
      (by omega)
  refine core_arithmetic_le_lem_6642 (a := 44 * (P * n) + 5) ?_ (by omega)
  unfold coreArithmeticDef_118 coreArithmeticDef_2606
  rw [pow_add]
  omega

theorem core_arithmetic_eq_lem_25298 :
    IsPolynomialRingsLePred4 fun d t => 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5) := by
  intro d t hd f h₁ h₂ α h₃ x y hy hC
  refine polynomial_rings_eq_lem_5524 _ (polynomial_rings_eq_lem_1226 (J₀ := coreArithmeticDef_2280 coreArithmeticDef_850 3 2) (Q :=
      coreArithmeticDef_2280 coreArithmeticDef_850 3 2)
    (fun n d t hn _ => core_arithmetic_eq_lem_20718 (Fin 3) Unit (Fin 2) n 2 3 _ (by simp) (by simp) (by simp) (by
        norm_num)
      (polynomial_rings_le_lem_604 n d t).2.1 (by omega) (polynomial_rings_le_lem_604 n d t).1 (by
          have := (polynomial_rings_le_lem_604 n d t).2.1; omega))
    core_arithmetic_eq_lem_9886 polynomial_rings_eq_lem_2258 polynomial_rings_eq_lem_7126) d t hd f h₁ h₂ α h₃ x y hy
        (le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ?_) ?_) hC)
  · have hdt := (Nat.lt_pow_succ_log_self one_lt_two (d * (t + 1))).le
    have d₁ : d ≤ d * (t + 1) := Nat.le_mul_of_pos_right d t.succ_pos
    have t₁ : t + 1 ≤ d * (t + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have l₁ : 1 ≤ Nat.log 2 d := Nat.log_pos one_lt_two hd
    have l₂ : Nat.log 2 d ≤ Nat.log 2 (d * (t + 1)) := Nat.log_mono_right d₁
    have sq : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ t.succ_pos
    obtain ⟨P, coreArithmeticDef_660⟩ : ∃ P, P = Nat.log 2 (d * (t + 1)) + 2 := ⟨_, rfl⟩
    have hP : 3 ≤ P := by omega
    replace hdt : d * (t + 1) ≤ 2 ^ P := core_arithmetic_le_lem_6642 hdt (by omega)
    have n₁ : 26 ≤ polynomialRingsDef_792 d t := by unfold polynomialRingsDef_792; nlinarith
    have n₂ : polynomialRingsDef_792 d t ≤ 12 * P * (t + 1) ^ 2 := by unfold polynomialRingsDef_792; nlinarith
    have matrixLinearDef_216 : polynomialRingsDef_792 d t ≤ 2 ^ (5 * P) := core_arithmetic_le_lem_6642 (n₂.trans (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 12 ≤ 2 ^ 4 by
        norm_num) (convex_measure_eq_lem_5070 P))
      (core_arithmetic_le_lem_46 (t₁.trans hdt) 2))) (by omega)
    have hk := core_arithmetic_le_lem_3060 hP n₁ matrixLinearDef_216 (d₁.trans hdt) hdt
    have hB := core_arithmetic_le_lem_4520 hP n₁ matrixLinearDef_216 hk
    have top : P ^ 2 * polynomialRingsDef_792 d t ^ 2 * polynomialRingsDef_792 d t ≤ 1728 * ((t + 1) ^ 6 * P ^ 5) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n₂ 2)) n₂).trans_eq (by ring)
    have low : P * polynomialRingsDef_792 d t ≤ P ^ 2 * polynomialRingsDef_792 d t ^ 2 * polynomialRingsDef_792 d t :=
      Nat.mul_le_mul_right _ ((Nat.le_self_pow two_ne_zero P).trans (Nat.le_mul_of_pos_right _ (by
          positivity)))
    have u : 26 * P ≤ P * polynomialRingsDef_792 d t := by nlinarith
    have h_step_hyp_28846 : d + 4 ≤ 2 ^ (P + 1) := core_arithmetic_le_lem_86 (d₁.trans hdt) (show 4 ≤ 2 ^ 2 by norm_num) (by omega)
    have d₂ : d + 2 ≤ 2 ^ (P + 1) := by omega
    change _ ≤ 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5)
    rw [← coreArithmeticDef_660, mul_assoc]
    exact core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_110 h_step_hyp_28846 (core_arithmetic_le_lem_86 (core_arithmetic_le_lem_110 (core_arithmetic_eq_zero_lem_2 (core_arithmetic_le_lem_110 (core_arithmetic_eq_zero_lem_2 (core_arithmetic_le_lem_86 hB hB le_rfl)) (core_arithmetic_le_lem_46
        (core_arithmetic_eq_zero_lem_2 hk) 2)))
      (core_arithmetic_le_lem_46 d₂ 2)) (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 8 ≤ 2 ^ 3 by norm_num) d₂) (t₁.trans hdt)) (by omega)))
          (by omega)
  · have : coefficientNorm f = ((∑ i ∈ f.support, |f.coeff i| : ℤ) : ℝ) := by simp [coefficientNorm]
    rw [this]
    exact add_nonneg zero_le_one (Real.log_intCast_nonneg _)

end ExplicitBounds.RothTheorem
