import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmetic1326Part2
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLe
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLePart9

namespace Arithmetic2.EffectiveAbcEngine
open E WittSubspaceNs392

section IsArtinGaloisLePred26
variable {x y a b : ℕ}
private theorem core_arithmetic_le_lem_110 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem core_arithmetic_le_lem_46 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem core_arithmetic_le_lem_6642 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem core_arithmetic_le_lem_86 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := core_arithmetic_le_lem_6642 h' hab
  rw [pow_succ]
  omega
private theorem core_arithmetic_eq_zero_lem_2 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := core_arithmetic_le_lem_86 h (b := 0) le_rfl (Nat.zero_le a)
end IsArtinGaloisLePred26

private theorem convex_measure_eq_lem_5070 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem core_arithmetic_le_lem_5690 {k x : ℕ} (hx : 1 ≤ x) (hk : k ≤ 2 ^ x) : ExplicitBounds.MatrixLinearNs2016.wittSubspaceDef_782 k ≤ 2 ^ (9 * x + 23) := by
  have linear_recurrence_eq_lem_500 : k + 2 ≤ 2 ^ (x + 1) := core_arithmetic_le_lem_86 hk (show 2 ≤ 2 ^ 1 by norm_num) hx
  have linear_recurrence_eq_lem_486 : k + 1 ≤ 2 ^ (x + 1) := core_arithmetic_eq_zero_lem_2 hk
  have c : 16 ≤ 2 ^ 4 := by norm_num
  exact core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 32 ≤ 2 ^ 5 by norm_num) (core_arithmetic_le_lem_46 linear_recurrence_eq_lem_486 2)) (core_arithmetic_le_lem_86 (core_arithmetic_le_lem_86
    (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 128 ≤ 2 ^ 7 by norm_num) (core_arithmetic_le_lem_46 linear_recurrence_eq_lem_500 2)) (core_arithmetic_le_lem_46 linear_recurrence_eq_lem_500 5)) (core_arithmetic_le_lem_110 c (core_arithmetic_le_lem_46 linear_recurrence_eq_lem_500 5)) (by omega))
    (core_arithmetic_le_lem_110 c (core_arithmetic_le_lem_46 linear_recurrence_eq_lem_486 3)) (by omega))) (by omega)

theorem core_arithmetic_exists_lem_1174 {l : ℕ} (hl : 16 ≤ l) : 4 * l ≤ wittSubspaceDef_748 l ∧ 4 * (wittSubspaceDef_748 l + 1) ≤ 2 ^ l := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 8 := ⟨l - 8, by omega⟩
  have h := convex_measure_eq_lem_5070 j
  rw [wittSubspaceDef_748, show j + 8 - 3 = j + 5 from rfl, pow_add, pow_add]
  omega

theorem core_arithmetic_le_lem_4720 {l : ℕ} (hl : 16 ≤ l) : wittMvpolyPolyDef_88 l ≤ 2 ^ (10 * (l * (wittSubspaceDef_748 l + 1))) := by
  obtain ⟨h₁, h₂⟩ := core_arithmetic_exists_lem_1174 hl
  have hN : coreArithmeticDef_1962 l ≤ 2 ^ (1 + l + l * 2) :=
    core_arithmetic_le_lem_110 (show 16 * l + 34 ≤ 2 ^ (1 + l) by rw [pow_add]; omega) (core_arithmetic_le_lem_46 (show wittSubspaceDef_748 l + 1 ≤ 2 ^ l by omega) 2)
  unfold wittMvpolyPolyDef_88 PolynomialRingsNs1992.polynomialRingsDef_1092
  generalize wittSubspaceDef_748 l = m at *
  refine core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 2 * (m + 1) + 2 ≤ 2 ^ l by omega) hN)
    ((Nat.factorial_le_pow _).trans (core_arithmetic_le_lem_46 (show 2 * m ≤ 2 ^ l by omega) _))) (core_arithmetic_le_lem_46 (core_arithmetic_eq_zero_lem_2 hN) _)) ?_
  have : 2 * m ≤ l * m := Nat.mul_le_mul_right m (by omega)
  nlinarith

theorem matrix_linear_le_lem_2 {d P : ℕ} (hP : 2 ≤ P) (hd : d + 1 ≤ P) :
    ExplicitBounds.MatrixLinearNs2016.wittSubspaceDef_782 (WittSubspaceNs70.polynomial_rings_eq_lem_3802 d (88 * P) 4 (800 * P) (wittSubspaceDef_748 (800 * P)) (wittMvpolyPolyDef_88 (800 * P))) ≤
      2 ^ (2 ^ 17 * (P * (wittSubspaceDef_748 (800 * P) + 1))) := by
  obtain ⟨h₁, h₂⟩ := core_arithmetic_exists_lem_1174 (show 16 ≤ 800 * P by omega)
  have hκ := core_arithmetic_le_lem_4720 (show 16 ≤ 800 * P by omega)
  rw [mul_assoc 800] at hκ
  unfold WittSubspaceNs70.polynomial_rings_eq_lem_3802 WittSubspaceNs70.MatrixLinearNs1090 WittSubspaceNs70.SchemesCurvesNs400
  generalize wittMvpolyPolyDef_88 (800 * P) = κ at *
  generalize wittSubspaceDef_748 (800 * P) = m at *
  have u : P * 6401 ≤ P * (m + 1) := Nat.mul_le_mul_left P (by omega)
  have h₃ : (3 + d) * (d + 1) ≤ P * (m + 1) := (mul_comm _ _).trans_le (Nat.mul_le_mul hd (by omega))
  have hT := core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 8 ≤ 2 ^ 3 by norm_num) (core_arithmetic_le_lem_46 (show m + 1 ≤ 2 ^ (800 * P) by omega) 2))
    (convex_measure_eq_lem_5070 (800 * P + 4 + 1))
  have hG := core_arithmetic_le_lem_110 (core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_46 (core_arithmetic_le_lem_110 (show 8 ≤ 2 ^ 3 by norm_num) (convex_measure_eq_lem_5070 d)) (d + 1)) h₃) (core_arithmetic_eq_zero_lem_2 hκ)
  have hk := core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 100 ≤ 2 ^ 7 by norm_num) (convex_measure_eq_lem_5070 d)) (core_arithmetic_le_lem_46 (convex_measure_eq_lem_5070 (88 * P)) 4))
    ((add_comm _ _).trans_le (core_arithmetic_le_lem_86 hG hT (by omega)))
  exact core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_5690 (by omega) hk) (by omega)

theorem core_arithmetic_le_lem_6270 {a s n k P : ℕ} (hP : 2 ≤ P) (hs : s ≤ P) (ha : a ≤ 2 ^ 15 * P ^ 3) (hn : 0 < n)
    (hn' : 4 * n ≤ 2 ^ (800 * P)) (hk : k ≤ 2 ^ (2 ^ 17 * (P * n))) :
    coreArithmeticDef_2280 coreArithmeticDef_850 a s n k ≤ 2 ^ (2 ^ 85 * (P ^ 7 * n ^ 2 * n)) := by
  simp only [coreArithmeticDef_2280, MatrixLinearNs1664.coreArithmeticDef_2768, coreArithmeticDef_868, coreArithmeticDef_2104, MatrixLinearNs1664.coreArithmeticDef_2322]
  obtain ⟨c, hc, c₁⟩ : ∃ c, (2 * s + 3) * ((4 * s + 2) * a) = c ∧ c ≤ 2 ^ 20 * P ^ 5 := by
    refine ⟨_, rfl, (Nat.mul_le_mul (show _ ≤ 4 * P by omega) (Nat.mul_le_mul (show _ ≤ 8 * P by omega) ha)).trans_eq ?_⟩
    ring
  rw [hc]
  have matrixLinearDef_216 : n ≤ 2 ^ (800 * P) := by omega
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P hn
  have h_le_hyp_10246 : P * n ≤ P * n * P := Nat.le_mul_of_pos_right _ (by omega)
  have core_arithmetic_eq_lem_17608 := core_arithmetic_le_lem_46 hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (2 ^ 21 * (P * n)) :=
    core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_86 (core_arithmetic_le_lem_110 (show 2 ≤ 2 ^ 1 by norm_num) (core_arithmetic_le_lem_110 (show 1000 ≤ 2 ^ 10 by norm_num) core_arithmetic_eq_lem_17608))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) ≤ 2 ^ (2 ^ 45 * (P ^ 7 * n ^ 2)) := by
    have h₁ : (4 * s + 14) * (c * n) ≤ 11 * 2 ^ 20 * (P * n * P ^ 5) :=
      (Nat.mul_le_mul (show _ ≤ 11 * P by omega) (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    have h₂ : P * n ≤ P * n * P ^ 5 := Nat.le_mul_of_pos_right _ (by positivity)
    have h₃ : (4 * s + 14) * (c * n) + 10 * (s + 2) ≤ 2 ^ 24 * (P * n * P ^ 5) := by omega
    exact core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_46 hX _) ((Nat.mul_le_mul_left _ h₃).trans_eq (by ring))
  have hE : coreArithmeticDef_2032 s (1000 * k ^ 8) ≤ 2 ^ (2 ^ 25 * (P * n * P)) :=
    core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_46 hX _) ((Nat.mul_le_mul_left _ (show 4 * s + 12 ≤ 16 * P by omega)).trans_eq (by ring))
  have CoreArithmeticNs2152 : 0 < P ^ 7 * n ^ 2 := by positivity
  have hD : coreArithmeticDef_2604 c n (coreArithmeticDef_2032 s (1000 * k ^ 8)) ≤ 2 ^ (2 ^ 49 * (P ^ 7 * n ^ 2)) := by
    have hb := core_arithmetic_le_lem_110 (c₁.trans (core_arithmetic_le_lem_110 (le_refl (2 ^ 20)) (core_arithmetic_le_lem_46 (convex_measure_eq_lem_5070 P) 5))) matrixLinearDef_216
    have hd : coreArithmeticDef_2584 (c * n) ^ 2 ≤ 2 ^ 13 * P :=
      (core_arithmetic_le_lem_448 (core_arithmetic_le_lem_110 (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 2 ^ 10 * P := by
      have := (Nat.log_mono_right (b := 2) matrixLinearDef_216).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : c * (Nat.log 2 n + 2) * n ^ 2 * coreArithmeticDef_2584 (c * n) ^ 2 ≤ 2 ^ 43 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul c₁ hl)) hd).trans_eq (by ring)
    have h₂ := core_arithmetic_le_lem_6642 (b := 2 ^ 28 * (P * n * P)) (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 128 ≤ 2 ^ 7 by norm_num)
      (core_arithmetic_le_lem_46 matrixLinearDef_216 3)) (hd.trans (convex_measure_eq_lem_5070 _))) (core_arithmetic_le_lem_46 hb 4)) (core_arithmetic_le_lem_46 hE 4)) (by omega)
    have h₃ : 2 ^ 28 * (P * n * P) * (c * n) ≤ 2 ^ 48 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    exact core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁)) (core_arithmetic_le_lem_46 h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) = R at hR ⊢
  generalize coreArithmeticDef_2604 c n (coreArithmeticDef_2032 s (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 7 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  have w₂ : P * n ≤ P ^ 7 * n ^ 2 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) P) (Nat.le_self_pow two_ne_zero n)
  generalize P ^ 7 * n ^ 2 = W at *
  have hQ := core_arithmetic_le_lem_6642 (b := 2 ^ 62 * W) (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_46 (core_arithmetic_le_lem_110 (show 100 ≤ 2 ^ 7 by norm_num)
    (core_arithmetic_le_lem_46 (core_arithmetic_le_lem_110 (core_arithmetic_eq_zero_lem_2 hR) (core_arithmetic_le_lem_46 hD 2)) 3)) 200) (core_arithmetic_le_lem_46 (show 3 ≤ 2 ^ 2 by norm_num) (100 * n ^ 2))) (by omega)
  have hL : coreArithmeticDef_850 n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 83 * (W * n)) :=
    core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_46 hQ _) ((Nat.mul_le_mul_left _ (core_arithmetic_le_lem_5638 hn)).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W hn
  exact core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_46 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) core_arithmetic_eq_lem_17608) (core_arithmetic_eq_zero_lem_2 (core_arithmetic_le_lem_110 (core_arithmetic_eq_zero_lem_2 hL) hR))) 2)
    (by omega)

theorem core_arithmetic_exists_lem_132 : IsCoreArithmeticLePred176 := by
  intro d t
  obtain ⟨P, coreArithmeticDef_660⟩ : ∃ P, P = 2 ^ d * (t + 2) := ⟨_, rfl⟩
  have el : WittSubspaceNs70.idealNormIdealDiscrDef_2 4 d t = 800 * P := by rw [WittSubspaceNs70.idealNormIdealDiscrDef_2, coreArithmeticDef_660]; ring
  have coreArithmeticDef_1504 : WittSubspaceNs70.matrixLinearDef_1332 d t = 88 * P := by rw [WittSubspaceNs70.matrixLinearDef_1332, coreArithmeticDef_660]; ring
  have hd : 2 * (d + 1) ≤ P := coreArithmeticDef_660 ▸ (mul_comm _ _).trans_le (Nat.mul_le_mul Nat.lt_two_pow_self (by omega))
  have hk := matrix_linear_le_lem_2 (d := d) (P := P) (by omega) (by omega)
  obtain ⟨-, hn⟩ := core_arithmetic_exists_lem_1174 (show 16 ≤ 800 * P by omega)
  have ha : (17 + 3 * (88 * P) ^ 2) * d ≤ 2 ^ 15 * P ^ 3 := by
    have : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact (Nat.mul_le_mul (show _ ≤ 2 ^ 15 * P ^ 2 by rw [mul_pow]; omega) (show d ≤ P by omega)).trans_eq (by ring)
  have hB := core_arithmetic_le_lem_6270 (s := d + 1) (n := wittSubspaceDef_748 (800 * P) + 1) (by omega) (by omega) ha (Nat.succ_pos _) hn hk
  simp only [coreArithmeticDef_922, coreArithmeticDef_832, coreArithmeticDef_2746, coreArithmeticDef_1326, polynomialRingsDef_1122, WittSubspaceNs70.coreArithmeticDef_1432, ExplicitBounds.WittSubspaceComplexNs.wittSubspaceDef_410, ExplicitBounds.WittSubspaceComplexNs.abelianHeightsDef_740, el, coreArithmeticDef_1504]
  rw [mul_assoc 2500, ← coreArithmeticDef_660]
  generalize coreArithmeticDef_2280 coreArithmeticDef_850 _ _ _ _ = B at hB ⊢
  generalize ExplicitBounds.MatrixLinearNs2016.wittSubspaceDef_782 _ = k at hk ⊢
  have n0 : 0 < wittSubspaceDef_748 (800 * P) + 1 := Nat.succ_pos _
  generalize wittSubspaceDef_748 (800 * P) + 1 = n at *
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P n0
  have w : P * n ≤ P ^ 7 * n ^ 2 * n :=
    Nat.mul_le_mul_right n ((Nat.le_self_pow (by norm_num) P).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have matrixLinearDef_216 : n ≤ 2 ^ (800 * P) := by omega
  have top : 2 ^ 86 * (P ^ 7 * n ^ 2 * n) ≤ 2 ^ (2500 * P) :=
    core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_110 (le_refl (2 ^ 86)) (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_46 (convex_measure_eq_lem_5070 P) 7) (core_arithmetic_le_lem_46 matrixLinearDef_216 2)) matrixLinearDef_216)) (by omega)
  generalize P ^ 7 * n ^ 2 * n = V at *
  have c : 100 ≤ 2 ^ 7 := by norm_num
  have hC := core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 (88 * P)) (core_arithmetic_le_lem_110 c ((add_comm _ _).trans_le (core_arithmetic_le_lem_86
    (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 (d + 1)) (core_arithmetic_le_lem_46 (convex_measure_eq_lem_5070 (88 * P)) 4)) (core_arithmetic_le_lem_110 c (core_arithmetic_le_lem_46 (convex_measure_eq_lem_5070 (d + 1)) 3)) (by omega))))
  have h₁ := (add_comm _ _).trans_le (core_arithmetic_le_lem_86 hB hC (by omega))
  have h₂ := (add_comm _ _).trans_le (core_arithmetic_le_lem_86 (core_arithmetic_le_lem_110 (core_arithmetic_eq_zero_lem_2 hB) hk) h₁ (by omega))
  exact core_arithmetic_le_lem_6642 (core_arithmetic_eq_zero_lem_2 h₂) (le_trans (by omega) top)

end Arithmetic2.EffectiveAbcEngine
