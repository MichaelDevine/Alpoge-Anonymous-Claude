import Proofs.CoreArithmetic.MatrixLinearNs1664CoreArithmetic2104

namespace Arithmetic2.MatrixLinearNs1664
open E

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

theorem core_arithmetic_le_lem_3990 {b n k B κ ε : ℕ} (hB : b + 3 ≤ B) (hn : 4 ≤ n) (hnb : n ≤ b) (hk : k ≤ 2 ^ κ)
    (hε : 2 * κ + b * b + 3 * b + 60 ≤ ε) : ConstantFamily.comparisonConstant b n k ≤ 2 ^ (19 * (n ^ 2 * B * ε * B)) := by
  have polynomial_rings_eq_lem_4406 : 2 * b ≤ 2 ^ b := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have : c < 2 ^ c := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
  have h_le_hyp_14252 : 2 * b ≤ 2 ^ ε := core_arithmetic_le_lem_6642 polynomial_rings_eq_lem_4406 (by omega)
  have hE : 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1) ≤ 2 ^ ε :=
    core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 100 ≤ 2 ^ 7 by norm_num) (show b + 1 ≤ 2 ^ b by omega)) hk)
      (core_arithmetic_eq_zero_lem_2 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) (core_arithmetic_le_lem_46 (show b ≤ 2 ^ b by omega) 2))
        (core_arithmetic_le_lem_46 polynomial_rings_eq_lem_4406 b)) hk))) (by omega)
  simp only [ConstantFamily.comparisonConstant]
  generalize 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1) = E at hE
  have h_le_hyp_6248 : n ≤ 2 ^ ε := by omega
  have hA : 4 * n * (5 + (b + 2) * E + 2 * b) ≤ 2 ^ (4 * ε) := by
    have h₁ : (b + 2) * E ≤ 2 ^ (ε + ε) := core_arithmetic_le_lem_110 (by omega) hE
    have h₂ : 5 + (b + 2) * E ≤ 2 ^ (ε + ε + 1) :=
      (add_comm _ _).trans_le (core_arithmetic_le_lem_86 h₁ (show 5 ≤ 2 ^ 3 by norm_num) (by omega))
    exact core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 4 ≤ 2 ^ 2 by norm_num) h_le_hyp_6248) (core_arithmetic_le_lem_86 h₂ h_le_hyp_14252 (by omega))) (by omega)
  generalize 4 * n * (5 + (b + 2) * E + 2 * b) = A at hA
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 16 * ε ≤ n ^ 2 * B * ε :=
    Nat.mul_le_mul_right ε ((Nat.pow_le_pow_left hn 2).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hH : (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) ≤ 2 ^ (8 * (n ^ 2 * B * ε)) := by
    refine core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_46 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_46 (show 3 ≤ 2 ^ 2 by norm_num) _) (core_arithmetic_le_lem_46 hE _)) _) ?_
    have h₁ : 2 * (25 + b) + ε * (b + 2) ≤ ε * B :=
      le_trans (by rw [show b + 3 = b + 2 + 1 from rfl, mul_add_one]; omega) (Nat.mul_le_mul_left ε hB)
    exact (Nat.mul_le_mul_right _ h₁).trans_eq (by ring)
  generalize (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) = H at hH
  generalize n ^ 2 * B * ε = W at matrix_linear_mem_of_mvpoly_poly_lem_134 hH
  have hY : 7 * n * H * b * E ^ 3 * A ^ 2 ≤ 2 ^ (9 * W) :=
    core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 7 ≤ 2 ^ 3 by norm_num) h_le_hyp_6248) hH) (show b ≤ 2 ^ ε by omega))
      (core_arithmetic_le_lem_46 hE 3)) (core_arithmetic_le_lem_46 hA 2)) (by omega)
  have h₁ : 9 * W * (2 * b) ≤ 18 * (W * B) := (Nat.mul_le_mul_left _ (show 2 * b ≤ 2 * B by omega)).trans_eq (by ring)
  have h₂ : W ≤ W * B := Nat.le_mul_of_pos_right _ (by omega)
  exact core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_86 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 100 ≤ 2 ^ 7 by norm_num)
    (show b ≤ 2 ^ ε by omega)) h_le_hyp_6248) (core_arithmetic_le_lem_46 hE 3)) hA) (core_arithmetic_le_lem_46 hY (2 * b))) (show 100 ≤ 2 ^ 7 by norm_num) (by omega))
    (by omega)

theorem core_arithmetic_le_lem_4246 {n : ℕ} (hn : 65 ≤ n) : 200 * CoreArithmeticNs4020.coreArithmeticDef_2832 n ≤ 2 ^ 24 * (n * n * n) := by
  have q : 65 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have hb : CoreArithmeticNs4020.coreArithmeticDef_2600 n ≤ 112 * (n * n) := by
    have h₁ : (108 * n + 72) * (n + 1) = 108 * (n * n) + 180 * n + 72 := by ring
    have h₂ : coreArithmeticDef_1512 2000 n ≤ n + 2000 := by unfold coreArithmeticDef_1512; omega
    unfold CoreArithmeticNs4020.coreArithmeticDef_2600
    omega
  have hc : CoreArithmeticNs4020.coreArithmeticDef_388 n ≤ 233 * n := by unfold CoreArithmeticNs4020.coreArithmeticDef_388; omega
  have h₁ : CoreArithmeticNs4020.coreArithmeticDef_2600 n * CoreArithmeticNs4020.coreArithmeticDef_388 n ≤ 26096 * (n * n * n) := (Nat.mul_le_mul hb hc).trans_eq (by ring)
  have h₂ : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
  unfold CoreArithmeticNs4020.coreArithmeticDef_2832
  omega

theorem core_arithmetic_le_lem_2634 {a n k u : ℕ} (hn : 65 ≤ n) (ha : 0 < a) (hu : n ≤ u) (han : a * n ≤ 1803 * u)
    (hk : k ≤ 2 ^ (48 * u)) : coreArithmeticDef_2280 a 2 n k + 2 ≤ 2 ^ (2 ^ 103 * (u ^ 4 * n ^ 5)) := by
  have sumDef_606 : 65 * u ≤ u * u := Nat.mul_le_mul_right u (hn.trans hu)
  have core_arithmetic_eq_lem_17608 := core_arithmetic_le_lem_46 hk 8
  simp only [coreArithmeticDef_2280, coreArithmeticDef_2768, coreArithmeticDef_868, coreArithmeticDef_2104, CoreArithmeticNs128.coreArithmeticDef_1198]
  have hR : coreArithmeticDef_2322 ((4 * 2 + 2) * a) 2 n (1000 * k ^ 8) ≤ 2 ^ (1160642560 * (u * u)) := by
    have h₁ : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (385 * u) :=
      core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_86 (core_arithmetic_le_lem_110 (show 2 ≤ 2 ^ 1 by norm_num) (core_arithmetic_le_lem_110 (show 1000 ≤ 2 ^ 10 by norm_num) core_arithmetic_eq_lem_17608))
        (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
    have h₂ : (4 * 2 + 14) * ((2 * 2 + 3) * ((4 * 2 + 2) * a) * n) + 10 * (2 + 2) ≤ 3014656 * u := by
      have : (2 * 2 + 3) * ((4 * 2 + 2) * a) * n = 70 * (a * n) := by ring
      omega
    exact core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_46 h₁ _) ((Nat.mul_le_mul_left _ h₂).trans_eq (by ring))
  generalize coreArithmeticDef_2322 ((4 * 2 + 2) * a) 2 n (1000 * k ^ 8) = R at hR
  obtain ⟨b, hb, b₁, b₂⟩ : ∃ b, (2 * 2 + 3) * ((4 * 2 + 2) * a) * n = b ∧ n ≤ b ∧ b + 3 ≤ 2 ^ 17 * u := by
    have : n ≤ a * n := Nat.le_mul_of_pos_left n ha
    exact ⟨70 * (a * n), by ring, by omega, by omega⟩
  rw [hb]
  have matrix_det_ne_zero_of_lin_indep_lem_4 : b * b ≤ 2 ^ 34 * (u * u) :=
    (Nat.mul_le_mul (show b ≤ 2 ^ 17 * u by omega) (show b ≤ 2 ^ 17 * u by omega)).trans_eq (by ring)
  have hF := core_arithmetic_le_lem_3990 (κ := 2 ^ 33 * (u * u)) (ε := 2 ^ 36 * (u * u)) (k := 20 * R ^ 4) b₂ (by omega) b₁
    (core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_110 (show 20 ≤ 2 ^ 5 by norm_num) (core_arithmetic_le_lem_46 hR 4)) (by omega)) (by omega)
  generalize ConstantFamily.comparisonConstant b n (20 * R ^ 4) = F at hF
  rw [show n ^ 2 * (2 ^ 17 * u) * (2 ^ 36 * (u * u)) * (2 ^ 17 * u) = 2 ^ 70 * (u * u * (u * u * n ^ 2)) by ring] at hF
  have w₁ : u * u ≤ u * u * (u * u * n ^ 2) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by positivity))
  have w₂ : u * u * (u * u * n ^ 2) * (n * n * n) = u ^ 4 * n ^ 5 := by ring
  generalize u * u * (u * u * n ^ 2) = W at hF w₁ w₂
  have hQ : 100 * (2 * R * F) ^ 3 ≤ 2 ^ (2 ^ 76 * W) :=
    core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_110 (show 100 ≤ 2 ^ 7 by norm_num) (core_arithmetic_le_lem_46 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 2 ≤ 2 ^ 1 by norm_num) hR) hF) 3))
      (by omega)
  have w₃ : W ≤ u ^ 4 * n ^ 5 := w₂ ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have hL : (100 * (2 * R * F) ^ 3) ^ (200 * CoreArithmeticNs4020.coreArithmeticDef_2832 n) ≤ 2 ^ (2 ^ 100 * (u ^ 4 * n ^ 5)) :=
    core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_46 hQ _) ((Nat.mul_le_mul_left _ (core_arithmetic_le_lem_4246 hn)).trans_eq (by rw [← w₂]; ring))
  generalize u ^ 4 * n ^ 5 = V at w₃ hL
  exact core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_86 (core_arithmetic_le_lem_46 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) core_arithmetic_eq_lem_17608)
    (core_arithmetic_eq_zero_lem_2 (core_arithmetic_le_lem_110 (core_arithmetic_eq_zero_lem_2 hL) hR))) 2) (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)

theorem core_arithmetic_le_lem_2924 : PolynomialRingsNs336 := by
  intro hS j hj
  have hk := hS j hj
  have h_le_hyp_11250 : 64 ≤ depth j := (show 64 = 2 ^ 6 from rfl).trans_le
    (Nat.pow_le_pow_right two_pos (show 6 ≤ coreArithmeticDef_376 j by unfold coreArithmeticDef_376; omega))
  have val_fld_3294 : depth j ^ 9 ≤ 2 ^ (coreArithmeticDef_376 j * 9) := core_arithmetic_le_lem_46 le_rfl 9
  have h_le_hyp_3226 : (depth j + 1) ^ 9 ≤ 2 ^ (1 + coreArithmeticDef_376 j * 9) := by
    have h := Nat.pow_le_pow_left (show 64 * (depth j + 1) ≤ 65 * depth j by omega) 9
    rw [mul_pow, mul_pow] at h
    refine le_trans ?_ (core_arithmetic_le_lem_110 (show 2 ≤ 2 ^ 1 by norm_num) val_fld_3294)
    omega
  have prop_fld_1064 : j ^ 4 ≤ 2 ^ (14 + j / 11 * 4) := by
    have h₁ : j / 11 < 2 ^ (j / 11) := Nat.lt_two_pow_self
    refine (Nat.pow_le_pow_left (show j ≤ 11 * 2 ^ (j / 11) by omega) 4).trans ?_
    rw [mul_pow]
    exact core_arithmetic_le_lem_110 (by norm_num) (core_arithmetic_le_lem_46 le_rfl 4)
  have main := core_arithmetic_le_lem_2634 (a := 3 * coreArithmeticDef_80 j + 5) (n := depth j + 1) (u := j * (depth j + 1)) (k := size j)
    (by omega) (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    ((Nat.mul_le_mul_right _ (show 3 * coreArithmeticDef_80 j + 5 ≤ 1803 * j by unfold coreArithmeticDef_80; omega)).trans_eq (mul_assoc _ _ _))
    (hk.trans_eq (by rw [mul_assoc]))
  refine core_arithmetic_le_lem_6642 main ?_
  rw [show (j * (depth j + 1)) ^ 4 * (depth j + 1) ^ 5 = j ^ 4 * (depth j + 1) ^ 9 by ring]
  exact core_arithmetic_le_lem_6642 (b := 36 * j + 107) (core_arithmetic_le_lem_110 (le_refl (2 ^ 103)) (core_arithmetic_le_lem_110 prop_fld_1064 h_le_hyp_3226)) (by unfold coreArithmeticDef_376; omega)

end Arithmetic2.MatrixLinearNs1664
