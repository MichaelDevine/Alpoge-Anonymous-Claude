import Proofs.SchemesCurves.CoreArithmeticNs1558ArtinGalois40
import Proofs.CoreArithmetic.CoreArithmeticNs1558CoreArithmeticLe

noncomputable section
namespace Arithmetic2.CoreArithmeticNs1558
open AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm Arithmetic2.PolynomialRingsNs1842.CoreArithmeticNs288 CoreArithmeticNs2816

namespace CoreArithmeticNs652

variable {P a k : ℕ}

theorem core_arithmetic_le_lem_1560 (hP : 1 ≤ P) {y t : ℕ} (ha : a ≤ P ^ tower 1 y) (hk : k ≤ tower 1 t) :
    a ^ k ≤ P ^ tower 1 (y + t) :=
  (core_arithmetic_le_lem_158 ha k).trans (Nat.pow_le_pow_right hP ((Nat.mul_le_mul_left _ hk).trans_eq (pow_add 2 y t).symm))

theorem sum_le_lem_1490 (g : ℕ) : 10 ^ 15 ≤ sumDef_256 g 5 ∧ g + 1 ≤ sumDef_256 g 5 ∧ sumDef_256 g 3 ≤ sumDef_256 g 5 ∧ sumDef_256 g 4 ≤ sumDef_256 g 5 := by
  unfold sumDef_256
  refine ⟨?_, le_trans (by omega) (Nat.le_self_pow (by norm_num) _), Nat.pow_le_pow_right (by omega) (by norm_num),
    Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  calc 10 ^ 15 = 1000 ^ 5 := by norm_num
    _ ≤ (1000 * (g + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5

theorem core_arithmetic_le_lem_6710 (g j : ℕ) : 2 ^ artinGaloisDef_780 g j ≤ (j + 2) ^ tower 1 (sumDef_256 g 5 + 2) := by
  have hl : 2 ^ Nat.log 2 (j + 1) ≤ j + 1 := Nat.pow_log_le_self 2 (by omega)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 2 ^ (Nat.log 2 (j + 1) + 1) ≤ (j + 2) ^ 2 := by
    rw [pow_succ]
    nlinarith
  rw [artinGaloisDef_780, pow_add]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ j + 2 by omega) _) polynomial_rings_mem_of_mvpoly_poly_lem_170).trans ?_
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by omega) ?_
  change 2 ^ sumDef_256 g 5 + 2 ≤ 2 ^ (sumDef_256 g 5 + 2)
  have h1 := Nat.one_le_two_pow (n := sumDef_256 g 5)
  have e : 2 ^ (sumDef_256 g 5 + 2) = 2 ^ sumDef_256 g 5 * 4 := by rw [pow_add]; norm_num
  omega

end CoreArithmeticNs652

open CoreArithmeticNs652 in
theorem core_arithmetic_eq_lem_10784 : CoreArithmeticNs1558.CoreArithmeticNs652 := by
  intro hF g j
  obtain ⟨h_norm_lt_hyp_10, hg, h3, h4⟩ := sum_le_lem_1490 g
  have hP : 2 ≤ j + 2 := by omega
  have hB := core_arithmetic_le_lem_6710 g j
  have hG := (hF 0).2.1 9 (2 ^ artinGaloisDef_780 g j)
  have hE : (0 + 11) ^ (2 * 9) ≤ tower 1 64 := by
    change _ ≤ 2 ^ 64
    norm_num
  have e2 : 2 * 10 ^ 15 * (g + 1) ^ 5 = 2 * sumDef_256 g 5 := by
    unfold sumDef_256
    ring
  rw [polynomialRingsDef_964, threeFold, e2, coreArithmeticDef_1056]
  generalize 2 ^ artinGaloisDef_780 g j = B at hB hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  generalize (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] B = F at hG ⊢
  generalize sumDef_256 g 3 = matrix_linear_eq_lem_12938 at h3 ⊢
  generalize sumDef_256 g 4 = combinatoricsGraphDef_634 at h4 ⊢
  generalize sumDef_256 g 5 = W at h_norm_lt_hyp_10 hg h3 h4 hB ⊢
  have hT : ∀ {c : ℕ}, c ≤ W → c ≤ (j + 2) ^ tower 1 W := fun h => core_arithmetic_le_lem_5222 hP (core_arithmetic_le_lem_5356 h)
  have val_fld_2744 : 2 ≤ W := by linarith
  have h1 : 0 + B + 2 ≤ (j + 2) ^ tower 1 (W + 3) := by
    rw [Nat.zero_add]
    exact core_arithmetic_le_lem_4270 (h := 0) hP hB (hT val_fld_2744) (by omega) (by omega)
  have h2 : F ≤ (j + 2) ^ tower 1 (W + 3 + 64) := hG.trans (core_arithmetic_le_lem_1560 (by omega) h1 hE)
  have h_eq_hyp_9622 : B * F ≤ (j + 2) ^ tower 1 (W + 68) := core_arithmetic_le_lem_4374 (h := 0) hP hB h2 (by omega) (by omega)
  have h_eq_hyp_1048 : 1 + B * F ≤ (j + 2) ^ tower 1 (W + 69) :=
    core_arithmetic_le_lem_4270 (h := 0) hP (hT (by omega)) h_eq_hyp_9622 (by omega) (by omega)
  have h5 : B * (1 + B * F) ≤ (j + 2) ^ tower 1 (W + 70) := core_arithmetic_le_lem_4374 (h := 0) hP hB h_eq_hyp_1048 (by omega) (by omega)
  have core_arithmetic_eq_lem_23628 : g + B * (1 + B * F) ≤ (j + 2) ^ tower 1 (W + 71) :=
    core_arithmetic_le_lem_4270 (h := 0) hP (hT (by omega)) h5 (by omega) (by omega)
  have h7 : g + B * (1 + B * F) + 1 ≤ (j + 2) ^ tower 1 (W + 72) :=
    core_arithmetic_le_lem_4270 (h := 0) hP core_arithmetic_eq_lem_23628 (hT (by omega)) (by omega) (by omega)
  have h_dvd_hyp_98 : (g + B * (1 + B * F) + 1) ^ 5 ≤ (j + 2) ^ tower 1 (W + 72 + 3) :=
    core_arithmetic_le_lem_1560 (by omega) h7 (by change 5 ≤ 2 ^ 3; norm_num)
  have hA : 10 ^ 15 * (g + B * (1 + B * F) + 1) ^ 5 ≤ (j + 2) ^ tower 1 (W + 76) :=
    core_arithmetic_le_lem_4374 (h := 0) hP (hT h_norm_lt_hyp_10) h_dvd_hyp_98 (by omega) (by omega)
  generalize 10 ^ 15 * (g + B * (1 + B * F) + 1) ^ 5 = A at hA ⊢
  have h_eq_hyp_1426 : 2 ^ combinatoricsGraphDef_634 ≤ (j + 2) ^ tower 1 W := core_arithmetic_le_lem_278 hP (core_arithmetic_le_lem_5356 h4)
  have hM : matrix_linear_eq_lem_12938 + 2 ^ combinatoricsGraphDef_634 + 1 + 1 ≤ (j + 2) ^ tower 1 (W + 3) :=
    core_arithmetic_le_lem_4270 (h := 0) (z := W + 3) hP
      (core_arithmetic_le_lem_4270 (h := 0) (z := W + 2) hP (core_arithmetic_le_lem_4270 (h := 0) (z := W + 1) hP (hT h3) h_eq_hyp_1426
        (by omega) (by omega)) (hT (by omega)) (by omega) (by omega)) (hT (by omega)) (by omega) (by omega)
  have hs : A + (matrix_linear_eq_lem_12938 + 2 ^ combinatoricsGraphDef_634 + 1 + 1) + 1 ≤ (j + 2) ^ tower 1 (W + 78) :=
    core_arithmetic_le_lem_4270 (h := 0) hP (core_arithmetic_le_lem_4270 (h := 0) (z := W + 77) hP hA hM (by omega) (by omega))
      (hT (by omega)) (by omega) (by omega)
  have h_step_hyp_848 : tower 1 (W + 78) ≤ 2 ^ (2 * W) := Nat.pow_le_pow_right (n := 2) (by norm_num) (show W + 78 ≤ 2 * W by linarith)
  have matrix_linear_eq_lem_662 : tower 4 combinatoricsGraphDef_634 = tower 3 (2 ^ combinatoricsGraphDef_634) := (core_arithmetic_le_of_abs_lem_36 1 combinatoricsGraphDef_634 3).symm
  calc tower 3 A + (tower 3 matrix_linear_eq_lem_12938 + tower 4 combinatoricsGraphDef_634 + 1) ≤ tower 3 A + tower 3 (matrix_linear_eq_lem_12938 + 2 ^ combinatoricsGraphDef_634 + 1 + 1) := by
        rw [matrix_linear_eq_lem_662]
        exact Nat.add_le_add_left (core_arithmetic_le_lem_4742 (core_arithmetic_le_lem_598 2 matrix_linear_eq_lem_12938 (2 ^ combinatoricsGraphDef_634)) le_rfl) _
    _ ≤ tower 3 (A + (matrix_linear_eq_lem_12938 + 2 ^ combinatoricsGraphDef_634 + 1 + 1) + 1) := core_arithmetic_le_lem_598 2 _ _
    _ ≤ _ := abs_eq_lem_236 3 (hs.trans (Nat.pow_le_pow_right (by omega) h_step_hyp_848))

end Arithmetic2.CoreArithmeticNs1558
