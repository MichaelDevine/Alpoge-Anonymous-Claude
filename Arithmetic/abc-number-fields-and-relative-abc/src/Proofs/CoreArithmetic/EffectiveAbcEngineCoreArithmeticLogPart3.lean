import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmetic850Part3
import Proofs.CoreArithmetic.CoreArithmeticNs2294CoreArithmeticLePart3
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphEqPart5
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticLePart7
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticLePart8
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphLePart6
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticEqPart4
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphLePart5

noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666 E E.CoreArithmeticNs3278 E.CoreArithmeticNs3914

theorem core_arithmetic_prop_of_log_lem_16 {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ^ 3 ≤ t)
    (matrix_eq_zero_lem_168 : t ^ (coreArithmeticDef_50 n * 530) ≤ J)
    (diff_on_diff_exists_lem_8 : Real.log J ≤ t) : ContainsSpecialLinear n (coreArithmeticDef_50 n) (coreArithmeticDef_50 n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ coreArithmeticDef_1512 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ coreArithmeticDef_1512 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have log_sum_prod_exists_lem : 2000 ≤ coreArithmeticDef_1512 2000 n := le_max_right _ _
  have convexMeasureDef_696 : (coreArithmeticDef_1512 2000 n : ℝ) + 1 ≤ ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ^ 3 :=
      le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have tensorPower : ∀ k ≤ coreArithmeticDef_50 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans matrix_eq_zero_lem_168
  have matrix_linear_eq_of_matrix_lem_1076 : t ≤ J := by simpa using tensorPower 1 (by unfold coreArithmeticDef_50; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2
      (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (coreArithmeticDef_50 n * 530) ≤ J := matrix_eq_zero_lem_168
  have CoreArithmeticNs3552 : ((coreArithmeticDef_50 n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((coreArithmeticDef_50 n * 530 : ℕ) : ℝ) ≤ (coreArithmeticDef_50 n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (coreArithmeticDef_50 n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := diff_on_diff_exists_lem_8
  exact ⟨diff_on_diff_exists_lem_8, by linarith, by unfold coreArithmeticDef_50; omega, ⟨CoreArithmeticNs3552, by linarith, by nlinarith⟩, hC,
    tensorPower _ (by unfold coreArithmeticDef_50; omega)⟩

theorem log_le_lem_1422 {n K : ℕ} {J t : ℝ} (hn : 0 < n)
    (hT : 10 ^ 6 * ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ^ 3 ≤ t) (matrix_eq_zero_lem_168 : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ coreArithmeticDef_1512 2000 n := Nat.cast_nonneg _
  have convexMeasureDef_696 : (1 : ℝ) ≤ ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have convexMeasureDef_642 : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans matrix_eq_zero_lem_168)
  have tensorPower : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem core_arithmetic_eq_lem_5848 : IsCoreArithmeticEqPred1238 := by
  intro hL A d hc n J t 𝔖 hn hT matrix_eq_zero_lem_168 h_lin_indep_not_hyp h𝔖 card
  have hB := core_arithmetic_prop_of_log_lem_16 hT matrix_eq_zero_lem_168 (log_le_lem_1422 hn hT matrix_eq_zero_lem_168 h_lin_indep_not_hyp)
  have h_le_hyp_6700 : (20 : ℝ) ≤ t := by linarith [hB.prop_fld_270.2.1, Nat.cast_nonneg (α := ℝ) n]
  have tensorPower : ∀ k ≤ coreArithmeticDef_50 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans matrix_eq_zero_lem_168
  have lifts := hL d hc n J t hn hT hB.prop_fld_1246 h_lin_indep_not_hyp
  have small : 3 * CoreArithmeticNs3278.IsConvexMeasureLePred t < 1 - 1 / 2 := by
    have : CoreArithmeticNs3278.IsConvexMeasureLePred t ≤ (20 : ℝ)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h_le_hyp_6700) 2
    linarith
  obtain ⟨ζ, ζ', val_fld_4452, coreArithmeticDef_1396⟩ := convex_measure_prop_lem_702 (θ := 1 / 2) le_rfl (by norm_num)
      (by linarith [hB.prop_fld_530])
    (by linarith) small (tensorPower _ (by unfold coreArithmeticDef_50; omega)) (by linarith [hB.combinatorics_graph_le_lem_480]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := CoreArithmeticNs3278.CombinatoricsGraphNs232.combinatorics_graph_eq_lem_1400
      (Arithmetic2.E.CombinatoricsGraphNs232.CombinatoricsGraphNs812.combinatorics_graph_le_lem_2016 Arithmetic2.E.CombinatoricsGraphNs232.CombinatoricsGraphNs812.combinatorics_graph_le_lem_584)
    (CoreArithmeticNs3278.CombinatoricsGraphNs232.combinatorics_graph_eq_lem_3208 CoreArithmeticNs3278.CombinatoricsGraphNs232.combinatorics_graph_eq_lem_6386)
        (CoreArithmeticNs3278.CombinatoricsGraphNs232.core_arithmetic_eq_lem_21148 Arithmetic2.E.CombinatoricsGraphNs232.core_arithmetic_eq_lem_19162)
    CoreArithmeticNs3278.CombinatoricsGraphNs232.core_arithmetic_le_lem_4366 CoreArithmeticNs3278.CombinatoricsGraphNs232.CoreArithmeticNs2294.core_arithmetic_eq_lem_2790
    ⟨coreArithmeticDef_50 n, coreArithmeticDef_50 n * 530, 2000, J, t, hc, hB, ζ, ζ', val_fld_4452, coreArithmeticDef_1396⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end Arithmetic2.EffectiveAbcEngine

end

namespace Arithmetic2.EffectiveAbcEngine
open E CoreArithmeticNs3914

theorem core_arithmetic_le_lem_5638 {n : ℕ} (hn : 0 < n) : coreArithmeticDef_50 n * 530 ≤ 2 ^ 21 * n := by
  unfold coreArithmeticDef_50 coreArithmeticDef_1512
  omega

theorem core_arithmetic_eq_lem_18876 : IsLogExistsPred44 := by
  intro n Q J hn hQ matrix_eq_zero_lem_168
  have h_le_hyp_2772 := core_arithmetic_le_lem_5638 hn
  have hK0 : 0 < coreArithmeticDef_50 n * 530 := by unfold coreArithmeticDef_50; omega
  generalize coreArithmeticDef_50 n * 530 = K at matrix_eq_zero_lem_168 h_le_hyp_2772 hK0 ⊢
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast hK0
  have h_le_hyp_10878 : (K : ℝ) ≤ 2 ^ 21 * n := by exact_mod_cast h_le_hyp_2772
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have three : Real.exp (100 * n ^ 2) ≤ 3 ^ (100 * n ^ 2) := by
    have e : Real.exp (100 * n ^ 2) = Real.exp 1 ^ (100 * n ^ 2) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have p1 : (1 : ℝ) ≤ 3 ^ (100 * n ^ 2) := one_le_pow₀ (by norm_num)
  have constantZero : 0 < Q * 3 ^ (100 * n ^ 2) := by positivity
  have ConvexMeasureNs1902 : 0 < J := (pow_pos constantZero _).trans_le matrix_eq_zero_lem_168
  obtain ⟨y, hy⟩ : ∃ y, Real.log J = K * y := ⟨Real.log J / K, by field_simp⟩
  have hB : Q * 3 ^ (100 * n ^ 2) ≤ Real.exp y := by
    rw [← Real.exp_log constantZero, Real.exp_le_exp]
    have := Real.log_le_log (pow_pos constantZero _) matrix_eq_zero_lem_168
    rw [Real.log_pow, hy] at this
    exact le_of_mul_le_mul_left this (by linarith)
  have h_step_hyp_59956 : 100 * (n : ℝ) ^ 2 ≤ y := Real.exp_le_exp.1 (three.trans (le_trans (by nlinarith) hB))
  refine ⟨Real.exp y, le_trans (by nlinarith)
      hB, by rw [← Real.exp_nat_mul, ← hy, Real.exp_log ConvexMeasureNs1902], ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, y = 4 * n * x := ⟨y / (4 * n), by field_simp⟩
  have h_step_hyp_422 : 25 * (n : ℝ) ≤ x := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 4 * (n : ℝ) by linarith)
    nlinarith
  have x0 : 25 ≤ x := by linarith
  have taylor : x ^ 12 / (12 : ℕ).factorial ≤ Real.exp x :=
      Real.pow_div_factorial_le_exp x (by linarith) 12
  have fact : ((12 : ℕ).factorial : ℝ) = 479001600 := by norm_num [Nat.factorial]
  have nine : (25 : ℝ) ^ 9 ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) x0 9
  have convexMeasureDef_696 : 625 * ((n : ℝ) * n * x) ≤ x ^ 3 := by
    have : 25 * (n : ℝ) * (25 * n) ≤ x * x := mul_le_mul h_step_hyp_422 h_step_hyp_422 (by linarith) (by linarith)
    nlinarith
  have nn : 25 ≤ (n : ℝ) * n * x := by nlinarith
  have small : 7000 * x ^ 3 ≤ Real.exp x := by
    refine le_trans ?_ taylor
    rw [fact, le_div_iff₀ (by norm_num), show x ^ 12 = x ^ 9 * x ^ 3 by ring]
    have : 0 ≤ x ^ 3 := by positivity
    nlinarith
  have zmod_exists_lem_60 : 5 ≤ Real.exp (x / 2) := le_trans (by linarith) (Real.add_one_le_exp _)
  have base : 2 * Real.log J + 4 ≤ Real.exp (x / 2) * Real.exp x := by
    have h₁ : (K : ℝ) * y ≤ 2 ^ 21 * n * (4 * n * x) := by
      rw [hx]; exact mul_le_mul_of_nonneg_right h_le_hyp_10878 (by positivity)
    have h₂ : 5 * Real.exp x ≤ Real.exp (x / 2) * Real.exp x :=
        mul_le_mul_of_nonneg_right zmod_exists_lem_60 (Real.exp_pos _).le
    rw [hy]
    nlinarith
  have convexMeasureDef_642 : 0 ≤ 2 * Real.log J + 4 := by
    have : 0 ≤ (K : ℝ) * y := by rw [hx]; positivity
    rw [hy]; linarith
  have root : √(Real.exp y) = Real.exp (n * (x / 2)) * (Real.exp (x / 2) * Real.exp x) ^ n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_half, hx]
    congr 1
    ring
  rw [root]
  refine mul_le_mul (zmod_exists_lem_60.trans (Real.exp_le_exp.2 (by nlinarith))) (pow_le_pow_left₀ convexMeasureDef_642 base n)
      (pow_nonneg convexMeasureDef_642 n)
    (Real.exp_pos _).le

theorem core_arithmetic_le_lem_1118 (j : ℕ) : j ^ 2 * (j + 300) ≤ 2 ^ (15 + 3 * (j / 11)) := by
  have key : ∀ q : ℕ, (11 * q + 10) ^ 2 * (11 * q + 310) ≤ 2 ^ (15 + 3 * q) := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      rw [show 15 + 3 * (q + 1) = 15 + 3 * q + 3 by ring, pow_add]
      refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
      nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)) (key (j / 11))

theorem core_arithmetic_le_lem_2924 : PolynomialRingsNs336 := by
  intro size height j hj
  have core_arithmetic_eq_lem_23628 : 6 ≤ MatrixLinearNs1664.coreArithmeticDef_376 j := by unfold MatrixLinearNs1664.coreArithmeticDef_376; omega
  have h_le_hyp_2270 : 64 ≤ MatrixLinearNs1664.depth j := (Nat.pow_le_pow_right (by norm_num) core_arithmetic_eq_lem_23628 : 2 ^ 6 ≤
      2 ^ MatrixLinearNs1664.coreArithmeticDef_376 j)
  have convexMeasureDef_696 : (MatrixLinearNs1664.depth j + 1) ^ 3 ≤ 2 * 2 ^ (3 * MatrixLinearNs1664.coreArithmeticDef_376 j) := by
    rw [mul_comm 3, pow_mul]
    change _ ≤ 2 * MatrixLinearNs1664.depth j ^ 3
    generalize MatrixLinearNs1664.depth j = D at h_le_hyp_2270
    nlinarith [Nat.mul_le_mul_right (D * D) h_le_hyp_2270, Nat.mul_le_mul_right D h_le_hyp_2270]
  have H := height size coreArithmeticDef_850 (2 ^ 26 * (MatrixLinearNs1664.depth j + 1)) j hj (by omega) fun m hm => by
    generalize MatrixLinearNs1664.depth j = D at h_le_hyp_2270 hm
    have sq : 1400 ≤ (D + 1) ^ 2 := by nlinarith
    have h₁ : 100 ^ 200 ≤ m :=
      calc 100 ^ 200 ≤ (2 ^ 7) ^ 200 := Nat.pow_le_pow_left (by norm_num) 200
        _ = 2 ^ (7 * 200) := (pow_mul _ _ _).symm
        _ ≤ m := (Nat.pow_le_pow_right (by norm_num) sq).trans hm
    have h₂ : 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 200 :=
      calc 3 ^ (100 * (D + 1) ^ 2) ≤ (2 ^ 2) ^ (100 * (D + 1) ^ 2) :=
            Nat.pow_le_pow_left (by norm_num) _
        _ = (2 ^ (D + 1) ^ 2) ^ 200 := by
          rw [← pow_mul, ← pow_mul, show 2 * (100 * (D + 1) ^ 2) = (D + 1) ^ 2 * 200 by ring]
        _ ≤ m ^ 200 := Nat.pow_le_pow_left hm 200
    have h₃ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 801 := by
      rw [mul_pow, ← pow_mul, show 801 = 1 + 3 * 200 + 200 from rfl, pow_add, pow_add, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂
    have m1 : 0 < m := lt_of_lt_of_le (by positivity) hm
    refine (Nat.pow_le_pow_left h₃ _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right m1 ?_
    unfold coreArithmeticDef_50 coreArithmeticDef_1512
    omega
  refine H.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  calc 2 ^ 28 * j ^ 2 * (j + 300) * (MatrixLinearNs1664.depth j + 1) ^ 2 * (2 ^ 26 * (MatrixLinearNs1664.depth j + 1))
      = 2 ^ 54 * (j ^ 2 * (j + 300)) * (MatrixLinearNs1664.depth j + 1) ^ 3 := by ring
    _ ≤ 2 ^ 54 * 2 ^ (15 + 3 * (j / 11)) * (2 * 2 ^ (3 * MatrixLinearNs1664.coreArithmeticDef_376 j)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (core_arithmetic_le_lem_1118 j)) convexMeasureDef_696
    _ = 2 ^ (54 + (15 + 3 * (j / 11)) + (1 + 3 * MatrixLinearNs1664.coreArithmeticDef_376 j)) := by
        rw [pow_add 2 (54 + _), pow_add 2 54, pow_add 2 1, pow_one]
    _ ≤ 2 ^ (12 * j + 65) := Nat.pow_le_pow_right (by norm_num) (by unfold MatrixLinearNs1664.coreArithmeticDef_376; omega)

end Arithmetic2.EffectiveAbcEngine
