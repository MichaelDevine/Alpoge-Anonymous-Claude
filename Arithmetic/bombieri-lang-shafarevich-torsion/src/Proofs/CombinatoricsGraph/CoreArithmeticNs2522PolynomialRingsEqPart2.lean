import Proofs.MatrixLinear.CoreArithmeticNs2522ExpAbsSum
import Proofs.ComplexAnalytic.CoreArithmeticNs2522AnalyticEqDiff

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {K : ℕ} {p : (ν → ℝ) → ℂ}

omit [DecidableEq ν] in
private theorem WittSubspaceWeightNs2.polynomial_rings_eq_zero_lem_8 (k : WittSubspaceWeightNs2 0 Ω) (x : ν → ℝ) : x = 0 := by
  have h := k x
  rw [Nat.cast_zero, zero_mul] at h
  funext i
  exact pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm ((Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans h) (sq_nonneg _))

omit [DecidableEq ν] in
private theorem WittSubspaceWeightNs2.abs_le_lem_546 (k : WittSubspaceWeightNs2 K Ω) (x : ν → ℝ) : 0 ≤ matrixMatrixDef_162 Ω x := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [k.polynomial_rings_eq_zero_lem_8 x]
    simp [matrixMatrixDef_162]
  · have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    exact (mul_nonneg_iff_of_pos_left hK').1 ((Finset.sum_nonneg fun i _ => sq_nonneg (x i)).trans (k x))

omit [DecidableEq ν] in
theorem WittSubspaceWeightNs2.exp_card_norm_le_lem_8 (k : WittSubspaceWeightNs2 K Ω) (hp : ConvexMeasureNs1542 p) (s x : ν → ℝ) : ‖p x * matrixMatrixDef_96 Ω s x‖ ≤
    3 ^ (K * Fintype.card ν) * Real.exp (-(Real.pi / 2 * matrixMatrixDef_162 Ω x)) * Real.exp (-∑ i, |x i|) := by
  have hq := k.abs_le_lem_546 x
  have h1 : 2 * ∑ i, |x i| ≤ matrixMatrixDef_162 Ω x + (K * Fintype.card ν : ℕ) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have h0 : x = 0 := k.polynomial_rings_eq_zero_lem_8 x
      subst h0
      simpa using hq
    · have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      have h2 : K * (2 * ∑ i, |x i|) ≤ ∑ i, (x i ^ 2 + (K : ℝ) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (|x i| - K), sq_abs (x i)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
      refine le_of_mul_le_mul_left ?_ hK'
      push_cast
      nlinarith [k x]
  have h3 : Real.exp (K * Fintype.card ν : ℕ) ≤ 3 ^ (K * Fintype.card ν) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  calc ‖p x * matrixMatrixDef_96 Ω s x‖ ≤ Real.exp (∑ i, |x i|) * Real.exp (-(Real.pi * matrixMatrixDef_162 Ω x)) := by
        rw [norm_mul, exp_norm_eq_lem_10]
        exact mul_le_mul_of_nonneg_right (hp x) (Real.exp_pos _).le
    _ ≤ Real.exp (K * Fintype.card ν : ℕ) * Real.exp (-(Real.pi / 2 * matrixMatrixDef_162 Ω x)) * Real.exp (-∑ i, |x i|) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hq]
    _ ≤ _ := by gcongr

omit [DecidableEq ν] in
theorem WittSubspaceWeightNs2.log_prime_abs_le_lem (k : WittSubspaceWeightNs2 K Ω) (hp : ConvexMeasureNs1542 p) {N : ℕ} (hN : N ≠ 0) (s v : ν → ℝ) :
    Summable fun n : ν → ℤ => p (fun i => v i + N * n i) * matrixMatrixDef_96 Ω s fun i => v i + N * n i := by
  have hinj : Function.Injective fun n : ν → ℤ => fun i => (N : ℤ) * n i := fun n n' h =>
    funext fun i => mul_left_cancel₀ (Int.natCast_ne_zero.2 hN) (congrFun h i)
  have hs := ((exp_card_abs_le_lem_4 v).1.comp_injective hinj).mul_left (3 ^ (K * Fintype.card ν))
  refine Summable.of_norm_bounded hs fun n => (k.exp_card_norm_le_lem_8 hp s _).trans ?_
  have h1 : Real.exp (-(Real.pi / 2 * matrixMatrixDef_162 Ω fun i => v i + N * n i)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) (k.abs_le_lem_546 _)))
  simp only [Function.comp_apply, Int.cast_mul, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h1) (Real.exp_pos _).le

omit [DecidableEq ν] in
theorem combinatorics_graph_eq_of_sum_lem_50 (a : V ν) (p : (ν → ℝ) → ℂ) :
    matrixMatrixDef_18 Ω a p = ∑' l : ν → ℤ, p (fun i => l i + a.1 i) * term Ω a l := by
  unfold matrixMatrixDef_18 matrixSumMatrixDef_6
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun i => a.1 i + ((1 : ℕ) : ℝ) * l i) = fun i => l i + a.1 i := by
    funext i
    rw [Nat.cast_one, one_mul, add_comm]
  have e' : artinGaloisDef_132 (fun i => (l i : ℝ) + a.1 i) = IsIdealCardAbsExistsPred a l := by
    funext i
    simp [artinGaloisDef_132, IsIdealCardAbsExistsPred]
  rw [e, mul_left_comm, matrixMatrixDef_96, term, ← matrix_linear_eq_lem_4958, e']
  congr 2
  have e'' : (fun i => 2 * (l i : ℂ) + a.1 i) = (2 : ℂ) • IsIdealCardAbsExistsPred a l - artinGaloisDef_132 a.1 := by
    funext i
    simp only [IsIdealCardAbsExistsPred, artinGaloisDef_132, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e'', sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

omit [DecidableEq ν] in
theorem exp_card_norm_le_lem_4 (a : V ν) (j : Option ν) : mvpoly_poly_ideal_eq_zero_lem_10 Ω a j = matrixMatrixDef_18 Ω a fun x => j.elim 1 fun i => (x i : ℂ) := by
  rw [combinatorics_graph_eq_of_sum_lem_50, exp_norm_sum_eq_lem]
  refine tsum_congr fun l => ?_
  cases j <;> simp [IsIdealCardAbsExistsPred]

omit [DecidableEq ν] in
theorem WittSubspaceWeightNs2.exp_norm_abs_le_lem_20 (k : WittSubspaceWeightNs2 K Ω) (hp : ConvexMeasureNs1542 p) (a : V ν) {m : ℝ}
    (hm : ∀ l : ν → ℤ, m ≤ matrixMatrixDef_162 Ω fun i => a.1 i + l i) :
    ‖matrixMatrixDef_18 Ω a p‖ ≤ 12 ^ (K * Fintype.card ν) * Real.exp (-(Real.pi / 2 * m)) := by
  have h0 : ‖ex (-(artinGaloisDef_132 a.1 ⬝ᵥ artinGaloisDef_132 a.2))‖ = 1 := by
    rw [diff_exp_norm_eq_lem_2, matrix_linear_eq_lem_3812]
    simp
  obtain ⟨hs, ht⟩ := exp_card_abs_le_lem_4 a.1
  set C : ℝ := 3 ^ (K * Fintype.card ν) * Real.exp (-(Real.pi / 2 * m)) with hC
  have hb : ‖matrixSumMatrixDef_6 1 Ω a.2 a.1 p‖ ≤ C * ∑' l : ν → ℤ, Real.exp (-∑ i, |a.1 i + l i|) := by
    refine tsum_of_norm_bounded (hs.hasSum.mul_left C) fun l => ?_
    simp only [Nat.cast_one, one_mul]
    refine (k.exp_card_norm_le_lem_8 hp _ _).trans ?_
    have := hm l
    rw [hC]
    gcongr
  have h4 : (4 : ℝ) ^ Fintype.card ν ≤ 4 ^ (K * Fintype.card ν) := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have : IsEmpty ν := ⟨fun i => one_ne_zero (congrFun (k.polynomial_rings_eq_zero_lem_8 1) i)⟩
      simp
    · exact Nat.le_mul_of_pos_left _ hK
  rw [matrixMatrixDef_18, norm_mul, h0, one_mul]
  calc _ ≤ C * 4 ^ (K * Fintype.card ν) := hb.trans (mul_le_mul_of_nonneg_left (ht.trans h4) (by positivity))
    _ = _ := by
      rw [hC, show (12 : ℝ) = 3 * 4 by norm_num, mul_pow]
      ring

end CoreArithmeticNs2522
