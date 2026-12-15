import Proofs.CombinatoricsGraph.CoreArithmeticNs2522PolynomialRingsEqPart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522InjSurjStruct

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {N : ℕ} {v : Fin g → ℝ}

private theorem CombinatoricsGraphNs10.sum_eq_lem_460 (h : CombinatoricsGraphNs10 Ω) (t : ℝ) (v x : Fin g → ℝ) :
    matrixMatrixDef_162 Ω (fun i => v i + t * x i) =
      matrixMatrixDef_162 Ω v + 2 * t * (∑ i, ∑ j, v i * ((Ω i j).im * x j)) + t ^ 2 * matrixMatrixDef_162 Ω x := by
  have hs : ∑ i, ∑ j, x i * ((Ω i j).im * v j) = ∑ i, ∑ j, v i * ((Ω i j).im * x j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.symm.apply i j]; ring
  have e : 2 * t * (∑ i, ∑ j, v i * ((Ω i j).im * x j)) =
      t * (∑ i, ∑ j, v i * ((Ω i j).im * x j)) + t * ∑ i, ∑ j, x i * ((Ω i j).im * v j) := by
    rw [hs]; ring
  rw [e]
  simp only [matrixMatrixDef_162, dotProduct, mulVec, map_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem discr_log_abs_le_lem_54 (hN : coreArithmeticDef_1530 g ≤ N) : 16 * ((g : ℝ) + 2) * (g + 1).factorial ≤ N := by
  have h : 16 * (g + 2) * (g + 1).factorial ≤ N := by
    refine le_trans ?_ hN
    rw [coreArithmeticDef_1530, Nat.factorial_succ (g + 1), mul_assoc, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
  exact_mod_cast h

private theorem combinatorics_graph_le_lem_2574 (hN : coreArithmeticDef_1530 g ≤ N) : 16 * ((g : ℝ) + 2) ≤ N := by
  have h1 : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos (g + 1)
  exact le_trans (le_mul_of_one_le_right (by positivity) h1) (discr_log_abs_le_lem_54 hN)

private theorem abs_le_lem_712 (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  have h : |m| ≤ m ^ 2 := by
    rw [← sq_abs]; exact Int.le_self_sq _
  exact_mod_cast h

private theorem CombinatoricsGraphNs10.abs_sum_le_lem_44 (h : CombinatoricsGraphNs10 Ω) {r : ℝ} (core_arithmetic_eq_lem_15176 : ∀ i, |v i| ≤ r) (n : Fin g → ℤ) :
    |∑ i, ∑ j, v i * ((Ω i j).im * (n j : ℝ))| ≤ g ^ 2 * r * ∑ j, (Ω j j).im * (n j : ℝ) ^ 2 := by
  calc _ ≤ ∑ i, ∑ j, |v i * ((Ω i j).im * (n j : ℝ))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin g, ∑ j, r * (g * (Ω j j).im * (n j : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
        rw [abs_mul, abs_mul]
        exact mul_le_mul (core_arithmetic_eq_lem_15176 i) (mul_le_mul h1 (abs_le_lem_712 _) (abs_nonneg _) ((abs_nonneg _).trans h1))
          (by positivity) ((abs_nonneg _).trans (core_arithmetic_eq_lem_15176 i))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem CombinatoricsGraphNs10.abs_sum_le_lem_242 (h : CombinatoricsGraphNs10 Ω) (hN : coreArithmeticDef_1530 g ≤ N) (core_arithmetic_eq_lem_15176 : ∀ i, |v i| ≤ 2 / N) (n : Fin g → ℤ) :
    matrixMatrixDef_162 Ω v + (g + 2) * N * ∑ i, |(n i : ℝ)| ≤ matrixMatrixDef_162 Ω fun i => v i + N * n i := by
  have hL := discr_log_abs_le_lem_54 hN
  have hL' := combinatorics_graph_le_lem_2574 hN
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have val_fld_4070 : (0 : ℝ) < N := by linarith
  have hK : (0 : ℝ) < (g + 1).factorial := by exact_mod_cast Nat.factorial_pos (g + 1)
  have hc := (abs_le.1 (h.abs_sum_le_lem_44 core_arithmetic_eq_lem_15176 n)).1
  have hf : ∑ j, (Ω j j).im * (n j : ℝ) ^ 2 ≤ (g + 1).factorial * matrixMatrixDef_162 Ω fun i => n i :=
    h.hermite.form fun i => n i
  have hS : ∑ i, |(n i : ℝ)| ≤ 2 * ∑ j, (Ω j j).im * (n j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (abs_le_lem_712 _).trans ?_
    nlinarith [h.core_arithmetic_ne_zero_lem_442 j, sq_nonneg (n j : ℝ)]
  have hS0 : 0 ≤ ∑ i, |(n i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [h.sum_eq_lem_460 N v fun i => n i]
  generalize ∑ i, |(n i : ℝ)| = S at *
  generalize ∑ j, (Ω j j).im * (n j : ℝ) ^ 2 = D at *
  generalize ∑ i, ∑ j, v i * ((Ω i j).im * (n j : ℝ)) = C at *
  generalize (matrixMatrixDef_162 Ω fun i => n i) = Q at *
  have hD : 0 ≤ D := by linarith
  have hQ : 0 ≤ Q := by
    by_contra hq
    nlinarith [mul_pos hK (neg_pos.2 (not_le.1 hq))]
  have h1 : -(4 * g ^ 2 * D) ≤ 2 * N * C := by
    have e : 2 * N * -(g ^ 2 * (2 / N) * D) = -(4 * (g : ℝ) ^ 2 * D) := by field_simp; ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have h2 : 16 * (g + 2) * D ≤ N * Q := by
    calc _ ≤ 16 * ((g : ℝ) + 2) * ((g + 1).factorial * Q) := mul_le_mul_of_nonneg_left hf (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hL hQ
  have h3 := mul_le_mul_of_nonneg_left h2 val_fld_4070.le
  have h4 : (g + 2) * N * S ≤ (g + 2) * N * (2 * D) := mul_le_mul_of_nonneg_left hS (by positivity)
  have h5 : 4 * (g : ℝ) ^ 2 * D ≤ 14 * (g + 2) * N * D :=
    mul_le_mul_of_nonneg_right (by nlinarith) hD
  nlinarith

private theorem CombinatoricsGraphNs10.coeff_norm_le_of_poly_lem (h : CombinatoricsGraphNs10 Ω) (hN : coreArithmeticDef_1530 g ≤ N) (core_arithmetic_eq_lem_15176 : ∀ i, |v i| ≤ 2 / N)
    {p : (Fin g → ℝ) → ℂ} (hp : ConvexMeasureNs1542 p) (s : Fin g → ℝ) {n : Fin g → ℤ} (hn : n ≠ 0) :
    ‖p (fun i => v i + N * n i) * matrixMatrixDef_96 Ω s fun i => v i + N * n i‖ ≤
      Real.exp (-((g + 2) * N)) * ‖matrixMatrixDef_96 Ω s v‖ * Real.exp (-(2 * g)) * Real.exp (-∑ i, |(n i : ℝ)|) := by
  have hL := combinatorics_graph_le_lem_2574 hN
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have val_fld_4070 : (0 : ℝ) < N := by linarith
  have h1 := h.abs_sum_le_lem_242 hN core_arithmetic_eq_lem_15176 n
  have h2 : ∑ i, |v i + N * n i| ≤ 1 + N * ∑ i, |(n i : ℝ)| := by
    have e : (g : ℝ) * (2 / N) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one val_fld_4070]; linarith
    calc _ ≤ ∑ i : Fin g, (2 / N + N * |(n i : ℝ)|) := Finset.sum_le_sum fun i _ => by
          refine (abs_add_le _ _).trans (add_le_add (core_arithmetic_eq_lem_15176 i) ?_)
          rw [abs_mul, abs_of_pos val_fld_4070]
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Finset.mul_sum]
          linarith
  have h3 : 1 ≤ ∑ i, |(n i : ℝ)| := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
    have e : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    exact e.trans (Finset.single_le_sum (f := fun i => |(n i : ℝ)|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  rw [norm_mul, exp_norm_eq_lem_10, exp_norm_eq_lem_10]
  refine (mul_le_mul_of_nonneg_right (hp _) (Real.exp_pos _).le).trans ?_
  simp only [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  generalize ∑ i, |(n i : ℝ)| = S at *
  have h4 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  have h5 : 3 * ((g + 2) * N * S) ≤ Real.pi * ((g + 2) * N * S) :=
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity)
  have core_arithmetic_eq_lem_23628 : (g + 2) * N ≤ (g + 2) * N * S := le_mul_of_one_le_right (by positivity) h3
  have h7 : S ≤ N * S := le_mul_of_one_le_left (by linarith) (by linarith)
  have h_dvd_hyp_98 : g * 1 ≤ g * (N * S) := mul_le_mul_of_nonneg_left (by linarith) hg
  nlinarith

theorem CombinatoricsGraphNs10.exp_norm_le_of_abs_lem_8 (h : CombinatoricsGraphNs10 Ω) (hN : coreArithmeticDef_1530 g ≤ N) (core_arithmetic_eq_lem_15176 : ∀ i, |v i| ≤ 2 / N)
    {p : (Fin g → ℝ) → ℂ} (hp : ConvexMeasureNs1542 p) (s : Fin g → ℝ) :
    ‖matrixSumMatrixDef_6 N Ω s v p - p v * matrixMatrixDef_96 Ω s v‖ ≤ Real.exp (-((g + 2) * N)) * ‖matrixMatrixDef_96 Ω s v‖ := by
  have val_fld_4070 : N ≠ 0 := by
    have := combinatorics_graph_le_lem_2574 hN
    rintro rfl
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    simp only [Nat.cast_zero] at *
    linarith
  have hs := exp_card_abs_le_lem_4 (0 : Fin g → ℝ)
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at hs
  rw [matrixSumMatrixDef_6, (h.InjSurjStruct.log_prime_abs_le_lem hp val_fld_4070 s v).tsum_eq_add_tsum_ite 0]
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, add_sub_cancel_left]
  have h4 : Real.exp (-(2 * g)) * 4 ^ g ≤ 1 := by
    rw [show (-(2 * g) : ℝ) = g * -2 by ring, Real.exp_nat_mul, ← mul_pow]
    refine pow_le_one₀ (by positivity) ?_
    have e : Real.exp (-2) * (Real.exp 1 * Real.exp 1) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    nlinarith [Real.exp_pos (-2), mul_le_mul e1 e1 (by norm_num) (Real.exp_pos 1).le]
  refine (tsum_of_norm_bounded (hs.1.mul_left
    (Real.exp (-((g + 2) * N)) * ‖matrixMatrixDef_96 Ω s v‖ * Real.exp (-(2 * g)))).hasSum fun n => ?_).trans ?_
  · split_ifs with hn
    · rw [norm_zero]; positivity
    · exact h.coeff_norm_le_of_poly_lem hN core_arithmetic_eq_lem_15176 hp s hn
  · rw [tsum_mul_left, mul_assoc]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_mul_of_nonneg_left hs.2 (Real.exp_pos _).le).trans h4)

end CoreArithmeticNs2522
