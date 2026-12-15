import Proofs.PolynomialRings.PolynomialRingsNs312Matrix88
import Proofs.CombinatoricsGraph.AbelianHeightsExpNormEq
import Proofs.MatrixLinear.CoreArithmeticNs2522ExpAbsSum

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs312
open Matrix Complex CoreArithmeticNs2522
open scoped Nat

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {v : Fin g → ℝ}

namespace CombinatoricsGraphNs256

theorem sum_eq_lem_460 (h : CombinatoricsGraphNs10 τ) (t : ℝ) (v x : Fin g → ℝ) :
    matrixMatrixDef_162 τ (fun i => v i + t * x i) =
      matrixMatrixDef_162 τ v + 2 * t * (∑ i, ∑ j, v i * ((τ i j).im * x j)) + t ^ 2 * matrixMatrixDef_162 τ x := by
  have hs : ∑ i, ∑ j, x i * ((τ i j).im * v j) = ∑ i, ∑ j, v i * ((τ i j).im * x j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.symm.apply i j]; ring
  have e : 2 * t * (∑ i, ∑ j, v i * ((τ i j).im * x j)) =
      t * (∑ i, ∑ j, v i * ((τ i j).im * x j)) + t * ∑ i, ∑ j, x i * ((τ i j).im * v j) := by
    rw [hs]; ring
  rw [e]
  simp only [matrixMatrixDef_162, dotProduct, mulVec, map_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem abs_le_lem_712 (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  have h : |m| ≤ m ^ 2 := by
    rw [← sq_abs]; exact Int.le_self_sq _
  exact_mod_cast h

theorem abs_sum_le_lem_44 (h : CombinatoricsGraphNs10 τ) {r : ℝ} (core_arithmetic_eq_lem_15176 : ∀ i, |v i| ≤ r) (n : Fin g → ℤ) :
    |∑ i, ∑ j, v i * ((τ i j).im * (n j : ℝ))| ≤ g ^ 2 * r * ∑ j, (τ j j).im * (n j : ℝ) ^ 2 := by
  calc _ ≤ ∑ i, ∑ j, |v i * ((τ i j).im * (n j : ℝ))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin g, ∑ j, r * (g * (τ j j).im * (n j : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 : |(τ i j).im| ≤ g * (τ j j).im := h.hermite.size i j
        rw [abs_mul, abs_mul]
        exact mul_le_mul (core_arithmetic_eq_lem_15176 i) (mul_le_mul h1 (abs_le_lem_712 _) (abs_nonneg _) ((abs_nonneg _).trans h1))
          (by positivity) ((abs_nonneg _).trans (core_arithmetic_eq_lem_15176 i))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem abs_sum_le_lem_242 (h : CombinatoricsGraphNs10 τ) {M : ℝ} (hM : 4 * g ^ 2 * (g + 1)! ≤ M) (core_arithmetic_eq_lem_15176 : ∀ i, |v i| ≤ 1)
    (k : Fin g → ℤ) :
    matrixMatrixDef_162 τ v + M ^ 2 / (4 * (g + 1)!) * ∑ i, |(k i : ℝ)| ≤ matrixMatrixDef_162 τ fun i => v i + M * k i := by
  have hK : (0 : ℝ) < (g + 1)! := by exact_mod_cast Nat.factorial_pos (g + 1)
  have prop_fld_1538 : 0 ≤ M := le_trans (by positivity) hM
  have hc := (abs_le.1 (abs_sum_le_lem_44 h core_arithmetic_eq_lem_15176 k)).1
  have hf : ∑ j, (τ j j).im * (k j : ℝ) ^ 2 ≤ (g + 1)! * matrixMatrixDef_162 τ fun i => k i := h.hermite.form fun i => k i
  have hS : ∑ i, |(k i : ℝ)| ≤ 2 * ∑ j, (τ j j).im * (k j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (abs_le_lem_712 _).trans ?_
    nlinarith [h.core_arithmetic_ne_zero_lem_442 j, sq_nonneg (k j : ℝ)]
  have hS0 : 0 ≤ ∑ i, |(k i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [sum_eq_lem_460 h M v fun i => k i]
  generalize ∑ i, |(k i : ℝ)| = S at *
  generalize ∑ j, (τ j j).im * (k j : ℝ) ^ 2 = D at *
  generalize ∑ i, ∑ j, v i * ((τ i j).im * (k j : ℝ)) = C at *
  generalize (matrixMatrixDef_162 τ fun i => k i) = Q at *
  generalize ((g + 1)! : ℝ) = K at *
  have hD : 0 ≤ D := by linarith
  have h1 : -(2 * M * g ^ 2 * D) ≤ 2 * M * C := by nlinarith
  have h2 : M ^ 2 * D ≤ K * (M ^ 2 * Q) := by nlinarith [sq_nonneg M]
  have h3 : 2 * M * g ^ 2 * D * K ≤ M * (M / 2) * D := by
    have := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ M * D / 2)
    nlinarith
  have key : M ^ 2 * S / 4 ≤ K * (2 * M * C + M ^ 2 * Q) := by nlinarith [mul_le_mul_of_nonneg_left h1 hK.le]
  have : M ^ 2 / (4 * K) * S ≤ 2 * M * C + M ^ 2 * Q := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith


theorem polynomial_rings_le_lem_1748 {y a : ℝ} (hy : 0 ≤ y) (ha : 1 ≤ a) (d : ℕ) :
    (1 + y) ^ d ≤ a ^ d * Real.exp (d * y / a) := by
  have ha0 : 0 < a := by linarith
  have h1 : 1 + y ≤ a * Real.exp (y / a) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y / a)) ha0.le
    have e : a * (y / a + 1) = y + a := by field_simp
    linarith
  calc (1 + y) ^ d ≤ (a * Real.exp (y / a)) ^ d := pow_le_pow_left₀ (by linarith) h1 d
    _ = a ^ d * Real.exp (d * y / a) := by rw [mul_pow, ← Real.exp_nat_mul, mul_div_assoc]

theorem exp_norm_abs_ne_zero_lem (u : Fin g → ℝ) : ‖matrixDef_738 τ 0 u‖ = Real.exp (-(Real.pi * matrixMatrixDef_162 τ u)) := by
  rw [exp_norm_eq_of_matrix_lem_22]
  congr 1
  simp [matrixMatrixDef_162, dotProduct]

theorem abs_sum_le_lem_22 {n : Fin g → ℤ} (hn : n ≠ 0) : 1 ≤ ∑ i, |(n i : ℝ)| := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  have e : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  exact e.trans (Finset.single_le_sum (f := fun i => |(n i : ℝ)|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))

theorem abs_sum_le_lem_118 {M : ℝ} (hM : 0 ≤ M) (core_arithmetic_eq_lem_15176 : ∀ i, |v i| ≤ 1) (k : Fin g → ℤ) :
    ∑ i, |v i + M * k i| ≤ g + M * ∑ i, |(k i : ℝ)| := by
  calc ∑ i, |v i + M * k i| ≤ ∑ i, (1 + M * |(k i : ℝ)|) :=
        Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans (add_le_add (core_arithmetic_eq_lem_15176 i) (by rw [abs_mul, abs_of_nonneg hM]))
    _ = g + M * ∑ i, |(k i : ℝ)| := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Finset.mul_sum]

end CombinatoricsGraphNs256

namespace CombinatoricsGraphNs256

theorem combinatorics_graph_le_lem_1630 {g d M : ℕ} (hM : polynomialRingsDef_120 g d ≤ M) :
    4 * (g : ℝ) ^ 2 * (g + 1)! ≤ M ∧ ((d : ℝ) + 4 * g + 2) * (4 * (g + 1)!) ≤ M ∧
      8 * ((d : ℝ) + 1) * (g + 1)! ≤ M ∧ (1 : ℝ) ≤ M := by
  have hK : (1 : ℝ) ≤ (g + 1)! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP : 4 * (4 * (g + d) + 15) ≤ 2 ^ (4 * (g + d + 4)) := by
    have h1 := Nat.lt_two_pow_self (n := 4 * (g + d) + 14)
    have h2 : 2 ^ (4 * (g + d + 4)) = 4 * 2 ^ (4 * (g + d) + 14) := by
      rw [show 4 * (g + d + 4) = 2 + (4 * (g + d) + 14) by ring, pow_add]
      norm_num
    rw [h2]
    linarith
  have hQ : 4 * g ^ 2 ≤ 2 ^ (4 * (g + d + 4)) := by
    have h1 : g ^ 2 ≤ (2 ^ g) ^ 2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 2
    have h3 : 2 ^ (g * 2 + 2) ≤ 2 ^ (4 * (g + d + 4)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← pow_mul] at h1
    rw [pow_add] at h3
    linarith
  have h_step_hyp_24042 : (2 : ℝ) ^ (4 * (g + d + 4)) * (g + 1)! ≤ M := by
    have := hM
    unfold polynomialRingsDef_120 at this
    exact_mod_cast this
  have hA : (4 * (4 * ((g : ℝ) + d) + 15)) * (g + 1)! ≤ M :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hP) (by positivity)) h_step_hyp_24042
  have hga : 4 * (g : ℝ) ^ 2 * (g + 1)! ≤ M :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (by positivity)) h_step_hyp_24042
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_le_hyp_1700 : 0 ≤ (g : ℝ) * (g + 1)! := mul_nonneg hg0 (by positivity)
  have h_le_hyp_1662 : 0 ≤ (d : ℝ) * (g + 1)! := mul_nonneg core_arithmetic_exists_lem_828 (by positivity)
  refine ⟨hga, by linarith, by linarith, by linarith⟩

theorem exp_norm_le_of_matrix_lem_32 {g d M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ} {B : ℝ}
    {v v' : Fin g → ℝ} (hτ : CombinatoricsGraphNs10 τ) (hM : polynomialRingsDef_120 g d ≤ M) (core_arithmetic_eq_lem_15176 : ∀ j, |v j| ≤ 1) (hv' : ∀ j, |v' j| ≤ 1)
    (hF : ∀ x x', ‖F x x'‖ ≤ B * (1 + M * (∑ j, |x j| + ∑ j, |x' j|)) ^ d) (hB : 0 ≤ B)
    (k : (Fin g → ℤ) × (Fin g → ℤ)) : ‖matrixDef_88 M τ F v v' k‖ ≤
      B * (8 * (d + 1) * (g + 1)!) ^ d * Real.exp M * ‖matrixDef_738 τ 0 v * matrixDef_738 τ 0 v'‖ *
        Real.exp (-(2 * ((M : ℝ) ^ 2 / (4 * (g + 1)!)) * (∑ i, |(k.1 i : ℝ)| + ∑ i, |(k.2 i : ℝ)|))) := by
  obtain ⟨hga, -, haM, hM1⟩ := combinatorics_graph_le_lem_1630 hM
  have hK : (0 : ℝ) < (g + 1)! := by exact_mod_cast Nat.factorial_pos (g + 1)
  have hK1 : (1 : ℝ) ≤ (g + 1)! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h_step_hyp_21130 : (g : ℝ) ≤ (g + 1)! := by exact_mod_cast (Nat.le_succ g).trans (Nat.self_le_factorial (g + 1))
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have prop_fld_1538 : (0 : ℝ) ≤ M := by linarith
  have hx := abs_sum_le_lem_118 prop_fld_1538 core_arithmetic_eq_lem_15176 k.1
  have hx' := abs_sum_le_lem_118 prop_fld_1538 hv' k.2
  have hg1 := abs_sum_le_lem_242 hτ hga core_arithmetic_eq_lem_15176 k.1
  have hg2 := abs_sum_le_lem_242 hτ hga hv' k.2
  have h_ne_zero_hyp_1302 := hF (fun i => v i + M * k.1 i) (fun i => v' i + M * k.2 i)
  have hS1 : 0 ≤ ∑ i, |(k.1 i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hS2 : 0 ≤ ∑ i, |(k.2 i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [matrixDef_88, norm_mul, norm_mul, exp_norm_abs_ne_zero_lem, exp_norm_abs_ne_zero_lem, norm_mul,
    exp_norm_abs_ne_zero_lem, exp_norm_abs_ne_zero_lem]
  generalize ∑ i, |(k.1 i : ℝ)| = S1 at *
  generalize ∑ i, |(k.2 i : ℝ)| = CoreArithmeticNs2740 at *
  generalize ((g + 1)! : ℝ) = K at *
  generalize hL : (M : ℝ) ^ 2 / (4 * K) = L at *
  have hLK : L * (4 * K) = (M : ℝ) ^ 2 := by rw [← hL]; field_simp
  have h_le_hyp_4022 : 0 ≤ L := by rw [← hL]; positivity
  generalize hY : (M : ℝ) * (∑ j, |v j + M * k.1 j| + ∑ j, |v' j + M * k.2 j|) = Y at h_ne_zero_hyp_1302
  have h_mem_hyp_2608 : 0 ≤ Y := by
    rw [← hY]
    exact mul_nonneg prop_fld_1538 (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have h_step_hyp_41574 : Y ≤ M * (2 * g + M * (S1 + CoreArithmeticNs2740)) := by
    rw [← hY]
    exact mul_le_mul_of_nonneg_left (by linarith) prop_fld_1538
  have polynomial_rings_lt_lem_106 : 1 ≤ 8 * ((d : ℝ) + 1) * K := by nlinarith
  have deriv_coeff_nat_deg_le_lem_6 := polynomial_rings_le_lem_1748 h_mem_hyp_2608 polynomial_rings_lt_lem_106 d
  have matrix_linear_eq_lem_5150 : d * Y / (8 * ((d : ℝ) + 1) * K) ≤ M + L * (S1 + CoreArithmeticNs2740) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have e : (M + L * (S1 + CoreArithmeticNs2740) / 2) * (8 * ((d : ℝ) + 1) * K) =
        8 * (d + 1) * K * M + (d + 1) * (S1 + CoreArithmeticNs2740) * (L * (4 * K)) := by ring
    rw [e, hLK]
    have t0 := mul_le_mul_of_nonneg_right h_step_hyp_21130 core_arithmetic_exists_lem_828
    have t1 : (g : ℝ) * d ≤ 4 * (d + 1) * K := by linarith
    have t2 := mul_le_mul_of_nonneg_right t1 prop_fld_1538
    have matrix_linear_le_lem_2088 := mul_le_mul_of_nonneg_left h_step_hyp_41574 core_arithmetic_exists_lem_828
    have matrix_linear_lt_lem_352 := mul_nonneg (sq_nonneg (M : ℝ)) (add_nonneg hS1 hS2)
    linarith
  have hFa : ‖F (fun i => v i + M * k.1 i) (fun i => v' i + M * k.2 i)‖ ≤
      B * (8 * ((d : ℝ) + 1) * K) ^ d * Real.exp (d * Y / (8 * ((d : ℝ) + 1) * K)) := by
    rw [mul_assoc]
    exact h_ne_zero_hyp_1302.trans (mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 hB)
  have key : d * Y / (8 * ((d : ℝ) + 1) * K) + -(Real.pi * matrixMatrixDef_162 τ fun i => v i + M * k.1 i) +
      -(Real.pi * matrixMatrixDef_162 τ fun i => v' i + M * k.2 i) ≤
      M + -(Real.pi * matrixMatrixDef_162 τ v) + -(Real.pi * matrixMatrixDef_162 τ v') + -(2 * L * (S1 + CoreArithmeticNs2740)) := by
    have h_finrank_le_hyp_28 : 0 ≤ L * (S1 + CoreArithmeticNs2740) := mul_nonneg h_le_hyp_4022 (add_nonneg hS1 hS2)
    have f1 := mul_le_mul_of_nonneg_left hg1 Real.pi_pos.le
    have f2 := mul_le_mul_of_nonneg_left hg2 Real.pi_pos.le
    have linear_recurrence_eq_lem_228 := mul_nonneg (by linarith [Real.pi_gt_three] : (0 : ℝ) ≤ Real.pi - 3) h_finrank_le_hyp_28
    linarith
  have h_step_hyp_42998 : 0 ≤ B * (8 * ((d : ℝ) + 1) * K) ^ d := mul_nonneg hB (by positivity)
  calc _ ≤ B * (8 * ((d : ℝ) + 1) * K) ^ d * Real.exp (d * Y / (8 * ((d : ℝ) + 1) * K)) *
        Real.exp (-(Real.pi * matrixMatrixDef_162 τ fun i => v i + M * k.1 i)) *
        Real.exp (-(Real.pi * matrixMatrixDef_162 τ fun i => v' i + M * k.2 i)) := by gcongr
    _ = B * (8 * ((d : ℝ) + 1) * K) ^ d * Real.exp (d * Y / (8 * ((d : ℝ) + 1) * K) +
        -(Real.pi * matrixMatrixDef_162 τ fun i => v i + M * k.1 i) + -(Real.pi * matrixMatrixDef_162 τ fun i => v' i + M * k.2 i)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ B * (8 * ((d : ℝ) + 1) * K) ^ d *
        Real.exp (M + -(Real.pi * matrixMatrixDef_162 τ v) + -(Real.pi * matrixMatrixDef_162 τ v') + -(2 * L * (S1 + CoreArithmeticNs2740))) := by
        gcongr
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring

end CombinatoricsGraphNs256

open CombinatoricsGraphNs256 in
theorem combinatorics_graph_eq_lem_4022 : CombinatoricsGraphNs256 := by
  intro g d M τ F B v v' hτ hM core_arithmetic_eq_lem_15176 hv' hF
  obtain ⟨-, hA, haM, hM1⟩ := combinatorics_graph_le_lem_1630 hM
  have hK : (0 : ℝ) < (g + 1)! := by exact_mod_cast Nat.factorial_pos (g + 1)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hB : 0 ≤ B := by
    have h := hF 0 0
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, add_zero, mul_zero, one_pow, mul_one] at h
    exact (norm_nonneg _).trans h
  have h_abs_hyp_36 := exp_norm_le_of_matrix_lem_32 hτ hM core_arithmetic_eq_lem_15176 hv' hF hB
  have hθ : 0 ≤ ‖matrixDef_738 τ 0 v * matrixDef_738 τ 0 v'‖ := norm_nonneg _
  generalize ((g + 1)! : ℝ) = K at *
  generalize hL : (M : ℝ) ^ 2 / (4 * K) = L at h_abs_hyp_36
  generalize ‖matrixDef_738 τ 0 v * matrixDef_738 τ 0 v'‖ = θ at *
  have h_ne_zero_hyp_1758 : ((d : ℝ) + 4 * g + 2) * M ≤ L := by
    rw [← hL, le_div_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right hA (by linarith : (0 : ℝ) ≤ M)
    rw [sq]
    linarith
  have val_fld_5668 : 1 ≤ L := by nlinarith
  set C := B * (8 * ((d : ℝ) + 1) * K) ^ d * Real.exp M * θ with hC
  have val_fld_5594 : 0 ≤ C := by positivity
  have hs := exp_card_abs_le_lem_4 (0 : Fin g → ℝ)
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at hs
  have hw := Summable.mul_of_nonneg hs.1 hs.1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have h_sum_hyp_88 : ∑' k : (Fin g → ℤ) × (Fin g → ℤ), Real.exp (-∑ i, |(k.1 i : ℝ)|) * Real.exp (-∑ i, |(k.2 i : ℝ)|) ≤
      4 ^ g * 4 ^ g := by
    rw [← hs.1.tsum_mul_tsum hs.1 hw]
    exact mul_le_mul hs.2 hs.2 (tsum_nonneg fun _ => (Real.exp_pos _).le) (by positivity)
  have matrix_linear_eq_lem_5150 : ∀ k : (Fin g → ℤ) × (Fin g → ℤ), Real.exp (-∑ i, |(k.1 i : ℝ)|) * Real.exp (-∑ i, |(k.2 i : ℝ)|) =
      Real.exp (-(∑ i, |(k.1 i : ℝ)| + ∑ i, |(k.2 i : ℝ)|)) := fun k => by rw [← Real.exp_add]; ring_nf
  have h_step_hyp_19100 : ∀ k, ‖matrixDef_88 M τ F v v' k‖ ≤
      C * (Real.exp (-∑ i, |(k.1 i : ℝ)|) * Real.exp (-∑ i, |(k.2 i : ℝ)|)) := fun k => by
    refine (h_abs_hyp_36 k).trans ?_
    rw [matrix_linear_eq_lem_5150]
    have hS : 0 ≤ ∑ i, |(k.1 i : ℝ)| + ∑ i, |(k.2 i : ℝ)| :=
      add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    gcongr
    nlinarith
  refine ⟨Summable.of_norm_bounded (hw.mul_left C) h_step_hyp_19100, ?_⟩
  have htail : ∀ k : (Fin g → ℤ) × (Fin g → ℤ), ‖if k = 0 then 0 else matrixDef_88 M τ F v v' k‖ ≤
      C * Real.exp (-L) * (Real.exp (-∑ i, |(k.1 i : ℝ)|) * Real.exp (-∑ i, |(k.2 i : ℝ)|)) := fun k => by
    split_ifs with hk
    · rw [norm_zero]; positivity
    · refine (h_abs_hyp_36 k).trans ?_
      rw [matrix_linear_eq_lem_5150, mul_assoc C, ← Real.exp_add]
      have hS1 : 0 ≤ ∑ i, |(k.1 i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have hS2 : 0 ≤ ∑ i, |(k.2 i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have hS : 1 ≤ ∑ i, |(k.1 i : ℝ)| + ∑ i, |(k.2 i : ℝ)| := by
        by_cases h1 : k.1 = 0
        · have h2 : k.2 ≠ 0 := fun h2 => hk (Prod.ext h1 h2)
          linarith [abs_sum_le_lem_22 h2]
        · linarith [abs_sum_le_lem_22 h1]
      gcongr
      nlinarith
  refine (tsum_of_norm_bounded ((hw.mul_left (C * Real.exp (-L))).hasSum) htail).trans ?_
  rw [tsum_mul_left]
  have e1 : (8 * ((d : ℝ) + 1) * K) ^ d ≤ Real.exp (d * M) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (haM.trans (by linarith [Real.add_one_le_exp (M : ℝ)])) d
  have matrix_linear_eq_lem_662 : (4 : ℝ) ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp 1
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have e2 : (4 : ℝ) ^ g * 4 ^ g ≤ Real.exp (4 * g) := by
    have h : (4 : ℝ) ^ g ≤ Real.exp (g * 2) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) matrix_linear_eq_lem_662 g
    calc (4 : ℝ) ^ g * 4 ^ g ≤ Real.exp (g * 2) * Real.exp (g * 2) := mul_le_mul h h (by positivity) (by positivity)
      _ = Real.exp (4 * g) := by rw [← Real.exp_add]; ring_nf
  have matrix_linear_eq_lem_9940 : Real.exp (d * M) * Real.exp M * Real.exp (-L) * Real.exp (4 * g) ≤ Real.exp (-M) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  calc C * Real.exp (-L) * ∑' k : (Fin g → ℤ) × (Fin g → ℤ),
        Real.exp (-∑ i, |(k.1 i : ℝ)|) * Real.exp (-∑ i, |(k.2 i : ℝ)|)
      ≤ C * Real.exp (-L) * (4 ^ g * 4 ^ g) := by gcongr
    _ ≤ B * θ * (Real.exp (d * M) * Real.exp M * Real.exp (-L) * Real.exp (4 * g)) := by
        rw [hC]
        have h_le_hyp_12466 : 0 ≤ B * θ := mul_nonneg hB hθ
        have := mul_le_mul e1 e2 (by positivity) (by positivity)
        calc B * (8 * ((d : ℝ) + 1) * K) ^ d * Real.exp M * θ * Real.exp (-L) * (4 ^ g * 4 ^ g)
            = B * θ * (Real.exp M * Real.exp (-L)) * ((8 * ((d : ℝ) + 1) * K) ^ d * (4 ^ g * 4 ^ g)) := by ring
          _ ≤ B * θ * (Real.exp M * Real.exp (-L)) * (Real.exp (d * M) * Real.exp (4 * g)) := by gcongr
          _ = _ := by ring
    _ ≤ B * θ * Real.exp (-M) := by gcongr
    _ = B * Real.exp (-M) * θ := by ring

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs312
