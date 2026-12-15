import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ConvexMeasureNs1494
import Proofs.CombinatoricsGraph.MatrixLinearNs2372MatrixMatrix204Part2
import Proofs.CoreArithmetic.MatrixLinearNs2372SumEq958

set_option autoImplicit false
namespace MatrixLinearNs2372

open Matrix

private lemma matrix_linear_eq_of_matrix_lem_526 {κ : Type} [Fintype κ] [DecidableEq κ]
    (Q X : Matrix κ κ ℝ) (hQ : Q.IsSymm) (i j : κ) :
    (kroneckerMap (· * ·) Q Q⁻¹ *ᵥ fun p : κ × κ => X p.1 p.2) (i, j) = (Q⁻¹ * Xᵀ * Q) j i := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, mul_apply, transpose_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : Q k i = Q i k := by simpa using congrFun (congrFun hQ i) k
  rw [h]
  ring

private lemma matrix_linear_eq_of_matrix_lem_376 {κ : Type} [Fintype κ] [DecidableEq κ]
    (Q X : Matrix κ κ ℝ) (hQ : Q.IsSymm) :
    (fun p : κ × κ => X p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q⁻¹ *ᵥ (fun p : κ × κ => X p.1 p.2) =
      (Xᵀ * Q * X * Q⁻¹).trace := by
  have hinv : (Q⁻¹)ᵀ = Q⁻¹ := by rw [transpose_nonsing_inv, hQ.eq]
  have hlhs : (fun p : κ × κ => X p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q⁻¹ *ᵥ
      (fun p : κ × κ => X p.1 p.2) = (X * (Q⁻¹ * Xᵀ * Q)).trace := by
    simp only [dotProduct, Fintype.sum_prod_type, matrix_linear_eq_of_matrix_lem_526 Q X hQ, trace, diag,
      mul_apply (M := X)]
  rw [hlhs, ← trace_transpose (Xᵀ * Q * X * Q⁻¹), trace_mul_comm]
  simp only [transpose_mul, transpose_transpose, hinv, hQ.eq, Matrix.mul_assoc]

theorem matrix_linear_eq_lem_5724 : SubmoduleMatrixCardStruct8 := by
  intro κ _ _ c hc R₀ hR hκ hcR
  obtain ⟨c', mvpoly_poly_eq_lem_1986, hc', hS1⟩ := tensor_liouville_eq_lem_382 κ c hc R₀ hR hκ hcR
  set c₀ := min c c'
  have hc₀ : 0 < c₀ := lt_min hc hc'
  have matrix_linear_eq_lem_4104 : c₀⁻¹ ≤ CoreArithmeticNs1418.E 1 R₀ := CoreArithmeticNs1418.abs_le_lem_1526 (CoreArithmeticNs1418.core_arithmetic_le_lem_154 1 hcR) mvpoly_poly_eq_lem_1986
  obtain ⟨C₂, polynomial_rings_eq_lem_4406, hS2⟩ := combinatorics_graph_eq_lem_832 (κ × κ) (c₀ ^ 2) (by positivity) _ (hR.E 2) (CoreArithmeticNs1418.up (CoreArithmeticNs1418.card_abs_le_lem_130 hR hκ))
    (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 1) hR (by repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at polynomial_rings_eq_lem_4406
  refine ⟨Real.sqrt C₂ / c₀, CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 4) hR (by have := CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (k := 4) matrix_linear_eq_lem_4104; have := CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (k := 4) polynomial_rings_eq_lem_4406; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14), ?_⟩
  clear matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 hcR hκ hR
  intro Q χ ν 𝒜 hW hν matrix_linear_mem_lem_1702 A hA h_mem_hyp_2074 i j
  have hQ : Q.IsSymm := hW.1
  have hχ : ∀ k, 0 < χ k := hW.2.1
  have h_step_hyp_49882 : ConvexMeasureNs1494 c₀ Q χ := (core_arithmetic_eq_lem_17102 κ κ c Q χ hc hW).1 c₀ hc₀ (min_le_left _ _)
  have h_step_hyp_28590 : ConvexMeasureNs1494 c₀ Q⁻¹ fun k => (χ k)⁻¹ :=
    (core_arithmetic_eq_lem_17102 κ κ c' Q⁻¹ _ hc' (hS1 Q χ hW).2).1 c₀ hc₀ (min_le_right _ _)
  have hK : ConvexMeasureNs1494 (c₀ ^ 2) (kroneckerMap (· * ·) Q Q⁻¹) fun p : κ × κ => χ p.1 * (χ p.2)⁻¹ :=
    ((core_arithmetic_eq_lem_17102 κ κ c₀ Q χ hc₀ h_step_hyp_49882).2 Q⁻¹ _ h_step_hyp_28590).1
  set T := ν / c₀ ^ 2 with h_step_hyp_60652
  have hT : 0 < T := by positivity
  have h_mem_hyp_3676 : ∀ B ∈ 𝒜, ∀ k l : κ, ν * χ l < c₀ ^ 2 * χ k → B k l = 0 := by
    intro B hB k l artin_galois_exists_lem_838
    by_contra coeff_ne_zero_of_val_lem
    have hs : (1 : ℝ) ≤ (B k l : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ B k l ^ 2 := by
        have := sq_pos_of_ne_zero coeff_ne_zero_of_val_lem
        omega
      exact_mod_cast h1
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := hK.2.2.2 fun p : κ × κ => matrixMatrixDef_80 B p.1 p.2
    rw [matrix_linear_eq_of_matrix_lem_376 Q (matrixMatrixDef_80 B) hQ] at polynomial_rings_le_of_mvpoly_poly_lem_152
    have h_prod_hyp_2 := Finset.single_le_sum
      (f := fun p : κ × κ => χ p.1 * (χ p.2)⁻¹ * matrixMatrixDef_80 B p.1 p.2 ^ 2)
      (fun p _ => mul_nonneg (mul_pos (hχ p.1) (inv_pos.2 (hχ p.2))).le (sq_nonneg _))
      (Finset.mem_univ (k, l))
    have h_eq_hyp_322 : c₀ ^ 2 * (χ k * (χ l)⁻¹ * (B k l : ℝ) ^ 2) ≤ ν := by
      have := mul_le_mul_of_nonneg_left h_prod_hyp_2 (sq_nonneg c₀)
      have ht := matrix_linear_mem_lem_1702 B hB
      simp only [matrixMatrixDef_80, map_apply] at this polynomial_rings_le_of_mvpoly_poly_lem_152 ht
      linarith
    have hl := hχ l
    have h_step_hyp_17680 : c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 ≤ ν * χ l := by
      have h := mul_le_mul_of_nonneg_right h_eq_hyp_322 hl.le
      rwa [show c₀ ^ 2 * (χ k * (χ l)⁻¹ * (B k l : ℝ) ^ 2) * χ l =
        c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 by field_simp] at h
    have : c₀ ^ 2 * χ k ≤ c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 :=
      le_mul_of_one_le_right (by positivity [hχ k]) hs
    linarith
  have witt_subspace_eq_zero_lem_174 : ∀ p : κ × κ, T * (χ p.1 * (χ p.2)⁻¹) < 1 →
      (kroneckerMap (· * ·) Q Q⁻¹ *ᵥ fun p : κ × κ => matrixMatrixDef_80 A p.1 p.2) p = 0 := by
    rintro ⟨k, l⟩ hp
    rw [matrix_linear_eq_of_matrix_lem_526 Q (matrixMatrixDef_80 A) hQ]
    have artin_galois_exists_lem_838 : ν * χ k < c₀ ^ 2 * χ l := by
      have hl := hχ l
      have h := mul_lt_mul_of_pos_right hp (by positivity : (0 : ℝ) < c₀ ^ 2 * χ l)
      rwa [show T * (χ k * (χ l)⁻¹) * (c₀ ^ 2 * χ l) = ν * χ k by
        rw [h_step_hyp_60652]; field_simp, one_mul] at h
    refine Submodule.span_induction (p := fun X _ => X l k = 0) ?_ ?_ ?_ ?_ h_mem_hyp_2074
    · rintro _ ⟨B, hB, rfl⟩
      simp [matrixMatrixDef_80, h_mem_hyp_3676 B hB l k artin_galois_exists_lem_838]
    · simp
    · intro X Y _ _ hX hY
      simp [hX, hY]
    · intro a X _ hX
      simp [hX]
  have hbound := hS2 _ _ (fun p : κ × κ => matrixMatrixDef_80 A p.1 p.2) T ν hK hT
    (by rw [matrix_linear_eq_of_matrix_lem_376 Q (matrixMatrixDef_80 A) hQ]; exact matrix_linear_mem_lem_1702 A hA) witt_subspace_eq_zero_lem_174 (i, j)
  simp only [matrixMatrixDef_80, map_apply] at hbound
  calc |(A i j : ℝ)| ≤ Real.sqrt (C₂ * ν * T) := Real.abs_le_sqrt hbound
    _ = Real.sqrt C₂ / c₀ * ν := by
      rw [show C₂ * ν * T = C₂ * (ν / c₀) ^ 2 by rw [h_step_hyp_60652]; field_simp,
        Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (div_nonneg hν.le hc₀.le)]
      ring

end MatrixLinearNs2372

