module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixMatrix178
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticSum
public import Proofs.CoreArithmetic.AbelianHeightsMatrix842
public import Proofs.CombinatoricsGraph.AbelianHeightsExpNormEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem combinatorics_graph_prop_of_sum_lem_60 {f : (Fin (g + 1) → ℤ) → ℂ} (hf : Summable f) :
    ∑' n, f n = ∑' n' : Fin g → ℤ, ∑' m : ℤ, f (Fin.cons m n') := by
  let e : (Fin g → ℤ) × ℤ ≃ (Fin (g + 1) → ℤ) := (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => ℤ)
  rw [← e.tsum_eq]
  exact (e.summable_iff.mpr hf).tsum_prod

private theorem combinatorics_graph_prop_of_matrix_sum_lem_6 (M : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (x : Fin (g + 1) → ℂ) :
    x ⬝ᵥ M *ᵥ x = x 0 * M 0 0 * x 0 + x 0 * ∑ k : Fin g, M 0 k.succ * x k.succ +
      ∑ k : Fin g, x k.succ * M k.succ 0 * x 0 + ∑ k : Fin g, x k.succ * ∑ l : Fin g, M k.succ l.succ * x l.succ := by
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, mul_add, Finset.sum_add_distrib, mul_assoc]
  ring

private theorem combinatorics_graph_prop_of_sum_lem_14 (x z : Fin (g + 1) → ℂ) :
    x ⬝ᵥ z = x 0 * z 0 + ∑ k : Fin g, x k.succ * z k.succ := by
  simp only [dotProduct, Fin.sum_univ_succ]

private theorem combinatorics_graph_prop_of_matrix_sum_lem_2 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ.IsSymm)
    (x : Fin (g + 1) → ℂ) :
    x ⬝ᵥ τ *ᵥ x = τ 0 0 * x 0 ^ 2 + 2 * x 0 * ∑ k : Fin g, τ 0 k.succ * x k.succ +
      ∑ k : Fin g, x k.succ * ∑ l : Fin g, τ k.succ l.succ * x l.succ := by
  have h : ∑ k : Fin g, x k.succ * τ k.succ 0 * x 0 = x 0 * ∑ k : Fin g, τ 0 k.succ * x k.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hτ.apply 0 k.succ]; ring
  rw [combinatorics_graph_prop_of_matrix_sum_lem_6, h]
  ring

private theorem sum_prop_of_matrix_lem_6 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ.IsSymm)
    (x : Fin (g + 1) → ℂ) :
    x ⬝ᵥ matrixDetAbsDef τ *ᵥ x = -x 0 ^ 2 / τ 0 0 + 2 * x 0 * (∑ k : Fin g, τ 0 k.succ * x k.succ) / τ 0 0 +
      ∑ k : Fin g, x k.succ * ∑ l : Fin g, τ k.succ l.succ * x l.succ -
        (∑ k : Fin g, τ 0 k.succ * x k.succ) ^ 2 / τ 0 0 := by
  rw [combinatorics_graph_prop_of_matrix_sum_lem_6]
  simp only [matrixDetAbsDef, of_apply, ↓reduceIte, Fin.succ_ne_zero]
  have h1 : ∑ k : Fin g, τ 0 k.succ / τ 0 0 * x k.succ = (∑ k : Fin g, τ 0 k.succ * x k.succ) / τ 0 0 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ k : Fin g, x k.succ * (τ k.succ 0 / τ 0 0) * x 0 =
      x 0 * (∑ k : Fin g, τ 0 k.succ * x k.succ) / τ 0 0 := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [hτ.apply 0 k.succ]; ring
  have h3 : ∑ k : Fin g, x k.succ * ∑ l : Fin g, (τ k.succ l.succ - τ k.succ 0 * τ 0 l.succ / τ 0 0) * x l.succ =
      ∑ k : Fin g, x k.succ * ∑ l : Fin g, τ k.succ l.succ * x l.succ -
        (∑ k : Fin g, τ 0 k.succ * x k.succ) ^ 2 / τ 0 0 := by
    rw [sq, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hτ.apply 0 k.succ]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1, h2, h3]
  ring

private theorem sum_prop_of_matrix_lem_12 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (a β : Fin (g + 1) → ℝ)
    (ζ x : Fin (g + 1) → ℂ) :
    x ⬝ᵥ (fun j => matrixMatrixDef_308 τ ζ j + Function.update β 0 (a 0) j) =
      x 0 * (ζ 0 / τ 0 0 + a 0) + ∑ k : Fin g, x k.succ * (ζ k.succ + β k.succ) -
        ζ 0 * (∑ k : Fin g, τ 0 k.succ * x k.succ) / τ 0 0 := by
  rw [combinatorics_graph_prop_of_sum_lem_14]
  simp only [matrixMatrixDef_308, ↓reduceIte, Fin.succ_ne_zero, Function.update_self, ne_eq, not_false_eq_true,
    Function.update_of_ne]
  have h : ∑ k : Fin g, x k.succ * (ζ k.succ - ζ 0 * τ 0 k.succ / τ 0 0 + β k.succ) =
      ∑ k : Fin g, x k.succ * (ζ k.succ + β k.succ) - ζ 0 * (∑ k : Fin g, τ 0 k.succ * x k.succ) / τ 0 0 := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  ring

theorem combinatorics_graph_eq_of_matrix_lem_116 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel τ)
    (a β : Fin (g + 1) → ℝ) (ζ : Fin (g + 1) → ℂ) :
    matrixSumMatrixDef_30 0 τ a (fun j => ζ j + β j) =
      matrixDef_376 τ * cexp (-Real.pi * I * ζ 0 ^ 2 / τ 0 0) * cexp (2 * Real.pi * I * a 0 * β 0) *
        matrixSumMatrixDef_30 0 (matrixDetAbsDef τ) (Function.update a 0 (-β 0))
          (fun j => matrixMatrixDef_308 τ ζ j + Function.update β 0 (a 0) j) := by
  have ht : 0 < (τ 0 0).im := by simpa using hτ.2.diag_pos (i := 0)
  have matrix_linear_exists_lem_1318 : τ 0 0 ≠ 0 := fun h => by simp [h] at ht
  have hτ' : Siegel (matrixDetAbsDef τ) := by
    rw [← core_arithmetic_eq_of_matrix_lem_882 matrix_linear_exists_lem_1318]
    exact matrix_linear_prop_of_matrix_lem_216 matrix_det_mem_lem_12 hτ
  have hL := (norm_eq_of_matrix_lem_6 0 hτ a fun j => ζ j + β j).of_norm
  have hR := (norm_eq_of_matrix_lem_6 0 hτ' (Function.update a 0 (-β 0))
    fun j => matrixMatrixDef_308 τ ζ j + Function.update β 0 (a 0) j).of_norm
  unfold matrixSumMatrixDef_30
  simp only [matrixDef_272, Multiset.map_zero, Multiset.prod_zero, one_mul] at hL hR ⊢
  rw [combinatorics_graph_prop_of_sum_lem_60 hL, combinatorics_graph_prop_of_sum_lem_60 hR, ← tsum_mul_left]
  refine tsum_congr fun n' => ?_
  obtain ⟨S, hS⟩ : ∃ S, ∑ k : Fin g, τ 0 k.succ * ((n' k : ℂ) + a k.succ) = S := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, ∑ k : Fin g, ((n' k : ℂ) + a k.succ) *
      ∑ l : Fin g, τ k.succ l.succ * ((n' l : ℂ) + a l.succ) = Q := ⟨_, rfl⟩
  obtain ⟨L, hL'⟩ : ∃ L, ∑ k : Fin g, ((n' k : ℂ) + a k.succ) * (ζ k.succ + β k.succ) = L := ⟨_, rfl⟩
  have hA : ∀ m : ℤ, matrixDef_738 τ (fun j => ζ j + β j)
      (fun j => ((Fin.cons m n' : Fin (g + 1) → ℤ) j : ℝ) + a j) =
      cexp (Real.pi * I * Q + 2 * Real.pi * I * L) * cexp (Real.pi * I * τ 0 0 * ((m : ℂ) + a 0) ^ 2 +
        2 * Real.pi * I * ((m : ℂ) + a 0) * (S + ζ 0 + β 0)) := by
    intro m
    rw [matrixDef_738, ← Complex.exp_add, combinatorics_graph_prop_of_matrix_sum_lem_2 hτ.1, combinatorics_graph_prop_of_sum_lem_14]
    simp only [Fin.cons_zero, Fin.cons_succ, ofReal_add, ofReal_intCast, hS, hQ, hL']
    congr 1
    ring
  have hB : ∀ m : ℤ, cexp (-Real.pi * I * ζ 0 ^ 2 / τ 0 0) * cexp (2 * Real.pi * I * a 0 * β 0) *
      matrixDef_738 (matrixDetAbsDef τ) (fun j => matrixMatrixDef_308 τ ζ j + Function.update β 0 (a 0) j)
        (fun j => ((Fin.cons m n' : Fin (g + 1) → ℤ) j : ℝ) + Function.update a 0 (-β 0) j) =
      cexp (Real.pi * I * Q + 2 * Real.pi * I * L) *
        cexp (-Real.pi * I * ((m : ℂ) - (S + ζ 0 + β 0)) ^ 2 / τ 0 0 + 2 * Real.pi * I * m * a 0) := by
    intro m
    rw [matrixDef_738, sum_prop_of_matrix_lem_6 hτ.1, sum_prop_of_matrix_lem_12]
    simp only [Fin.cons_zero, Fin.cons_succ, ofReal_add, ofReal_intCast, ofReal_neg, Function.update_self, ne_eq,
      Fin.succ_ne_zero, not_false_eq_true, Function.update_of_ne, hS, hQ, hL', ← Complex.exp_add]
    congr 1
    ring
  rw [tsum_congr hA, tsum_mul_left, core_arithmetic_prop_of_sum_lem_112 ht (a 0)]
  simp only [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [matrixDef_376]
  linear_combination (-I * τ 0 0) ^ (-(1 / 2 : ℂ)) * (hB m).symm

end Arithmetic2.AbelianHeights
