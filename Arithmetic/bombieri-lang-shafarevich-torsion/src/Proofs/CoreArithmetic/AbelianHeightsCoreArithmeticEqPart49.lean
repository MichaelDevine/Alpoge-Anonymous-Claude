module
public import Proofs.PolynomialRings.AbelianHeightsMatrixSumMatrixPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

private lemma core_arithmetic_eq_of_matrix_lem_358 {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (hB : B.IsSymm) (n : Fin g → ℤ) :
    Even (n ⬝ᵥ B *ᵥ n - n ⬝ᵥ fun j => B j j) := by
  set L : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => if j < i then B i j else 0
  have h_exists_hyp_268 : B = L + Lᵀ + diagonal (fun j => B j j) := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [L, h, not_lt.mpr h.le, h.ne, hB.apply]
    · simp [L]
    · simp [L, h, not_lt.mpr h.le, h.ne']
  have hT : n ⬝ᵥ Lᵀ *ᵥ n = n ⬝ᵥ L *ᵥ n := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hsplit : n ⬝ᵥ B *ᵥ n =
      2 * (n ⬝ᵥ L *ᵥ n) + n ⬝ᵥ diagonal (fun j => B j j) *ᵥ n := by
    conv_lhs => rw [h_exists_hyp_268]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hT]
    ring
  have hD : n ⬝ᵥ diagonal (fun j => B j j) *ᵥ n - (n ⬝ᵥ fun j => B j j) =
      ∑ i, B i i * (n i * (n i - 1)) := by
    rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]
    ring
  rw [hsplit, add_sub_assoc, hD]
  refine (even_two_mul _).add (even_iff_two_dvd.mpr (Finset.dvd_sum fun i _ => ?_))
  exact Dvd.dvd.mul_left (even_iff_two_dvd.mp (Int.even_mul_pred_self (n i))) _

private lemma core_arithmetic_eq_of_matrix_lem_258 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ)
    (hA : Aᵀ = A) (v w : Fin g → ℂ) : v ⬝ᵥ A *ᵥ w = w ⬝ᵥ A *ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

theorem core_arithmetic_eq_lem_18104 : IsMatrixEqPred30 := by
  intro g τ _ B hB α β
  unfold matrixSumMatrixDef_32
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨m, hm⟩ := core_arithmetic_eq_of_matrix_lem_358 B hB n
  refine ⟨m, ?_⟩
  set u : Fin g → ℂ := fun j => (n j : ℂ) + α j
  set MatrixLinearNs2072 : Matrix (Fin g) (Fin g) ℂ := B.map (Int.cast : ℤ → ℂ)
  set core_arithmetic_le_lem_4224 : Fin g → ℂ := fun j => (n j : ℂ)
  set ac : Fin g → ℂ := fun j => (α j : ℂ)
  set supp_coeff_eq_lem_16 : Fin g → ℂ := fun j => (B j j : ℂ)
  have hsymm : MatrixLinearNs2072ᵀ = MatrixLinearNs2072 := by
    ext i j
    simp [MatrixLinearNs2072, hB.apply i j]
  have huv : u = core_arithmetic_le_lem_4224 + ac := rfl
  have h1 : u ⬝ᵥ (τ + MatrixLinearNs2072) *ᵥ u = u ⬝ᵥ τ *ᵥ u +
      (core_arithmetic_le_lem_4224 ⬝ᵥ MatrixLinearNs2072 *ᵥ core_arithmetic_le_lem_4224 + 2 * (core_arithmetic_le_lem_4224 ⬝ᵥ MatrixLinearNs2072 *ᵥ ac) + ac ⬝ᵥ MatrixLinearNs2072 *ᵥ ac) := by
    rw [add_mulVec, dotProduct_add]
    congr 1
    rw [huv, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      core_arithmetic_eq_of_matrix_lem_258 MatrixLinearNs2072 hsymm ac core_arithmetic_le_lem_4224]
    ring
  have abelianHeightsDef_556 :
      (fun j => ((β + B.map (Int.cast : ℤ → ℝ) *ᵥ α + fun j => (B j j : ℝ) / 2) j : ℂ)) =
        (fun j => (β j : ℂ)) + MatrixLinearNs2072 *ᵥ ac + (1 / 2 : ℂ) • supp_coeff_eq_lem_16 := by
    ext j
    simp [MatrixLinearNs2072, ac, supp_coeff_eq_lem_16, mulVec, dotProduct]
    ring
  have h2 : u ⬝ᵥ (fun j => ((β + B.map (Int.cast : ℤ → ℝ) *ᵥ α +
      fun j => (B j j : ℝ) / 2) j : ℂ)) = u ⬝ᵥ (fun j => (β j : ℂ)) +
      (core_arithmetic_le_lem_4224 ⬝ᵥ MatrixLinearNs2072 *ᵥ ac + ac ⬝ᵥ MatrixLinearNs2072 *ᵥ ac) + (core_arithmetic_le_lem_4224 ⬝ᵥ supp_coeff_eq_lem_16 + ac ⬝ᵥ supp_coeff_eq_lem_16) / 2 := by
    rw [abelianHeightsDef_556, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, huv]
    simp only [add_dotProduct]
    ring
  have h3 : (((α ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ α : ℝ)) : ℂ) = ac ⬝ᵥ MatrixLinearNs2072 *ᵥ ac := by
    simp [MatrixLinearNs2072, ac, mulVec, dotProduct]
  have h4 : (((α ⬝ᵥ fun j => (B j j : ℝ) : ℝ)) : ℂ) = ac ⬝ᵥ supp_coeff_eq_lem_16 := by
    simp [ac, supp_coeff_eq_lem_16, dotProduct]
  have h5 : core_arithmetic_le_lem_4224 ⬝ᵥ MatrixLinearNs2072 *ᵥ core_arithmetic_le_lem_4224 - core_arithmetic_le_lem_4224 ⬝ᵥ supp_coeff_eq_lem_16 = 2 * (m : ℂ) := by
    have := congrArg (Int.cast : ℤ → ℂ) hm
    push_cast [dotProduct, mulVec] at this
    simp only [MatrixLinearNs2072, core_arithmetic_le_lem_4224, supp_coeff_eq_lem_16, dotProduct, mulVec, Matrix.map_apply]
    rw [this]
    ring
  linear_combination (Real.pi * I) * h1 - (2 * Real.pi * I) * h2 + (Real.pi * I) * h3 +
    (Real.pi * I) * h4 + (Real.pi * I) * h5

end Arithmetic2.AbelianHeights
