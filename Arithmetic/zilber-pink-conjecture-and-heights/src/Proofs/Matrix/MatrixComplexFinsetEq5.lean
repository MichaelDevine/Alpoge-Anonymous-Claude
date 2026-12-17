module
public import Proofs.Matrix.MatrixComplexContinuous2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private theorem complex_of_matrix_lem_22 (U : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℝ) :
    (fun j => ((U.map ((↑) : ℤ → ℝ) *ᵥ u) j : ℂ)) = U.map ((↑) : ℤ → ℂ) *ᵥ fun j => (u j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private theorem eq_of_matrix_lem_627 {U V : Matrix (Fin g) (Fin g) ℤ} (h : U * V = 1) (R : Type*) [Ring R] :
    U.map ((↑) : ℤ → R) * V.map ((↑) : ℤ → R) = 1 := by
  have := congrArg (fun M => M.map (Int.castRingHom R)) h
  simp only [Matrix.map_mul] at this
  simpa using this

private theorem complex_of_matrix_lem_4 {U V : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (u : Fin g → ℝ) :
    aux_sym_8395 ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) z u =
      aux_sym_8395 τ ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) (U.map ((↑) : ℤ → ℝ) *ᵥ u) := by
  have hV := eq_of_matrix_lem_627 hVU ℂ
  simp only [aux_sym_8395, complex_of_matrix_lem_22]
  set w : Fin g → ℂ := fun j => (u j : ℂ)
  have hq : w ⬝ᵥ ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) *ᵥ w =
      (U.map ((↑) : ℤ → ℂ) *ᵥ w) ⬝ᵥ τ *ᵥ (U.map ((↑) : ℤ → ℂ) *ᵥ w) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hl : w ⬝ᵥ z = (U.map ((↑) : ℤ → ℂ) *ᵥ w) ⬝ᵥ (V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hV, one_mulVec]
  rw [hq, hl]

private def matrixDef_197 {U V : Matrix (Fin g) (Fin g) ℤ} (hUV : U * V = 1) (hVU : V * U = 1) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := U *ᵥ n
  invFun m := V *ᵥ m
  left_inv n := by simp [mulVec_mulVec, hVU]
  right_inv m := by simp [mulVec_mulVec, hUV]

private theorem of_matrix_lem_68 (U : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) (a : Fin g → ℝ) :
    (fun j => ((U *ᵥ n) j : ℝ) + (U.map ((↑) : ℤ → ℝ) *ᵥ a) j) =
      U.map ((↑) : ℤ → ℝ) *ᵥ fun j => (n j : ℝ) + a j := by
  funext j
  simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

theorem complex_of_matrix_lem_60 {U V : Matrix (Fin g) (Fin g) ℤ} (hUV : U * V = 1) (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (a : Fin g → ℝ) (z : Fin g → ℂ) :
    matrixComplexMultisetDef_5 0 ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) a z =
      matrixComplexMultisetDef_5 0 τ (U.map ((↑) : ℤ → ℝ) *ᵥ a) ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) := by
  simp only [matrixComplexMultisetDef_5]
  conv_rhs => rw [← (matrixDef_197 hUV hVU).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [matrixDef_197, Equiv.coe_fn_mk, auxDef_3497, Multiset.map_zero, Multiset.prod_zero, one_mul]
  rw [of_matrix_lem_68, complex_of_matrix_lem_4 hVU]

theorem complex_sum_of_matrix_lem_5 {U V : Matrix (Fin g) (Fin g) ℤ} (hUV : U * V = 1) (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (a : Fin g → ℝ) (z : Fin g → ℂ) (j : Fin g) :
    matrixComplexMultisetDef_5 {j} ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) a z =
      ∑ k, (V j k : ℂ) * matrixComplexMultisetDef_5 {k} τ (U.map ((↑) : ℤ → ℝ) *ᵥ a) ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) := by
  have hs : ∀ k ∈ Finset.univ, Summable fun m : Fin g → ℤ => (V j k : ℂ) *
      (auxDef_3497 {k} (fun i => m i + (U.map ((↑) : ℤ → ℝ) *ᵥ a) i) *
        aux_sym_8395 τ ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) fun i => m i + (U.map ((↑) : ℤ → ℝ) *ᵥ a) i) :=
    fun k _ => ((norm_of_matrix_complex_lem_3 {k} hτ _ _).of_norm).mul_left _
  simp only [matrixComplexMultisetDef_5]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  conv_rhs => rw [← (matrixDef_197 hUV hVU).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [matrixDef_197, Equiv.coe_fn_mk]
  rw [of_matrix_lem_68, complex_of_matrix_lem_4 hVU]
  set u : Fin g → ℝ := fun i => (n i : ℝ) + a i
  have hu : u j = ∑ k, (V j k : ℝ) * (U.map ((↑) : ℤ → ℝ) *ᵥ u) k := by
    have h := congrFun (mulVec_mulVec u (V.map ((↑) : ℤ → ℝ)) (U.map ((↑) : ℤ → ℝ))) j
    rw [eq_of_matrix_lem_627 hVU ℝ, one_mulVec] at h
    rw [← h]
    simp [mulVec, dotProduct]
  simp only [auxDef_3497, Multiset.map_singleton, Multiset.prod_singleton, ← mul_assoc, ← Finset.sum_mul]
  rw [hu]
  push_cast
  rfl

end aux_sym_5167.aux_sym_6953
