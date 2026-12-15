module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart3
public import Proofs.CombinatoricsGraph.AbelianHeightsExpNormEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual Matrix Complex
open scoped NNReal

namespace MatrixLinearNs2714

variable {g : ℕ}

abbrev sumProdDef {α : Type} [Zero α] (τ : Matrix (Fin g) (Fin g) α) : Matrix (Fin (g + g)) (Fin (g + g)) α :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ 0 0 τ)

theorem matrix_linear_prop_of_matrix_lem_34 {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef) : (fromBlocks A 0 0 A).PosDef := by
  rw [posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨IsHermitian.fromBlocks hA.1 (by simp) hA.1, fun x hx => ?_⟩
  have hnn : ∀ y, 0 ≤ y ⬝ᵥ (A *ᵥ y) := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · simpa using (hA.2 hy).le
  have hx' : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := (Sum.elim_comp_inl_inr x).symm
  rw [hx', fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero, zero_add, star_trivial, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim]
  by_cases h1 : x ∘ Sum.inl = 0
  · have h2 : x ∘ Sum.inr ≠ 0 := fun h2 => hx (by
      rw [hx', h1, h2]
      ext i
      cases i <;> rfl)
    have := hA.2 h2
    simp only [star_trivial] at this
    linarith [hnn (x ∘ Sum.inl)]
  · have := hA.2 h1
    simp only [star_trivial] at this
    linarith [hnn (x ∘ Sum.inr)]

theorem matrix_linear_eq_of_matrix_lem_198 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) : Siegel (sumProdDef τ) := by
  refine ⟨?_, ?_⟩
  · show (sumProdDef τ)ᵀ = sumProdDef τ
    rw [transpose_reindex, fromBlocks_transpose, hτ.1.eq, transpose_zero]
  · have mvpoly_poly_coeff_eq_lem_106 : (sumProdDef τ).map Complex.im = sumProdDef (τ.map Complex.im) := by
      ext i j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [Matrix.map_apply, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Complex.zero_im]
    rw [mvpoly_poly_coeff_eq_lem_106]
    exact (matrix_linear_prop_of_matrix_lem_34 hτ.2).submatrix finSumFinEquiv.symm.injective

theorem matrix_linear_eq_of_matrix_lem_1100 (τ : Matrix (Fin g) (Fin g) ℂ) (z₁ z₂ : Fin g → ℂ) (u₁ tensorLiouvilleDef_56 : Fin g → ℝ) :
    matrixDef_738 (sumProdDef τ) (Fin.append z₁ z₂) (Fin.append u₁ tensorLiouvilleDef_56) = matrixDef_738 τ z₁ u₁ * matrixDef_738 τ z₂ tensorLiouvilleDef_56 := by
  simp only [matrixDef_738, ← Complex.exp_add]
  congr 1
  simp only [dotProduct, mulVec, Fin.sum_univ_add, Fin.append_left, Fin.append_right, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  ring

theorem matrix_linear_eq_of_matrix_lem_1318 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (M : ℕ) (z₁ z₂ : Fin g → ℂ)
    (c : CoreArithmeticNs3768 (g + g) M) :
    matrixDef_362 M (sumProdDef τ) (Fin.append z₁ z₂) c =
      matrixDef_362 M τ z₁ (c.1 ∘ Fin.castAdd g, c.2 ∘ Fin.castAdd g) *
        matrixDef_362 M τ z₂ (c.1 ∘ Fin.natAdd g, c.2 ∘ Fin.natAdd g) := by
  simp only [combinatorics_graph_eq_of_matrix_lem_98, matrixDef_900, matrixSumMatrixDef_30]
  rw [tsum_mul_tsum_of_summable_norm (norm_eq_of_matrix_lem_6 0 hτ _ _) (norm_eq_of_matrix_lem_6 0 hτ _ _),
    ← (Fin.appendEquiv g g).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [matrixDef_272, Multiset.map_zero, Multiset.prod_zero, one_mul]
  rw [← matrix_linear_eq_of_matrix_lem_1100]
  congr 1 <;> funext j <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right, Function.comp_apply]

theorem matrix_linear_eq_of_matrix_lem_228 (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin (g + g) ⊕ Fin (g + g) → ℚ) :
    convex_measure_exists_lem_240 (sumProdDef τ) q = Fin.append (convex_measure_exists_lem_240 τ (Sum.elim (fun j => q (.inl (Fin.castAdd g j)))
            fun j => q (.inr (Fin.castAdd g j))))
      (convex_measure_exists_lem_240 τ (Sum.elim (fun j => q (.inl (Fin.natAdd g j))) fun j => q (.inr (Fin.natAdd g j)))) := by
  funext i
  simp only [convex_measure_exists_lem_240, fromCols_mulVec, one_mulVec, Pi.add_apply]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, mulVec,
      dotProduct, Fin.sum_univ_add, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]

end MatrixLinearNs2714

open MatrixLinearNs2714 in
public theorem matrix_linear_eq_lem_4222 : IsCoreArithmeticEqPred2022 := by
  intro _ inst g τ hτ
  refine ⟨matrix_linear_eq_of_matrix_lem_198 hτ.1, fun M q hM => ?_⟩
  obtain ⟨y₁, κ₁, h₁⟩ := hτ.2 M (Sum.elim (fun j => q (.inl (Fin.castAdd g j))) fun j => q (.inr (Fin.castAdd g j))) hM
  obtain ⟨y₂, κ₂, h₂⟩ := hτ.2 M (Sum.elim (fun j => q (.inl (Fin.natAdd g j))) fun j => q (.inr (Fin.natAdd g j))) hM
  refine ⟨fun c => y₁ (c.1 ∘ Fin.castAdd g, c.2 ∘ Fin.castAdd g) * y₂ (c.1 ∘ Fin.natAdd g, c.2 ∘ Fin.natAdd g),
    κ₁ * κ₂, ?_⟩
  funext c
  rw [matrix_linear_eq_of_matrix_lem_228, matrix_linear_eq_of_matrix_lem_1318 hτ.1]
  have e₁ := congrFun h₁ (c.1 ∘ Fin.castAdd g, c.2 ∘ Fin.castAdd g)
  have e₂ := congrFun h₂ (c.1 ∘ Fin.natAdd g, c.2 ∘ Fin.natAdd g)
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at e₁ e₂ ⊢
  rw [e₁, e₂, map_mul]
  ring

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
