module
public import Proofs.CoreArithmetic.CoreArithmeticNs908CoreArithmetic740
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart4
import Proofs.MatrixLinear.PlacedTensorLiouvilleCalculusArithmeticActionPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleBlocksMatrixLinearIff
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqIntegrablePart2
import Proofs.MatrixLinear.AnalyticZeroFreeMatrixLinearIff

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

namespace WittSubspaceNs810

theorem matrix_linear_eq_lem_4118 {ι : Type} [Fintype ι] (X Y : M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (X ⊔ Y) + ConvexMeasureNs826.matrixLinearDef_900 (X ⊓ Y) = ConvexMeasureNs826.matrixLinearDef_900 X + ConvexMeasureNs826.matrixLinearDef_900 Y := by
  have e := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 X Y
  rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920] at e
  exact e

theorem matrix_linear_eq_lem_3502 {MatrixLinearNs1918 k q : ℕ} (x : Fin (2 * MatrixLinearNs1918) → M.W) (i : Fin (2 * MatrixLinearNs1918)) (hi : (i : ℕ) + k < q) :
    arithmeticAction M.W (matrixCoeffDef_6 ((X : K[X]) ^ k) (2 * MatrixLinearNs1918) q) x ⟨(i : ℕ) + k, hi⟩ = x i := by
  rw [matrix_sum_iff_lem_12]
  simp only [matrixCoeffDef_6, ← pow_add, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · rw [if_pos (by omega), one_smul]
  · intro b _ hb
    have : (i : ℕ) + k ≠ k + (b : ℕ) := fun e => hb (Fin.ext (by omega))
    rw [if_neg this, zero_smul]
  · simp

theorem matrix_linear_eq_zero_lem_452 {MatrixLinearNs1918 k q : ℕ} (x : Fin (2 * MatrixLinearNs1918) → M.W) (j : Fin q) (hj : k + 2 * MatrixLinearNs1918 ≤ (j : ℕ)) :
    arithmeticAction M.W (matrixCoeffDef_6 ((X : K[X]) ^ k) (2 * MatrixLinearNs1918) q) x j = 0 := by
  rw [matrix_sum_iff_lem_12]
  simp only [matrixCoeffDef_6, ← pow_add, coeff_X_pow]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (j : ℕ) ≠ k + (i : ℕ) := by have := i.isLt; omega
  rw [if_neg this, zero_smul]

theorem matrix_linear_eq_lem_3214 {MatrixLinearNs1918 k q : ℕ} (h_le_hyp_10258 : k + 2 * MatrixLinearNs1918 ≤ q) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixCoeffDef_6 ((X : K[X]) ^ k) (2 * MatrixLinearNs1918) q) (⊥ : M.Sub (Fin q)) = ⊥ := by
  ext x
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_10, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot, Submodule.mem_bot]
  constructor
  · intro h
    funext i
    have hi : (i : ℕ) + k < q := by have := i.isLt; omega
    rw [← matrix_linear_eq_lem_3502 x i hi, h]
    rfl
  · intro h
    rw [h]
    funext j
    rw [matrix_sum_iff_lem_12]
    simp

theorem matrix_linear_eq_lem_13680 {MatrixLinearNs1918 k q : ℕ} :
    (⊤ : M.Sub (Fin (2 * MatrixLinearNs1918))).map (matrixCoeffDef_6 ((X : K[X]) ^ k) (2 * MatrixLinearNs1918) q) ⊓
      (convexMeasureDef_428 (0 : M.F) q).step ((k + 2 * MatrixLinearNs1918 : ℕ) : ℝ) = ⊥ := by
  ext y
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot, convex_measure_eq_lem_6914,
    AnalyticZeroFree.matrix_linear_iff_lem_478]
  constructor
  · rintro ⟨⟨x, -, rfl⟩, hT⟩
    funext j
    by_cases hj : k + 2 * MatrixLinearNs1918 ≤ (j : ℕ)
    · exact matrix_linear_eq_zero_lem_452 x j hj
    · have hpos : ¬ (((k + 2 * MatrixLinearNs1918 : ℕ) : ℝ) - ((j : ℕ) : ℝ) ≤ 0) := by
        have : ((j : ℕ) : ℝ) < ((k + 2 * MatrixLinearNs1918 : ℕ) : ℝ) := by exact_mod_cast (show (j : ℕ) < k + 2 * MatrixLinearNs1918 by omega)
        linarith
      have h := hT j
      rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, if_neg hpos, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot] at h
      exact congrFun h ()
  · intro h
    subst h
    refine ⟨⟨0, Submodule.zero_mem _, ?_⟩, fun j => ?_⟩
    · funext j
      rw [matrix_sum_iff_lem_12]
      simp
    · exact Submodule.zero_mem _

theorem matrix_linear_eq_lem_4640 {MatrixLinearNs1918 k q : ℕ} {Y : M.Sub (Fin q)}
    (hY : Y ≤ (⊤ : M.Sub (Fin (2 * MatrixLinearNs1918))).map (matrixCoeffDef_6 ((X : K[X]) ^ k) (2 * MatrixLinearNs1918) q)) :
    ConvexMeasureNs826.matrixLinearDef_900 (Y ⊔ (convexMeasureDef_428 (0 : M.F) q).step ((k + 2 * MatrixLinearNs1918 : ℕ) : ℝ)) =
      ConvexMeasureNs826.matrixLinearDef_900 Y + ConvexMeasureNs826.matrixLinearDef_900 ((convexMeasureDef_428 (0 : M.F) q).step ((k + 2 * MatrixLinearNs1918 : ℕ) : ℝ)) := by
  have e := matrix_linear_eq_lem_4118 Y ((convexMeasureDef_428 (0 : M.F) q).step ((k + 2 * MatrixLinearNs1918 : ℕ) : ℝ))
  have hb : Y ⊓ (convexMeasureDef_428 (0 : M.F) q).step ((k + 2 * MatrixLinearNs1918 : ℕ) : ℝ) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf_right _ hY).trans (matrix_linear_eq_lem_13680 (MatrixLinearNs1918 := MatrixLinearNs1918) (k := k) (q := q)).le)
  rw [hb, ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at e
  linarith

end WittSubspaceNs810

theorem matrix_linear_eq_lem_5808 {MatrixLinearNs1918 k q : ℕ} (h_le_hyp_10258 : k + 2 * MatrixLinearNs1918 ≤ q) (A B : M.Sub (Fin (2 * MatrixLinearNs1918))) :
    ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_740 q MatrixLinearNs1918 k A) - ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_740 q MatrixLinearNs1918 k A ⊓ coreArithmeticDef_740 q MatrixLinearNs1918 k B) =
      ConvexMeasureNs826.matrixLinearDef_900 A - ConvexMeasureNs826.matrixLinearDef_900 (A ⊓ B) := by
  set φ := matrixCoeffDef_6 ((X : K[X]) ^ k) (2 * MatrixLinearNs1918) q
  set T := (convexMeasureDef_428 (0 : M.F) q).step ((k + 2 * MatrixLinearNs1918 : ℕ) : ℝ)
  have hU : ∀ C : M.Sub (Fin (2 * MatrixLinearNs1918)), C.map φ ≤ (⊤ : M.Sub (Fin (2 * MatrixLinearNs1918))).map φ :=
    fun C => CoreArithmeticNs170.Sub.matrix_le_lem_6 φ le_top
  have det_exists_lem_30 := WittSubspaceNs810.matrix_linear_eq_lem_3214 (M := M) h_le_hyp_10258
  have e1 := WittSubspaceNs810.matrix_linear_eq_lem_4118 (coreArithmeticDef_740 q MatrixLinearNs1918 k A) (coreArithmeticDef_740 q MatrixLinearNs1918 k B)
  have hsup : coreArithmeticDef_740 q MatrixLinearNs1918 k A ⊔ coreArithmeticDef_740 q MatrixLinearNs1918 k B = (A ⊔ B).map φ ⊔ T := by
    simp only [coreArithmeticDef_740]
    rw [CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]
    rw [sup_sup_sup_comm, sup_idem]
  rw [hsup] at e1
  have e2 := WittSubspaceNs810.matrix_linear_eq_lem_4640 (hU (A ⊔ B))
  have matrix_linear_eq_lem_9940 : ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_740 q MatrixLinearNs1918 k B) = ConvexMeasureNs826.matrixLinearDef_900 (B.map φ) + ConvexMeasureNs826.matrixLinearDef_900 T := WittSubspaceNs810.matrix_linear_eq_lem_4640 (hU B)
  have matrix_linear_eq_lem_662 := WittSubspaceNs810.matrix_linear_eq_lem_4118 A B
  rw [MatrixLinearNs254.core_arithmetic_prop_of_matrix_lem_88 det_exists_lem_30] at e2 matrix_linear_eq_lem_9940
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908
