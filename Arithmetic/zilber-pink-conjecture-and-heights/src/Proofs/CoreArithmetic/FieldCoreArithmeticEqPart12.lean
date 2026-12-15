module
public import Proofs.CoreArithmetic.FieldToF

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

theorem core_arithmetic_eq_of_matrix_det_lem_18 {O K : Type} [CommRing O] [Field K] (φ : O →+* K) {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) (q e : ℕ) :
    ConvexMeasureNs2026.matrixMatrixDef_86 (g.map φ) q e = (ConvexMeasureNs2026.trunc O q e * ConvexMeasureNs2026.matrixDef_736 g.adjugate e).map φ := by
  have hinv : (ConvexMeasureNs2026.matrixDef_736 (g.map φ) e)⁻¹ = (ConvexMeasureNs2026.matrixDef_736 g.adjugate e).map φ := by
    apply Matrix.inv_eq_right_inv
    rw [← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_174, ← Matrix.map_mul, ← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_104, Matrix.adjugate_mul, hg, one_smul,
      ConvexMeasureNs2026.matrix_det_coeff_ne_zero_lem, Matrix.map_one φ φ.map_zero φ.map_one]
  unfold ConvexMeasureNs2026.matrixMatrixDef_86
  rw [hinv, Matrix.map_mul]
  congr 1
  ext i j
  simp [ConvexMeasureNs2026.trunc, apply_ite φ]

theorem core_arithmetic_prop_of_matrix_det_lem_10 {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) (q e : ℕ) :
    ConvexMeasureNs2026.matrixMatrixDef_86 (toF (𝔽 := 𝔽) g) q e = toF (ConvexMeasureNs2026.trunc O q e * ConvexMeasureNs2026.matrixDef_736 g.adjugate e) := core_arithmetic_eq_of_matrix_det_lem_18 (algebraMap O 𝔽) hg q e

theorem matrix_eq_lem_118 {O K : Type} [CommRing O] [Field K] (φ : O →+* K) (u : O) :
    (!![1, -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map φ = ConvexMeasureNs2026.matrixDef_26 ((φ u : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ConvexMeasureNs2026.matrixDef_26, OnePoint.elim_some]

theorem matrix_eq_lem_316 {K : Type} [Field K] :
    ConvexMeasureNs2026.matrixDef_26 (OnePoint.infty : OnePoint K) = (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ConvexMeasureNs2026.matrixDef_26, OnePoint.elim_infty]

end AnalyticZeroFree.Field
