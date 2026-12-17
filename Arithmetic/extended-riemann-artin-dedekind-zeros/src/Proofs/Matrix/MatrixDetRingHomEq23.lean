module
public import Proofs.Matrix.MatrixIdealRingHomDefs

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249

theorem matrix_eq_of_det_ring_hom_lem_2 {O K : Type} [CommRing O] [Field K] (φ : O →+* K) {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) (q e : ℕ) :
    aux_sym_10033.matrixDef_76 (g.map φ) q e = (aux_sym_10033.trunc O q e * aux_sym_10033.matrixDef_277 g.adjugate e).map φ := by
  have hinv : (aux_sym_10033.matrixDef_277 (g.map φ) e)⁻¹ = (aux_sym_10033.matrixDef_277 g.adjugate e).map φ := by
    apply Matrix.inv_eq_right_inv
    rw [← aux_sym_10033.eq_of_matrix_ring_hom_lem_38, ← Matrix.map_mul, ← aux_sym_10033.eq_of_matrix_lem_552, Matrix.adjugate_mul, hg, one_smul,
      aux_sym_10033.matrix_eq_lem_212, Matrix.map_one φ φ.map_zero φ.map_one]
  unfold aux_sym_10033.matrixDef_76
  rw [hinv, Matrix.map_mul]
  congr 1
  ext i j
  simp [aux_sym_10033.trunc, apply_ite φ]

theorem matrix_eq_of_det_lem_3 {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) (q e : ℕ) :
    aux_sym_10033.matrixDef_76 (toF (𝔽 := 𝔽) g) q e = toF (aux_sym_10033.trunc O q e * aux_sym_10033.matrixDef_277 g.adjugate e) := matrix_eq_of_det_ring_hom_lem_2 (algebraMap O 𝔽) hg q e

theorem matrix_eq_of_ring_hom_lem {O K : Type} [CommRing O] [Field K] (φ : O →+* K) (u : O) :
    (!![1, -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map φ = aux_sym_10033.aux_sym_439 ((φ u : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aux_sym_10033.aux_sym_439, OnePoint.elim_some]

theorem matrix_eq_lem_42 {K : Type} [Field K] :
    aux_sym_10033.aux_sym_439 (OnePoint.infty : OnePoint K) = (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aux_sym_10033.aux_sym_439, OnePoint.elim_infty]

end aux_sym_9833.Field
