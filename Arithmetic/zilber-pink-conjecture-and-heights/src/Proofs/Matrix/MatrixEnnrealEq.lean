import Proofs.NumberField.NumberFieldMatrixFinrank17
import Proofs.Matrix.MatrixSubmoduleLinearMap43

open scoped ENNReal
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 AuxStruct26

section h_step_31742
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}

omit [Fintype n] in
theorem eq_of_matrix_lem_142 (t : Matrix κ ι R) : matrixDef_199 n t = matrixDef_320 n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [matrixDef_199, matrixDef_320, h]
  · simp [matrixDef_199, matrixDef_320, h, Ne.symm h]

omit [Fintype n] in
theorem matrix_eq_lem_221 (t : Matrix κ ι R) :
    matrixDef_320 n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [matrixDef_320, Matrix.kroneckerMap_apply]
  · simp [matrixDef_320, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem eq_of_matrix_lem_753 [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    matrixDef_320 n (s * t) = matrixDef_320 n s * matrixDef_320 n t := by
  rw [matrix_eq_lem_221, matrix_eq_lem_221, matrix_eq_lem_221, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [Fintype n] in
theorem matrix_eq_lem_339 [DecidableEq ι] : matrixDef_320 n (1 : Matrix ι ι R) = 1 := by
  rw [matrix_eq_lem_221, Matrix.one_kronecker_one]

theorem eq_of_matrix_lem_411 [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R} (h : s * t = 1) :
    matrixDef_320 n s * matrixDef_320 n t = 1 := by
  rw [← eq_of_matrix_lem_753, h, matrix_eq_lem_339]
end h_step_31742

section Flat
variable {R : Type} [CommRing R] {M : AuxStruct26 R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι] [Fintype κ]

def auxDef_13149 (n : Type) [Fintype n] (U : M.Sub Unit) : (M.aux_decl_196 n).Sub Unit := flat.symm (U.pow (Unit × n))

theorem aux_eq_lem_12218 (U : M.Sub Unit) : flat ((auxDef_13149 n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => aux_iff_lem_1693.trans <| (Sub.aux_lem_614 (M := M.aux_decl_196 n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (aux_iff_lem_1215 (B := U.pow (Unit × n))).trans Sub.aux_lem_614).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩ Sub.aux_lem_614.symm

theorem aux_eq_lem_1066 (A : (M.aux_decl_196 n).Sub ι) (B : (M.aux_decl_196 n).Sub κ) :
    flat (A.aux_sym_6126 B) = ((flat A).aux_sym_6126 (flat B)).aux_sym_254 (aux_sym_10991 R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => aux_iff_lem_1693.trans <| (Sub.aux_iff_lem_1132 (M := M.aux_decl_196 n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.aux_iff_lem_777.trans Sub.aux_iff_lem_1132)

omit [Fintype ι] in
theorem aux_eq_lem_1272 [DecidableEq ι] (e : κ ≃ ι) : aux_sym_10991 R e.symm * aux_sym_10991 R e = 1 := by
  rw [aux_eq_lem_16193, e.self_comp_symm, aux_eq_lem_6557]
end Flat

end aux_sym_5167.aux_sym_10058
