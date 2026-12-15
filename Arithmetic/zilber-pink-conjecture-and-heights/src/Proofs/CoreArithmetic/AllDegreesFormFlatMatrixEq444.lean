import Proofs.WittSubspace.AllDegreesFormLinIndepEq
import Proofs.MatrixLinear.PlacedTensorLiouvilleModuleSubmoduleMatrixMatrixPart2

open scoped ENNReal
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville CoreArithmeticNs170

section h_step_hyp_35978
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}

omit [Fintype n] in
theorem matrix_eq_lem_444 (t : Matrix κ ι R) : matrixMatrixDef_176 n t = submoduleMatrixMatrixDef_6 n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [matrixMatrixDef_176, submoduleMatrixMatrixDef_6, h]
  · simp [matrixMatrixDef_176, submoduleMatrixMatrixDef_6, h, Ne.symm h]

omit [Fintype n] in
theorem matrix_eq_lem_1964 (t : Matrix κ ι R) :
    submoduleMatrixMatrixDef_6 n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [submoduleMatrixMatrixDef_6, Matrix.kroneckerMap_apply]
  · simp [submoduleMatrixMatrixDef_6, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem core_arithmetic_eq_of_matrix_lem_730 [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    submoduleMatrixMatrixDef_6 n (s * t) = submoduleMatrixMatrixDef_6 n s * submoduleMatrixMatrixDef_6 n t := by
  rw [matrix_eq_lem_1964, matrix_eq_lem_1964, matrix_eq_lem_1964, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [Fintype n] in
theorem matrix_eq_lem_2950 [DecidableEq ι] : submoduleMatrixMatrixDef_6 n (1 : Matrix ι ι R) = 1 := by
  rw [matrix_eq_lem_1964, Matrix.one_kronecker_one]

theorem core_arithmetic_eq_of_matrix_lem_414 [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R} (h : s * t = 1) :
    submoduleMatrixMatrixDef_6 n s * submoduleMatrixMatrixDef_6 n t = 1 := by
  rw [← core_arithmetic_eq_of_matrix_lem_730, h, matrix_eq_lem_2950]
end h_step_hyp_35978

section Flat
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170 R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι] [Fintype κ]

def coreArithmeticDef_2718 (n : Type) [Fintype n] (U : M.Sub Unit) : (M.power_2 n).Sub Unit := flat.symm (U.pow (Unit × n))

theorem abs_lt_lem_390 (U : M.Sub Unit) : flat ((coreArithmeticDef_2718 n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => matrix_linear_iff_lem_1040.trans <| (Sub.submodule_iff_lem_6 (M := M.power_2 n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (matrix_linear_iff_lem_734 (B := U.pow (Unit × n))).trans Sub.submodule_iff_lem_6).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩ Sub.submodule_iff_lem_6.symm

theorem core_arithmetic_eq_lem_1484 (A : (M.power_2 n).Sub ι) (B : (M.power_2 n).Sub κ) :
    flat (A.convex_measure_eq_lem_4092 B) = ((flat A).convex_measure_eq_lem_4092 (flat B)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => matrix_linear_iff_lem_1040.trans <| (Sub.matrix_linear_iff_lem_678 (M := M.power_2 n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.matrix_linear_iff_lem_450.trans Sub.matrix_linear_iff_lem_678)

omit [Fintype ι] in
theorem convex_measure_mem_lem_58 [DecidableEq ι] (e : κ ≃ ι) : IsCoreArithmeticExistsPred526 R e.symm * IsCoreArithmeticExistsPred526 R e = 1 := by
  rw [matrix_eq_lem_2946, e.self_comp_symm, matrix_eq_lem_1206]
end Flat

end Arithmetic2.AllDegreesForm
