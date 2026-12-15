import Proofs.WittSubspace.AllDegreesFormLinIndepEq

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]

theorem core_arithmetic_eq_of_matrix_lem_664 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (t : Matrix κ ι ℤ) :
    lin_indep_eq_lem b (matrixMatrixDef_262 S t) = matrixMatrixDef_262 R (matrixMatrixDef_176 n t) := by
  ext k i
  simp only [lin_indep_eq_lem, matrixMatrixDef_176, matrixMatrixDef_262, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp

theorem core_arithmetic_eq_of_matrix_lem_768 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ] (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : lin_indep_eq_lem b (t * s) = lin_indep_eq_lem b t * lin_indep_eq_lem b s := by
  ext k i
  simp only [lin_indep_eq_lem, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem core_arithmetic_eq_of_matrix_lem_192 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (t t' : Matrix κ ι S) :
    lin_indep_eq_lem b (t + t') = lin_indep_eq_lem b t + lin_indep_eq_lem b t' := by
  ext k i
  simp [lin_indep_eq_lem]

omit [Fintype n] in
theorem matrix_lt_lem_130 (f : κ → ι) : matrixMatrixDef_176 n (IsCoreArithmeticExistsPred526 ℤ f) = IsCoreArithmeticExistsPred526 ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixMatrixDef_176, IsCoreArithmeticExistsPred526, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]

omit [Fintype n] in
theorem finrank_matrix_lt_lem_4 [DecidableEq ι] (q : ℤ) : matrixMatrixDef_176 n (q • (1 : Matrix ι ι ℤ)) = q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixMatrixDef_176, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']

private theorem core_arithmetic_eq_of_finrank_lem_4 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem core_arithmetic_eq_of_finrank_matrix_lem {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    lin_indep_eq_lem b (matrixLinearDef_18 t) = matrixMatrixDef_262 ℚ (lin_indep_eq_lem ω t) := by
  ext k i
  simp only [lin_indep_eq_lem, matrixLinearDef_18, matrixMatrixDef_262, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← core_arithmetic_eq_of_finrank_lem_4 b_eq]
  rfl

end Arithmetic2.AllDegreesForm
