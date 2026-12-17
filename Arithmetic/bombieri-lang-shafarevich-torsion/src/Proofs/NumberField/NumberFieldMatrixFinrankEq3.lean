import Proofs.NumberField.NumberFieldMatrixFinrank17

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]

theorem eq_of_matrix_lem_702 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (t : Matrix κ ι ℤ) :
    aux_decl_46 b (aux_sym_9362 S t) = aux_sym_9362 R (matrixDef_199 n t) := by
  ext k i
  simp only [aux_decl_46, matrixDef_199, aux_sym_9362, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp

theorem eq_of_matrix_lem_824 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ] (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : aux_decl_46 b (t * s) = aux_decl_46 b t * aux_decl_46 b s := by
  ext k i
  simp only [aux_decl_46, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem eq_of_matrix_lem_195 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (t t' : Matrix κ ι S) :
    aux_decl_46 b (t + t') = aux_decl_46 b t + aux_decl_46 b t' := by
  ext k i
  simp [aux_decl_46]

omit [Fintype n] in
theorem aux_eq_lem_13540 (f : κ → ι) : matrixDef_199 n (aux_sym_10991 ℤ f) = aux_sym_10991 ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixDef_199, aux_sym_10991, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]

omit [Fintype n] in
theorem matrix_lem_101 [DecidableEq ι] (q : ℤ) : matrixDef_199 n (q • (1 : Matrix ι ι ℤ)) = q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixDef_199, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']

private theorem eq_of_number_field_finrank_lem_5 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem eq_of_matrix_lem_38 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    aux_decl_46 b (aux_sym_137 t) = aux_sym_9362 ℚ (aux_decl_46 ω t) := by
  ext k i
  simp only [aux_decl_46, aux_sym_137, aux_sym_9362, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← eq_of_number_field_finrank_lem_5 b_eq]
  rfl

end aux_sym_5167.aux_sym_10058
