module
public import Proofs.Galois.GaloisNumberFieldMatrixDefs2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace aux_sym_9833.Field
open aux_sym_4249

section h_step_22916
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

omit [DecidableEq D] in
theorem sum_eq_of_alg_hom_lem_3 (σ : L ≃ₐ[ℚ] L) (x : L) (a : D) :
    b.repr (σ x) a = ∑ c, matrixAlgHomDef_6 b σ a c * b.repr x c := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [DecidableEq D] in
theorem sum_eq_lem_188 (y z : L) (a : D) : b.repr (y * z) a = ∑ c, b.repr (y * b c) a * b.repr z c := by
  conv_lhs => rw [← b.sum_repr z]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [Fintype D] in
theorem alg_hom_eq_lem_92 : matrixAlgHomDef_6 b (1 : L ≃ₐ[ℚ] L) = 1 := by
  ext a c
  simp [matrixAlgHomDef_6, Matrix.one_apply, Finsupp.single_apply, eq_comm]

omit [DecidableEq D] in
theorem eq_of_alg_hom_lem_215 (σ τ : L ≃ₐ[ℚ] L) : matrixAlgHomDef_6 b (σ * τ) = matrixAlgHomDef_6 b σ * matrixAlgHomDef_6 b τ := by
  ext a c
  rw [Matrix.mul_apply]
  exact sum_eq_of_alg_hom_lem_3 b σ (τ (b c)) a

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem matrix_alg_hom_eq_lem_2 : (1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b (1 : L ≃ₐ[ℚ] L) = 1 := by
  rw [alg_hom_eq_lem_92, Matrix.one_kronecker_one]

omit [DecidableEq D] in
theorem matrix_of_alg_hom_lem (σ τ : L ≃ₐ[ℚ] L) :
    (1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b (σ * τ) =
      ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b τ) := by
  rw [eq_of_alg_hom_lem_215, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem matrix_eq_of_alg_hom_lem_6 (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b σ⁻¹) = 1 := by
  rw [← matrix_of_alg_hom_lem, mul_inv_cancel, matrix_alg_hom_eq_lem_2]

theorem matrix_eq_of_alg_hom_lem_5 (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b σ⁻¹) * ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b σ) = 1 := by
  rw [← matrix_of_alg_hom_lem, inv_mul_cancel, matrix_alg_hom_eq_lem_2]

omit [DecidableEq D] in
theorem matrix_eq_of_alg_hom_lem_3 (σ : L ≃ₐ[ℚ] L) (t : Matrix κ' κ L) :
    ((1 : Matrix κ' κ' ℚ) ⊗ₖ matrixAlgHomDef_6 b σ) * aux_decl_305 b t = aux_decl_305 b (t.map σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b σ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [aux_decl_305, Matrix.map_apply]
  rw [← sum_eq_of_alg_hom_lem_3, map_mul, sum_eq_lem_188]
  rfl

omit [Fintype κ] in
theorem matrix_alg_hom_eq_lem_6 (σ : L ≃ₐ[ℚ] L) (a : L) :
    (((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)).map σ = a • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

end h_step_22916

section AuxNs5070
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem matrix_eq_of_alg_hom_lem_4 {M : AuxStruct26.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    X.map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b σ) = X.aux_sym_254 ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b σ⁻¹) :=
  AuxStruct26.Sub.eq_of_matrix_lem_882 (matrix_eq_of_alg_hom_lem_6 b σ) (matrix_eq_of_alg_hom_lem_5 b σ) X

theorem matrix_eq_of_alg_hom_lem {M : aux_sym_3844.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    aux_sym_3844.aux_sym_6360 (X.map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b σ)) = aux_sym_3844.aux_sym_6360 X := by
  have h0 : (⊥ : M.Sub (κ × D)).aux_sym_254 ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b σ) = ⊥ := by
    rw [← AuxStruct26.Sub.eq_of_matrix_lem_882 (matrix_eq_of_alg_hom_lem_5 b σ) (matrix_eq_of_alg_hom_lem_6 b σ), AuxStruct26.Sub.eq_of_matrix_lem_14]
  rw [aux_sym_3844.eq_of_matrix_lem_354 ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b σ) X, h0, inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398, add_zero]

end AuxNs5070

theorem AuxNs3692.matrix_eq_of_number_field_alg_hom_lem {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : aux_sym_279} (aux_sym_6979 : AuxNs3692 L b A) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : aux_sym_6979.W.M.Sub κ) :
    ∃ S', aux_sym_6979.e κ S' = (aux_sym_6979.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b σ) := by
  refine aux_sym_6979.fld_320 _ ?_
  intro a
  calc ((aux_sym_6979.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b σ)).map (aux_decl_305 b (a • (1 : Matrix κ κ L)))
      = ((aux_sym_6979.e κ S).map (aux_decl_305 b (((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)))).map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b σ) := by
        rw [AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.aux_eq_lem_195, matrix_eq_of_alg_hom_lem_3, matrix_alg_hom_eq_lem_6]
    _ ≤ (aux_sym_6979.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b σ) := AuxStruct26.Sub.aux_lem_91 _ (aux_sym_6979.aux_sym_10776 S _)

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ]

theorem aux_eq_lem_688 (S : h.W.M.Sub κ) : h.aux_sym_7594 1 κ S = S :=
  h.e_inj κ (by rw [h.alg_hom_fld_7, matrix_alg_hom_eq_lem_2, AuxStruct26.Sub.aux_lem_78])

theorem eq_of_alg_hom_lem_126 (σ τ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : h.aux_sym_7594 (σ * τ) κ S = h.aux_sym_7594 σ κ (h.aux_sym_7594 τ κ S) :=
  h.e_inj κ (by simp only [h.alg_hom_fld_7, matrix_of_alg_hom_lem, AuxStruct26.Sub.aux_eq_lem_195])

theorem eq_of_alg_hom_lem_57 (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.aux_sym_7594 σ κ (S ⊔ S') = h.aux_sym_7594 σ κ S ⊔ h.aux_sym_7594 σ κ S' :=
  h.e_inj κ (by simp only [h.alg_hom_fld_7, map_sup, AuxStruct26.Sub.of_matrix_lem_4])

theorem eq_of_alg_hom_lem_72 (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.aux_sym_7594 σ κ (S ⊓ S') = h.aux_sym_7594 σ κ S ⊓ h.aux_sym_7594 σ κ S' :=
  h.e_inj κ (by simp only [h.alg_hom_fld_7, map_inf, matrix_eq_of_alg_hom_lem_4, AuxStruct26.Sub.eq_of_matrix_lem_9])

theorem le_of_alg_hom_lem_57 (σ : L ≃ₐ[ℚ] L) {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.aux_sym_7594 σ κ S ≤ h.aux_sym_7594 σ κ S' := by
  have hsup := h.eq_of_alg_hom_lem_57 σ S S'
  rw [sup_eq_right.mpr hS] at hsup
  exact sup_eq_right.mp hsup.symm

theorem eq_of_alg_hom_lem_250 (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : aux_sym_3844.aux_sym_6360 (h.aux_sym_7594 σ κ S) = aux_sym_3844.aux_sym_6360 S := by
  have hD : (Fintype.card h.D : ℝ) ≠ 0 := by
    have := h.b.index_nonempty
    exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hD
  rw [← h.card_fld_10, ← h.card_fld_10, h.alg_hom_fld_7, matrix_eq_of_alg_hom_lem]

theorem eq_of_alg_hom_lem_76 (σ : L ≃ₐ[ℚ] L) (g : aux_sym_4202 aux_sym_247) (S : h.W.M.Sub κ) :
    h.aux_sym_7594 σ κ ((h.W.act.hom g).app κ S) = (h.W.act.hom g).app κ (h.aux_sym_7594 σ κ S) :=
  h.e_inj κ (by simp only [h.alg_hom_fld_7, h.aux_sym_10225, AuxStruct26.Hom.aux_sym_2216])

end Ext

end aux_sym_9833.Field
