module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceNs622

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

section h_step_hyp_25920
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

omit [DecidableEq D] in
theorem sum_eq_lem_804 (σ : L ≃ₐ[ℚ] L) (x : L) (a : D) :
    b.repr (σ x) a = ∑ c, matrixDef_662 b σ a c * b.repr x c := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [DecidableEq D] in
theorem sum_eq_lem_572 (y z : L) (a : D) : b.repr (y * z) a = ∑ c, b.repr (y * b c) a * b.repr z c := by
  conv_lhs => rw [← b.sum_repr z]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [Fintype D] in
theorem matrix_eq_lem_712 : matrixDef_662 b (1 : L ≃ₐ[ℚ] L) = 1 := by
  ext a c
  simp [matrixDef_662, Matrix.one_apply, Finsupp.single_apply, eq_comm]

omit [DecidableEq D] in
theorem matrix_eq_lem_2206 (σ τ : L ≃ₐ[ℚ] L) : matrixDef_662 b (σ * τ) = matrixDef_662 b σ * matrixDef_662 b τ := by
  ext a c
  rw [Matrix.mul_apply]
  exact sum_eq_lem_804 b σ (τ (b c)) a

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem matrix_eq_lem_508 : (1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b (1 : L ≃ₐ[ℚ] L) = 1 := by
  rw [matrix_eq_lem_712, Matrix.one_kronecker_one]

omit [DecidableEq D] in
theorem matrix_eq_lem_1938 (σ τ : L ≃ₐ[ℚ] L) :
    (1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b (σ * τ) =
      ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b τ) := by
  rw [matrix_eq_lem_2206, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem matrix_eq_lem_1968 (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b σ⁻¹) = 1 := by
  rw [← matrix_eq_lem_1938, mul_inv_cancel, matrix_eq_lem_508]

theorem matrix_eq_lem_1862 (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b σ⁻¹) * ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b σ) = 1 := by
  rw [← matrix_eq_lem_1938, inv_mul_cancel, matrix_eq_lem_508]

omit [DecidableEq D] in
theorem matrix_eq_lem_1174 (σ : L ≃ₐ[ℚ] L) (t : Matrix κ' κ L) :
    ((1 : Matrix κ' κ' ℚ) ⊗ₖ matrixDef_662 b σ) * matrixDef_8 b t = matrixDef_8 b (t.map σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b σ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [matrixDef_8, Matrix.map_apply]
  rw [← sum_eq_lem_804, map_mul, sum_eq_lem_572]
  rfl

omit [Fintype κ] in
theorem matrix_eq_lem_1116 (σ : L ≃ₐ[ℚ] L) (a : L) :
    (((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)).map σ = a • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

end h_step_hyp_25920

section ArtinGaloisNs2320
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem matrix_eq_lem_1396 {M : CoreArithmeticNs170.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    X.map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b σ) = X.tensorLiouvilleDef_10 ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b σ⁻¹) :=
  CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (matrix_eq_lem_1968 b σ) (matrix_eq_lem_1862 b σ) X

theorem matrix_eq_lem_408 {M : ConvexMeasureNs826.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    ConvexMeasureNs826.matrixLinearDef_900 (X.map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b σ)) = ConvexMeasureNs826.matrixLinearDef_900 X := by
  have h0 : (⊥ : M.Sub (κ × D)).tensorLiouvilleDef_10 ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b σ) = ⊥ := by
    rw [← CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (matrix_eq_lem_1862 b σ) (matrix_eq_lem_1968 b σ), CoreArithmeticNs170.Sub.matrix_eq_lem_58]
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b σ) X, h0, inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero]

end ArtinGaloisNs2320

theorem WittSubspaceNs622.matrix_exists_lem_146 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : MatrixLinearNs110} (core_arithmetic_eq_lem_16174 : WittSubspaceNs622 L b A) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) :
    ∃ S', core_arithmetic_eq_lem_16174.e κ S' = (core_arithmetic_eq_lem_16174.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b σ) := by
  refine core_arithmetic_eq_lem_16174.prop_fld_246 _ ?_
  intro a
  calc ((core_arithmetic_eq_lem_16174.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b σ)).map (matrixDef_8 b (a • (1 : Matrix κ κ L)))
      = ((core_arithmetic_eq_lem_16174.e κ S).map (matrixDef_8 b (((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)))).map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b σ) := by
        rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrix_eq_lem_1174, matrix_eq_lem_1116]
    _ ≤ (core_arithmetic_eq_lem_16174.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b σ) := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (core_arithmetic_eq_lem_16174.matrix_le_lem_252 S _)

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ]

theorem artin_galois_eq_lem_372 (S : h.W.M.Sub κ) : h.galois_mem_lem_4 1 κ S = S :=
  h.e_inj κ (by rw [h.prop_fld_336, matrix_eq_lem_508, CoreArithmeticNs170.Sub.matrix_eq_lem])

theorem artin_galois_eq_lem_4198 (σ τ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : h.galois_mem_lem_4 (σ * τ) κ S = h.galois_mem_lem_4 σ κ (h.galois_mem_lem_4 τ κ S) :=
  h.e_inj κ (by simp only [h.prop_fld_336, matrix_eq_lem_1938, CoreArithmeticNs170.Sub.matrix_eq_lem_46])

theorem artin_galois_eq_lem_2102 (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.galois_mem_lem_4 σ κ (S ⊔ S') = h.galois_mem_lem_4 σ κ S ⊔ h.galois_mem_lem_4 σ κ S' :=
  h.e_inj κ (by simp only [h.prop_fld_336, map_sup, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2])

theorem artin_galois_le_lem_864 (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.galois_mem_lem_4 σ κ (S ⊓ S') = h.galois_mem_lem_4 σ κ S ⊓ h.galois_mem_lem_4 σ κ S' :=
  h.e_inj κ (by simp only [h.prop_fld_336, map_inf, matrix_eq_lem_1396, CoreArithmeticNs170.Sub.matrix_eq_lem_32])

theorem artin_galois_le_lem_1892 (σ : L ≃ₐ[ℚ] L) {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.galois_mem_lem_4 σ κ S ≤ h.galois_mem_lem_4 σ κ S' := by
  have hsup := h.artin_galois_eq_lem_2102 σ S S'
  rw [sup_eq_right.mpr hS] at hsup
  exact sup_eq_right.mp hsup.symm

theorem card_ne_zero_lem_50 (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : ConvexMeasureNs826.matrixLinearDef_900 (h.galois_mem_lem_4 σ κ S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  have hD : (Fintype.card h.D : ℝ) ≠ 0 := by
    have := h.b.index_nonempty
    exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hD
  rw [← h.card_eq_fld, ← h.card_eq_fld, h.prop_fld_336, matrix_eq_lem_408]

theorem artin_galois_eq_lem_2744 (σ : L ≃ₐ[ℚ] L) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (S : h.W.M.Sub κ) :
    h.galois_mem_lem_4 σ κ ((h.W.act.hom g).app κ S) = (h.W.act.hom g).app κ (h.galois_mem_lem_4 σ κ S) :=
  h.e_inj κ (by simp only [h.prop_fld_336, h.complex_analytic_mem_lem_154, CoreArithmeticNs170.Hom.core_arithmetic_eq_lem_4674])

end Ext

end AnalyticZeroFree.Field
