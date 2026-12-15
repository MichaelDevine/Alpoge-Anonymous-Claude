module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs50
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.CoreArithmetic.CoreArithmeticNs786PPConvexMeasureEqPart2
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.MatrixLinear.PlacedTensorLiouvilleGraphCoreArithmeticMatrix

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace ArtinGaloisNs1142


theorem core_arithmetic_eq_lem_12282 {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    matrixDef_274 ℚ f * matrixDef_274 ℚ f.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, matrixDef_274, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (f.symm k')]
  · simp [eq_comm]
  · intro i _ hi
    have : f.symm k' ≠ i := fun e => hi e.symm
    simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
  · simp

section MatrixLinearNs2330
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem artin_galois_eq_lem_4906 : matrixDef_8 b (IsCoreArithmeticExistsPred526 L (Sum.inl : κ → κ ⊕ κ')) =
    IsCoreArithmeticExistsPred526 ℚ (Sum.inl : κ × D → κ × D ⊕ κ' × D) * matrixDef_274 ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (k, a))]
  · rcases j with j | j
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274, Finsupp.single_apply]
    · simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274]
  · intro x _ hx
    simp [IsCoreArithmeticExistsPred526, hx]
  · simp

theorem artin_galois_eq_lem_1240 : matrixDef_8 b (IsCoreArithmeticExistsPred526 L (Sum.inr : κ' → κ ⊕ κ')) =
    IsCoreArithmeticExistsPred526 ℚ (Sum.inr : κ' × D → κ × D ⊕ κ' × D) * matrixDef_274 ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, a))]
  · rcases j with j | j
    · simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274]
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274, Finsupp.single_apply]
  · intro x _ hx
    simp [IsCoreArithmeticExistsPred526, hx]
  · simp

end MatrixLinearNs2330

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrix_linear_eq_lem_3066 (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.convex_measure_eq_lem_4092 S') =
      MatrixLinearNs110.combinatoricsGraphDef_24 (Equiv.sumProdDistrib κ κ' h.D).symm (MatrixLinearNs110.matrix_linear_prop_lem_1388 (h.e κ S) (h.e κ' S')) := by
  dsimp only [MatrixLinearNs110.combinatoricsGraphDef_24, MatrixLinearNs110.matrix_linear_prop_lem_1388]
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (s := matrixDef_274 ℚ (Equiv.sumProdDistrib κ κ' h.D))
      (by simpa using core_arithmetic_eq_lem_12282 (Equiv.sumProdDistrib κ κ' h.D).symm)
      (core_arithmetic_eq_lem_12282 (Equiv.sumProdDistrib κ κ' h.D)),
    CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, map_inf, h.matrix_fld_14, h.matrix_fld_14, CoreArithmeticNs170.Sub.matrix_eq_lem_32, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
    CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, artin_galois_eq_lem_4906, artin_galois_eq_lem_1240]


theorem artin_galois_eq_of_matrix_lem_30 {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ (𝓞 L)) {ι κ : Type} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι (𝓞 L)) :
    matrixDef_8 ω (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t) =
      (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (matrixDef_8 ω t)).submatrix id (Equiv.sumProdDistrib ι κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j
  · simp [matrixDef_8, CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem]
  · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
      first
        | simp [matrixDef_8, CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
        | simp [matrixDef_8, CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
        | simp [matrixDef_8, CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
        | simp [matrixDef_8, CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem, Matrix.one_apply, Finsupp.single_apply]

theorem artin_galois_eq_lem_2414 (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') ((⊤ : h.W.M.Sub κ).convex_measure_eq_lem_4092 S') =
      MatrixLinearNs110.combinatoricsGraphDef_24 (Equiv.sumProdDistrib κ κ' h.D).symm (MatrixLinearNs110.matrix_linear_prop_lem_1388 ⊤ (h.e κ' S')) := by
  rw [matrix_linear_eq_lem_3066, map_top]

end ArtinGaloisNs1142

end AnalyticZeroFree.Field
