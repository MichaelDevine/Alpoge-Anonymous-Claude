import Proofs.CoreArithmetic.AllDegreesFormMatrixEq1142Part2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

namespace CoreArithmeticNs3104

section Helpers
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (Plane F) ℤ (𝓞 F × 𝓞 F)) {W : Type} [AddCommGroup W] [Module ℚ W] {ι ι' : Type}
      [Fintype ι]
  [Fintype ι']

private theorem matrix_linear_eq_of_finrank_lem_6 (f : ι → ι') (y : ι' × Plane F → W)
    (a : ι × Fin (finrank ℚ F)) :
    arithmeticAction W (matrixMatrixDef_262 ℚ (finrankMatrixDef_2 ω e ι')) y (Sum.inl (f a.1, a.2)) =
      arithmeticAction W (matrixMatrixDef_262 ℚ (finrankMatrixDef_2 ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inl a) := by
  classical
  simp only [matrix_sum_iff_lem_12, matrixMatrixDef_262, Matrix.map_apply, finrankMatrixDef_2, Matrix.of_apply, Sum.elim_inl,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem matrix_linear_eq_of_finrank_lem_4 (f : ι → ι') (y : ι' × Plane F → W)
    (a : ι × Fin (finrank ℚ F)) :
    arithmeticAction W (matrixMatrixDef_262 ℚ (finrankMatrixDef_2 ω e ι')) y (Sum.inr (f a.1, a.2)) =
      arithmeticAction W (matrixMatrixDef_262 ℚ (finrankMatrixDef_2 ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inr a) := by
  classical
  simp only [matrix_sum_iff_lem_12, matrixMatrixDef_262, Matrix.map_apply, finrankMatrixDef_2, Matrix.of_apply, Sum.elim_inr,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem matrix_linear_eq_of_finrank_lem_10 {M : CoreArithmeticNs170.{0} ℚ}
    (Z : M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ (finrankMatrixDef ω e ι)) Z =
        CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (finrankMatrixDef_2 ω e ι)) Z := by
  classical
  exact CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (by rw [← CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem, matrix_eq_lem_3010, CombinatoricsGraphNs838.matrix_lt_lem_2])
    (by rw [← CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem, matrix_abs_lt_lem_16, CombinatoricsGraphNs838.matrix_lt_lem_2]) Z

end Helpers

private theorem matrix_linear_mem_of_matrix_lem_66 {M : CoreArithmeticNs170.{0} ℚ} {n m : Type} [Fintype n] (U : M.Sub Unit)
    (t : Matrix m n ℚ)
    (z : n → M.W) (hz : ∀ j, (fun _ : Unit => z j) ∈ U.1) (k : m) :
        (fun _ : Unit => arithmeticAction M.W t z k) ∈ U.1 := by
  have h : (fun _ : Unit => arithmeticAction M.W t z k) = ∑ j, t k j • fun _ : Unit => z j := by
    funext u
    simp [matrix_sum_iff_lem_12, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j)

variable {A : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : CoreArithmeticNs2482 A F} (val_fld_4966 : FinrankStruct64 (ω := ω) B) (e : Basis (Plane F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem matrix_linear_eq_lem_11726 (S : B.M.Sub ι) (S' : B.M.Sub κ) :
    wittSubspaceDef_908 val_fld_4966 e (S.convex_measure_eq_lem_4092 S' : B.M.Sub (ι ⊕ κ)) =
      MatrixLinearNs110.combinatoricsGraphDef_24 (Equiv.sumProdDistrib ι κ (Plane F)).symm
          (MatrixLinearNs110.matrix_linear_prop_lem_1388 (wittSubspaceDef_908 val_fld_4966 e S) (wittSubspaceDef_908 val_fld_4966 e S')) := by
  unfold wittSubspaceDef_908
  rw [MatrixLinearRegularNs4.matrix_linear_eq_lem_3066 val_fld_4966.st]
  dsimp only [MatrixLinearNs110.IsAbsExistsPred156, MatrixLinearNs110.matrix_linear_prop_lem_1388]
  rw [matrix_linear_eq_of_finrank_lem_10, matrix_linear_eq_of_finrank_lem_10, matrix_linear_eq_of_finrank_lem_10]
  refine CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun y => ?_
  rw [CombinatoricsGraphNs838.matrix_linear_iff_lem_1054, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem,
      CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678,
    CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CombinatoricsGraphNs838.matrix_linear_iff_lem_1054, CombinatoricsGraphNs838.matrix_linear_iff_lem_1054, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678,
        CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678]
  simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
    matrix_linear_eq_of_finrank_lem_6 ω e (Sum.inl : ι → ι ⊕ κ),
        matrix_linear_eq_of_finrank_lem_6 ω e (Sum.inr : κ → ι ⊕ κ),
    matrix_linear_eq_of_finrank_lem_4 ω e (Sum.inl : ι → ι ⊕ κ),
        matrix_linear_eq_of_finrank_lem_4 ω e (Sum.inr : κ → ι ⊕ κ)]
  exact and_and_and_comm

theorem matrix_linear_eq_lem_6512 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (S : B.M.Sub ι) :
    wittSubspaceDef_908 val_fld_4966 e ((B.act.hom g).app ι S) = (A.act.hom g).app _ (wittSubspaceDef_908 val_fld_4966 e S) := by
  unfold wittSubspaceDef_908
  rw [val_fld_4966.act, ← CoreArithmeticNs3200.matrix_linear_eq_lem_10418]
  exact ((A.act.hom g).core_arithmetic_eq_lem_4674 _ _).symm

theorem matrix_linear_mem_lem_2668 (U : A.M.Sub Unit) : wittSubspaceDef_908 val_fld_4966 e (B.ext U) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ :
    Plane F => U := by
  classical
  unfold wittSubspaceDef_908
  rw [val_fld_4966.matrix_linear_eq_lem_2918]
  dsimp only [MatrixLinearNs110.IsAbsExistsPred156, MatrixLinearNs110.matrix_linear_prop_lem_1388]
  rw [matrix_linear_eq_of_finrank_lem_10]
  refine CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun y => ?_
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6]
  constructor
  · rintro ⟨h₁, h₂⟩ p
    have hz : ∀ j, (fun _ : Unit => arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (finrankMatrixDef_2 ω e Unit)) y j) ∈ U.1 := by
      rintro (⟨u, q⟩ | ⟨u, q⟩)
      · exact h₁ q
      · exact h₂ q
    have hy : arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (finrankMatrixDef ω e Unit))
        (arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (finrankMatrixDef_2 ω e Unit)) y) = y := by
      rw [core_arithmetic_eq_lem_6568, ← CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem, matrix_eq_lem_3010, CombinatoricsGraphNs838.matrix_lt_lem_2, core_arithmetic_eq_lem_248]
    rw [← hy]
    exact matrix_linear_mem_of_matrix_lem_66 U _ _ hz ((), p)
  · intro h
    have hz : ∀ j, (fun _ : Unit => y j) ∈ U.1 := fun ⟨u, p⟩ => h p
    exact ⟨fun q => matrix_linear_mem_of_matrix_lem_66 U _ y hz (Sum.inl ((), q)),
      fun q => matrix_linear_mem_of_matrix_lem_66 U _ y hz (Sum.inr ((), q))⟩

end CoreArithmeticNs3104

end Arithmetic2.AllDegreesForm
