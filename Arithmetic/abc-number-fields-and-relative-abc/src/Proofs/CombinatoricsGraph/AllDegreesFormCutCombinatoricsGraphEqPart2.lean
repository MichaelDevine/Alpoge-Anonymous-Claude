import Proofs.MatrixLinear.AllDegreesFormHelpersMatrixLinearEqPart2
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticEqPart26
import Proofs.MatrixLinear.AllDegreesFormFinrankLogLePart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

namespace CoreArithmeticNs3104

section Cut
variable {A : MatrixLinearNs110} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

private theorem combinatorics_graph_eq_lem_4944 (X : A.M.Sub ((ι ⊕ κ) × n)) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixMatrixDef_176 n (matrixDef_774 ι κ))) X = MatrixLinearNs110.flat (MatrixLinearNs110.combinatoricsGraphDef_24 (Equiv.sumProdDistrib ι κ n) X) := by
  refine CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun y => ?_
  simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, MatrixLinearRegularNs4.matrix_linear_eq_of_matrix_lem_1092, CombinatoricsGraphNs838.abs_lt_lem_460, CombinatoricsGraphNs838.matrix_linear_iff_lem_1054]
  refine Iff.of_eq (congrArg (fun z => z ∈ X.1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl

private theorem combinatorics_graph_eq_lem_3528 (X : A.M.Sub ((ι ⊕ κ) × n)) :
    MatrixLinearNs110.IsAbsExistsPred156 (matrixMatrixDef_176 n (matrixDef_212 ι κ)) X = MatrixLinearNs110.core_arithmetic_eq_lem_20108 (MatrixLinearNs110.combinatoricsGraphDef_24 (Equiv.sumProdDistrib ι κ n) X) := by
  refine CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun y => ?_
  dsimp only [MatrixLinearNs110.IsAbsExistsPred156]
  rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), CombinatoricsGraphNs838.matrix_linear_iff_lem_1054.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [MatrixLinearRegularNs4.matrix_linear_eq_of_matrix_lem_1092, CombinatoricsGraphNs838.matrix_linear_eq_lem_9434]
  · rintro ⟨x, hx, rfl⟩
    rw [CombinatoricsGraphNs838.matrix_linear_iff_lem_1054] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [MatrixLinearRegularNs4.matrix_linear_eq_of_matrix_lem_1092, CombinatoricsGraphNs838.matrix_linear_eq_lem_9434]
end Cut

variable {A : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : CoreArithmeticNs2482 A F} (val_fld_4966 : FinrankStruct64 (ω := ω) B) (e : Basis (Plane F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

private theorem finrank_eq_of_matrix_lem_4 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.tau_2 (matrixMatrixDef_176 (Plane F) t) (wittSubspaceDef_908 val_fld_4966 e S) = 2 * finrank ℚ F * B.tau_2 t S := by
  simp only [MatrixLinearNs110.tau_2, MatrixLinearNs110.matrix_ne_lem_22, finrank_eq_of_matrix_prime_lem, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, CoreArithmeticNs2482.tau_2, ← tsum_mul_left]
  congr 1
  funext ℓ
  ring

def combinatoricsGraphDef_638 (d : ConvexMeasureNs62 A) (he : IsFinrankLogExpLePred e) : MatrixStruct10 d B where
  deg S := d.deg (wittSubspaceDef_908 val_fld_4966 e S) / (2 * finrank ℚ F)
  summable t S hS := MatrixLinearRegularNs4.matrix_linear_ne_of_matrix_lem val_fld_4966 d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (core_arithmetic_eq_lem_10778 val_fld_4966 e hS)) (by positivity)
  convex_measure_eq_lem_4092 S S' hS hS' := by
    rw [matrix_linear_eq_lem_11726, d.reindex _ _ (MatrixLinearNs110.convex_measure_eq_lem_7706 (core_arithmetic_eq_lem_10778 val_fld_4966 e hS) (core_arithmetic_eq_lem_10778 val_fld_4966 e hS')),
      d.convex_measure_eq_lem_4092 _ _ (core_arithmetic_eq_lem_10778 val_fld_4966 e hS) (core_arithmetic_eq_lem_10778 val_fld_4966 e hS'), add_div]
  reindex f S hS := by
    rw [core_arithmetic_eq_lem_15482, d.reindex _ _ (core_arithmetic_eq_lem_10778 val_fld_4966 e hS)]
  act g := fun S hS => by
    rw [matrix_linear_eq_lem_6512, d.act _ _ (core_arithmetic_eq_lem_10778 val_fld_4966 e hS)]
  IsAbsExistsPred156 g S hS hg := by
    have hD := MatrixLinearRegularNs4.finrank_matrix_lt_lem (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have : Nonempty (Plane F) := ⟨Sum.inl ⟨0, Module.finrank_pos⟩⟩
    have h := d.IsAbsExistsPred156 (matrixMatrixDef_176 (Plane F) g) (wittSubspaceDef_908 val_fld_4966 e S) (core_arithmetic_eq_lem_10778 val_fld_4966 e hS)
      (MatrixLinearRegularNs4.inj_prop_of_matrix_lem_30 hg)
    rw [← core_arithmetic_eq_of_matrix_lem_408, MatrixLinearRegularNs4.matrix_eq_lem_510, MatrixLinearRegularNs4.card_ne_zero_of_matrix_lem_4,
      finrank_eq_of_matrix_lem_4, finrank_eq_lem_146, Fintype.card_sum, Fintype.card_fin] at h
    push_cast at h
    rw [div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  cut S hS := by
    have hD := MatrixLinearRegularNs4.finrank_matrix_lt_lem (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have hX := core_arithmetic_eq_lem_10778 val_fld_4966 e hS
    have h := d.cut _ (MatrixLinearNs110.matrix_eq_lem_2464 (matrixDef_274 ℚ (Equiv.sumProdDistrib _ _ (Plane F))) hX)
    rw [d.reindex _ _ hX, MatrixLinearRegularNs4.matrix_linear_eq_lem_6900, finrank_eq_of_matrix_lem_4, ← combinatorics_graph_eq_lem_4944,
      ← combinatorics_graph_eq_lem_3528, ← core_arithmetic_eq_of_matrix_lem_134, ← core_arithmetic_eq_of_matrix_lem_408] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  matrix_inj_fld g S c hS hg hc := finrank_log_le_of_matrix_inj_lem val_fld_4966 e d he g S c hS hg hc
  prop_fld_1498 U hU := by
    rw [matrix_linear_mem_lem_2668, CombinatoricsGraphNs838.sum_eq_lem_538 d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    have hD := MatrixLinearRegularNs4.finrank_matrix_lt_lem (𝔽 := F)
    push_cast
    field_simp
    ring

theorem finrank_eq_lem_240 (d : ConvexMeasureNs62 A) (he : IsFinrankLogExpLePred e) (S : B.M.Sub ι) :
    (combinatoricsGraphDef_638 val_fld_4966 e d he).deg S = d.deg (wittSubspaceDef_908 val_fld_4966 e S) / (2 * finrank ℚ F) :=
  rfl

end CoreArithmeticNs3104

end Arithmetic2.AllDegreesForm
