module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Rel

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

structure MatrixLinearNs2562 (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : MatrixLinearNs110) where
  M : ConvexMeasureNs826.{0} L
  mass : M.mass_2 = 1
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  card_eq_fld : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), ConvexMeasureNs826.matrixLinearDef_900 (e κ S) = Fintype.card D * ConvexMeasureNs826.matrixLinearDef_900 S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : M.Sub κ),
    e κ' (S.map t) = (e κ S).map (matrixDef_8 b t)
  matrix_fld_14 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : M.Sub κ'),
    e κ (S.tensorLiouvilleDef_10 t) = (e κ' S).tensorLiouvilleDef_10 (matrixDef_8 b t)
  matrix_le_lem_252 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : M.Sub κ), CoreArithmeticNs50 b A (e κ S)
  prop_fld_246 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), CoreArithmeticNs50 b A S → ∃ S', e κ S' = S

theorem MatrixLinearNs2562.schemes_curves_nonempty_of_mvpoly_poly_lem (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : MatrixLinearNs110) : Nonempty (MatrixLinearNs2562 L b A) := by
  exact ⟨⟨MatrixLinearNs1390.coreArithmeticDef_746 b A, MatrixLinearNs1390.core_arithmetic_eq_lem_3622,
    fun κ _ => MatrixLinearNs1390.coreArithmeticDef_978 κ, fun _ _ => MatrixLinearNs1390.inj_eq_lem_472,
    fun S => MatrixLinearNs1390.card_eq_lem_58 S, fun t S => MatrixLinearNs1390.matrix_linear_eq_of_matrix_lem_216 t S,
    fun t S => MatrixLinearNs1390.matrix_linear_eq_of_matrix_lem_1226 t S, fun S => MatrixLinearNs1390.matrix_linear_prop_lem_678 S,
    fun S h => ⟨MatrixLinearNs1390.matrixLinearDef_1198 S h, MatrixLinearNs1390.matrix_linear_eq_lem_13578 S h⟩⟩⟩

end AnalyticZeroFree.Field
