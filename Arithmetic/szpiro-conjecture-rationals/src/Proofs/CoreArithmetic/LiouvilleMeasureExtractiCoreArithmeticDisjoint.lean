module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLt
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiMatrixLinearNs116
import Proofs.CoreArithmetic.CoreArithmeticNs3334CoreArithmeticEq

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)}

open CoreArithmeticNs3334 in
theorem core_arithmetic_prop_of_disjoint_lem_8 (h : CombinatoricsGraphNs402 r) {ρ : CoreArithmeticNs1212 r} (m : CombinatoricsGraphStruct40 ρ) {I I' : Finset matrixDef_658} (hd : Disjoint I I')
    (w : MatrixStruct102 r I I') {ι κ : Type} [Fintype ι] [Fintype κ] (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : MatrixLinearNs116 (convexMeasureDef_138 ConvexMeasureNs406.Chain2 m.F I) ι S) (hT : MatrixLinearNs116 (convexMeasureDef_138 ConvexMeasureNs406.Chain2 m.F I') κ T) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := m.W.N) (S.convexMeasureDef_624 T) = ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 T := by
  obtain ⟨ρ'⟩ := w.r.core_arithmetic_eq_lem_7472
  obtain ⟨W⟩ : Nonempty (ConvexMeasureNs1968 ρ' (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) :=
    tensor_liouville_eq_lem_190 _ _ _ le_sup_right (by rw [ρ'.M.matrix_linear_eq_lem_12718, ρ'.matrix_eq_lem_2910]; exact ENNReal.ofReal_ne_top)
  have L := core_arithmetic_eq_of_matrix_zmod_lem ρ ρ'
  obtain ⟨S', coreArithmeticDef_1410, _, _, U, hU, IsCoreArithmeticEqPred1338⟩ := core_arithmetic_prop_lem_3528 W m h hS
  obtain ⟨T', eT, _, _, U', hU', artinGaloisDef_540⟩ := core_arithmetic_prop_lem_308 W m h hT
  exact (L.matrix_linear_eq_lem_11716 (L.convexMeasureDef_624 coreArithmeticDef_1410 eT)).trans ((finrank_eq_of_submodule_lem_26 W hU hU' IsCoreArithmeticEqPred1338 artinGaloisDef_540).trans
    (congrArg₂ (· * ·) (L.matrix_linear_eq_lem_11716 coreArithmeticDef_1410).symm (L.matrix_linear_eq_lem_11716 eT).symm))

theorem core_arithmetic_eq_lem_23380 (h : CombinatoricsGraphNs402 r) {ρ : CoreArithmeticNs1212 r} (m : CombinatoricsGraphStruct40 ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (MatrixStruct102 r I I')) : ConvexMeasureNs808 ConvexMeasureNs406.Chain2 m.F :=
  fun I I' hd _ _ _ _ S T hS hT => (w I I' hd).elim fun w =>
    core_arithmetic_prop_lem_424 _ _ (fun S T hS hT => core_arithmetic_prop_of_disjoint_lem_8 h m hd w S T hS hT) S T hS hT

end PlacedTensorLiouville.LiouvilleMeasureExtraction
