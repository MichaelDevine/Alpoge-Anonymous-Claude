module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLtPart2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiMatrixLinearNs116Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3334CoreArithmeticEqPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)}

open CoreArithmeticNs3334 in
theorem core_arithmetic_prop_of_disjoint_lem_8 (h : CombinatoricsGraphNs402 r) {ρ : CoreArithmeticNs1212 r} (m : CombinatoricsGraphStruct40 ρ) {I I' : Finset matrixDef_658}
    (hd : Disjoint I I') (w : MatrixStruct102 r I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : MatrixLinearNs116 (convexMeasureDef_138 ConvexMeasureNs406.Chain2 m.F I) ι S) (hT : MatrixLinearNs116 (convexMeasureDef_138 ConvexMeasureNs406.Chain2 m.F I') κ T) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := m.W.N) (S.convexMeasureDef_624 T) = ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 T := by
  obtain ⟨ρ'⟩ := CoreArithmeticNs760.core_arithmetic_eq_lem_7472 w.r
  have L := core_arithmetic_eq_of_matrix_zmod_lem (w := w) ρ ρ'
  have hfin (a b) : ρ'.M.rel (ρ'.U a ⊔ ρ'.K b) (ρ'.K b) ≠ ⊤ := by
    have := ρ'.M.rel_map 1 (ρ'.U a) (ρ'.K b); simp_all [CoreArithmeticNs1212.matrix_eq_lem_2910]
  obtain ⟨W⟩ := tensor_liouville_eq_lem_190 _ _ _ L.le' (hfin _ _)
  obtain ⟨S', val_fld_6544, _, _, U, hU, hS'⟩ := core_arithmetic_prop_lem_3528 W m h hS
  obtain ⟨T', h_step_hyp_26376, _, _, U', hU', hT'⟩ := core_arithmetic_prop_lem_308 W m h hT
  rw [L.matrix_linear_eq_lem_11716 (L.convexMeasureDef_624 val_fld_6544 h_step_hyp_26376), L.matrix_linear_eq_lem_11716 val_fld_6544, L.matrix_linear_eq_lem_11716 h_step_hyp_26376, finrank_eq_of_submodule_lem_26 W hU hU' hS' hT']

theorem core_arithmetic_eq_lem_23380 (h : CombinatoricsGraphNs402 r) {ρ : CoreArithmeticNs1212 r} (m : CombinatoricsGraphStruct40 ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (MatrixStruct102 r I I')) : ConvexMeasureNs808 ConvexMeasureNs406.Chain2 m.F :=
  fun I I' hd => core_arithmetic_prop_lem_424 _ _ (core_arithmetic_prop_of_disjoint_lem_8 h m hd (w I I' hd).some)

end PlacedTensorLiouville.LiouvilleMeasureExtraction
