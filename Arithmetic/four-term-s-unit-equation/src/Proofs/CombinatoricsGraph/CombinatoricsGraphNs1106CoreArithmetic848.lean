module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1106CombinatoricsGraph1578
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiLenTensorLiouvilleEq
import Proofs.CoreArithmetic.ConvexMeasureRealNs2RelAbsLe1920

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs1106
open CoreArithmeticNs170.Sub

def coreArithmeticDef_848 {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem combinatorics_graph_eq_of_matrix_lem_36 {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} (h : CombinatoricsGraphNs402 r) (ρ : CoreArithmeticNs1212 r) {ι σ : Type} [Fintype ι]
    [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → ConvexMeasureNs406 matrixDef_658} (hx : ∀ i, (x i).Chain2) (b : ι → ℝ)
    {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : ConvexMeasureNs1526 g) :
    ρ.M.rel ((det_ne_zero_of_lin_indep_lem v fun i => combinatoricsGraphDef_232 ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩))
        (pow σ (ρ.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)) =
      ρ.M.rel ((det_ne_zero_of_lin_indep_lem v fun i => combinatoricsGraphDef_232 ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩))
        (pow σ (ρ.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)) := by
  let val : Tag {y : ConvexMeasureNs406 matrixDef_658 // y.Chain2} →o Tag (ConvexMeasureNs406 matrixDef_658) := coreArithmeticDef_848 Subtype.val
  let IsSumEqZeroPred6 : Tag {y : ConvexMeasureNs406 matrixDef_658 // y.Chain2} →o Tag (ConvexMeasureNs406 matrixDef_658) := coreArithmeticDef_848 fun y => y.1.move g
  let k₀ : Tag {y : ConvexMeasureNs406 matrixDef_658 // y.Chain2} := ⟨⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, (combinatorics_graph_lt_lem_304 ∅).1⟩, 0⟩
  have steps := ConvexMeasureRealNs2.core_arithmetic_eq_of_matrix_lem_150 v fun i => (ρ.pull val val).tensor_liouville_eq_lem_736 (ρ.pull IsSumEqZeroPred6 IsSumEqZeroPred6) k₀
    (fun y => ⟨IsCombinatoricsGraphLePred62 (x i) y, combinatorics_graph_eq_lem_568 (hx i) y⟩) 0 (b i)
  have statement_type_bridge := CoreArithmeticNs1212.CoreArithmeticNs262.tensor_liouville_eq_of_matrix_lem_4 (c := 1) (fun b a m => (h.move (val ∘ b) (val ∘ a) m g (fun k => (b k).c.2)
    (fun i => (a i).c.2) hg).trans (one_mul _).symm) steps (ConvexMeasureRealNs2.core_arithmetic_eq_lem_3360 k₀)
  rw [ENNReal.coe_one, one_mul] at statement_type_bridge
  refine Eq.trans ?_ statement_type_bridge
  change _ = ρ.M.rel ((det_ne_zero_of_lin_indep_lem v fun i => ρ.core_arithmetic_prop_lem_2 ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20.move g, 0⟩ (fun y => (IsCombinatoricsGraphLePred62 (x i) y).move g) 0 (b i)) ⊔
    pow σ (ρ.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20.move g, 0⟩)) (pow σ (ρ.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20.move g, 0⟩))
  simp only [combinatorics_graph_eq_lem_5764, ← combinatorics_graph_eq_lem_1424]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs1106
