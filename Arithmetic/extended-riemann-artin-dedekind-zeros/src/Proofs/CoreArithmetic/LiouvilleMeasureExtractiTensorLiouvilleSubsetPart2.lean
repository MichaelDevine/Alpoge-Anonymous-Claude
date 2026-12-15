module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTellTensorLiouville14Part2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticMatrix
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiSplitPart2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLtPart2
import Proofs.TensorLiouville.TensorLiouvilleNs164ModuleUnitPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

variable {I I' : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} {j : ℕ}

theorem tensor_liouville_subset_lem (hx : x.CombinatoricsGraphNs34) : CombinatoricsGraphNs1042 x (matrix_linear_exists_lem_284 x) :=
  TensorLiouvilleNs164.tensor_liouville_subset_lem hx
theorem tensor_liouville_lt_lem_16 {E : Finset ℝ} (h : CombinatoricsGraphNs1042 x E) : matrix_linear_exists_lem_284 x ⊆ E :=
  TensorLiouvilleNs164.tensor_liouville_lt_lem_16 h
theorem abs_eq_lem_546 : (tensorLiouvilleDef_174 I j ConvexMeasureNs406.mvpoly_poly_eq_lem_20).WittSubspaceSystemNs :=
  TensorLiouvilleNs164.abs_eq_lem_546
theorem abs_eq_lem_1264 (hx : x.CombinatoricsGraphNs34) {y : ℝ} (hy : 0 ≤ y) :
    (tensorLiouvilleDef_174 I j (IsCombinatoricsGraphLePred62 x y)).Eqv ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 y) :=
  TensorLiouvilleNs164.abs_eq_lem_1264 hx hy
theorem tensor_liouville_eq_lem_604 : (tensorLiouvilleDef_174 I j x).matrix_lt_lem.Eqv (tensorLiouvilleDef_174 I j x) :=
  TensorLiouvilleNs164.tensor_liouville_eq_lem_604
theorem tendsto_eq_lem_620 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) :
    Tendsto (fun j => (tensorLiouvilleDef_174 I j x).sum_mem_of_ideal_lem_10) atTop (𝓝 0) :=
  TensorLiouvilleNs164.tendsto_eq_lem_620 I x
theorem core_arithmetic_eventually_lem_12 (F : Flat) {x y : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) (hy : CombinatoricsGraphNs406 I y)
    {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (mvpoly_poly_eq_lem_28 s (tensorLiouvilleDef_174 I j y) (tensorLiouvilleDef_174 I j x)).ex F s ≤ B :=
  TensorLiouvilleNs164.core_arithmetic_eventually_lem_12 F hx hy hs

theorem combinatorics_graph_eventually_of_matrix_disjoint_lem (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658)) (a : ι → Tag (ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, CombinatoricsGraphNs406 I (b k).c.1 ∧ CombinatoricsGraphNs406 I' (b k).c.2)
    (ha : ∀ i, CombinatoricsGraphNs406 I (a i).c.1 ∧ CombinatoricsGraphNs406 I' (a i).c.2) {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (poly_exists_lem_16 1 (fun k => (tensorLiouvilleDef_174 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (tensorLiouvilleDef_174 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (poly_exists_lem_16 1 (fun k => ((tensorLiouvilleDef_174 I j (b k).c.1).mul (tensorLiouvilleDef_174 I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((tensorLiouvilleDef_174 I j (a i).c.1).mul (tensorLiouvilleDef_174 I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P :=
  TensorLiouvilleNs164.combinatorics_graph_eventually_of_matrix_disjoint_lem F hd b a m hb ha hη

theorem tensor_liouville_exists_lem_78 (F : Flat) : ∃ r, CombinatoricsGraphNs448 F r ∧ r.HasHasseSchmidtDerivationKernel :=
  TensorLiouvilleNs164.tensor_liouville_exists_lem_78 F

theorem CombinatoricsGraphNs448.matrix_lt_lem {F F' : Flat} (hm : CombinatoricsGraphNs60 F F') {r} (h : CombinatoricsGraphNs448 F r) :
    CombinatoricsGraphNs448 F' r.matrix_lt_lem :=
  TensorLiouvilleNs164.tensor_liouville_eq_lem_500 hm h

end PlacedTensorLiouville.LiouvilleMeasureExtraction
