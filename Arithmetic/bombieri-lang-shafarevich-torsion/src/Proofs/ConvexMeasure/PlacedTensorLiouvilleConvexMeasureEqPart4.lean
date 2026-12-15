module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearNs112
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs226

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem convex_measure_eq_of_matrix_lem_72 {ι κ : Type} (t : Matrix κ ι ℤ) : (matrixMatrixDef_262 K t).map (algebraMap K K') = matrixMatrixDef_262 K' t := by
  ext k i
  simp

namespace ConvexMeasureNs826.BaseChange
variable {M : ConvexMeasureNs826.{0} K} {N : ConvexMeasureNs826.{0} K'} (B : ConvexMeasureNs826.BaseChange M N) {ι : Type} [Fintype ι]

private def nat_deg_exists_lem (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

private theorem convex_measure_eq_lem_7628 (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [convex_measure_eq_lem_6992, ConvexMeasureNs2062.rel, convex_measure_eq_lem_1920, ← InfHomClass.map_inf, B.prop_fld_1656]
end ConvexMeasureNs826.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem ConvexMeasureNs210.convex_measure_prop_lem_1574 (A : ConvexMeasureNs210 K) {N : ConvexMeasureNs826.{0} K'} (B : ConvexMeasureNs826.BaseChange A.M N)
    {b : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.ConvexMeasureNs68 N (B.nat_deg_exists_lem Unit) b where
  matrixLinearDef_900 := B.prop_fld_1656 Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.prop_fld_1656 Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem MatrixLinearNs112.convex_measure_nonempty_lem {A : ConvexMeasureNs210 ℚ} {T : Closed2} {b : ConvexMeasureNs1244 A.M T} (r : MatrixLinearNs112 A b K) :
    Nonempty (MatrixLinearNs112 A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.artin_galois_nonempty_lem_12 (K' := K')
  obtain ⟨a, ha⟩ := B.convex_measure_eq_lem_5202 ⟨r.res.act, r.res.prop_fld_1460⟩
  refine ⟨{ res := (r.res.convex_measure_prop_lem_1574 B fun g => ha g Unit).convexMeasureDef_26
            red := (B.nat_deg_exists_lem _).comp r.red
            convex_measure_eq_lem_6836 S := (B.prop_fld_1656 _ _).trans (r.convex_measure_eq_lem_6836 S)
            artin_galois_mem_lem_548 x c hx := congrArg (B.app Unit) (r.artin_galois_mem_lem_548 x c hx)
            convex_measure_eq_zero_lem_36 g ι _ S := (congrArg (B.app ι) (r.convex_measure_eq_zero_lem_36 g ι S)).trans (ha g ι _).symm
            matrix_linear_eq_of_finrank_lem_2 S S' := (congrArg (B.app _) (r.matrix_linear_eq_of_finrank_lem_2 S S')).trans (B.matrix_linear_eq_lem_1308 _ _)
            convex_measure_le_of_matrix_lem_34 t S := ?_ }⟩
  obtain ⟨le, rel⟩ := r.convex_measure_le_of_matrix_lem_34 t S
  have e := B.core_arithmetic_eq_lem_4674 (matrixMatrixDef_262 K t) (r.red S)
  rw [convex_measure_eq_of_matrix_lem_72] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.convex_measure_eq_lem_7628 _ _).trans_le rel)⟩

end PlacedTensorLiouville
