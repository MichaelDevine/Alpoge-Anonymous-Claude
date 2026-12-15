module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1608

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)

theorem polynomial_rings_eq_lem_3152 (k k' : ℕ →₀ ℤ) : PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 (k + k') = PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 k + PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 k' := by
  funext x
  unfold PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ c₁ c₂ => by push_cast; ring)]
  rfl

theorem convex_measure_eq_lem_3864 (k : ℕ →₀ ℤ) : (X.core_arithmetic_le_lem_114 k).up = X.C.core_arithmetic_eq_of_matrix_lem_476 ((X.matrix_linear_eq_lem_7132 k).mem.toLp (PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 k)) := rfl

theorem convex_measure_eq_zero_lem_582 (k k' : ℕ →₀ ℤ) : (X.core_arithmetic_le_lem_114 (k + k')).up = (X.core_arithmetic_le_lem_114 k).up ⊞₂ (X.core_arithmetic_le_lem_114 k').up := by
  rw [convex_measure_eq_lem_3864, convex_measure_eq_lem_3864, convex_measure_eq_lem_3864, ← X.C.convex_measure_eq_lem_2026, ← MemLp.toLp_add]
  congr 1
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (polynomial_rings_eq_lem_3152 k k') x)

theorem convex_measure_eq_zero_lem_562 : (X.core_arithmetic_le_lem_114 0).up = 0 := by
  have h0 : PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 (0 : ℕ →₀ ℤ) = 0 := by
    funext x
    unfold PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16
    exact Finsupp.sum_zero_index
  have hm : MemLp (0 : (ℕ → ℝ) → ℝ) 2 X.C.ν := h0 ▸ (X.matrix_linear_eq_lem_7132 0).mem
  rw [convex_measure_eq_lem_3864, MemLp.toLp_congr _ hm (Filter.Eventually.of_forall fun x => congrFun h0 x), MemLp.toLp_zero,
    X.C.convex_measure_eq_zero_lem_44]

theorem convex_measure_eq_lem_2108 (l n : ℕ) :
    (X.core_arithmetic_le_lem_114 (Finsupp.single l (n : ℤ))).up = (n : ℝ≥0) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) := by
  have matrixLinearDef_1242 : PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 (Finsupp.single l (n : ℤ)) =
      ((n : ℝ≥0) : ℝ) • PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 (Finsupp.single l 1) := by
    funext x
    unfold PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16
    simp [Finsupp.sum_single_index]
  rw [convex_measure_eq_lem_3864, MemLp.toLp_congr _ ((X.matrix_linear_eq_lem_7132 (Finsupp.single l 1)).mem.const_smul ((n : ℝ≥0) : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun matrixLinearDef_1242 x),
    MemLp.toLp_const_smul _ (X.matrix_linear_eq_lem_7132 (Finsupp.single l 1)).mem, X.C.convex_measure_eq_lem_2470, ← convex_measure_eq_lem_3864,
    show X.core_arithmetic_le_lem_114 (Finsupp.single l 1) = X.matrixLinearDef_216 l from rfl, X.matrix_linear_eq_lem_11110]

theorem supp_eq_lem_8 {k : ℕ →₀ ℤ} (hk : ∀ l, 0 ≤ k l) :
    (X.core_arithmetic_le_lem_114 k).up = core_arithmetic_prop_lem_1546 k.support fun l => ((k l).toNat : ℝ≥0) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) := by
  have hL : ∀ L : List ℕ, (X.core_arithmetic_le_lem_114 (L.map fun l => Finsupp.single l (k l)).sum).up =
      (L.map fun l => ((k l).toNat : ℝ≥0) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))).foldr (· ⊞₂ ·) 0 := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.foldr_nil]
      exact convex_measure_eq_zero_lem_562 X
    | cons l L ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [convex_measure_eq_zero_lem_582, ih]
      congr 1
      have hs : Finsupp.single l (k l) = Finsupp.single l (((k l).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (hk l)]
      rw [hs, convex_measure_eq_lem_2108]
  have hk' : k = (k.support.toList.map fun l => Finsupp.single l (k l)).sum := by
    rw [Finset.sum_map_toList]
    exact (Finsupp.sum_single k).symm
  unfold core_arithmetic_prop_lem_1546
  conv_lhs => rw [hk']
  exact hL _

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1608
