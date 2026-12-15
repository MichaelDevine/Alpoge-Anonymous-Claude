module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArithArtinGaloisEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618MatrixEq2016
public import Proofs.ConvexMeasure.MatrixLinearNs370DataInj48

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem combinatorics_graph_eq_lem_3636 {A : MatrixLinearNs110} {y : A.M.F} (h : y.integrable_integral_eq_of_tendsto_lem = 0) : y.matrix_linear_eq_lem_3254 = y := by
  have h1 := AnalyticZeroFree.abs_sum_mem_lem_52 y
  rw [h, abs_zero] at h1
  exact dist_eq_zero.1 h1

theorem combinatorics_graph_eq_zero_lem_344 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Γ : Type} {Z : towerBound → Γ} (h : Loc Z) :
    (IsMvpolyPolyIdealEqZeroPred12 W Z).integrable_integral_eq_of_tendsto_lem = 0 :=
  (W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 h)).1

theorem combinatorics_graph_eq_zero_lem_106 {A : MatrixLinearNs110} {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, towerBound → Γ j} (hL : ∀ j, Loc (Z j))
    (t : ι → ℝ≥0) : (coreArithmeticDef_1216 A.toConvexMeasureNs210 Z t).integrable_integral_eq_of_tendsto_lem = 0 := by
  unfold coreArithmeticDef_1216
  rw [AnalyticZeroFree.artin_galois_eq_zero_lem_582]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [FilteredRingGrading.integral_le_lem_12, combinatorics_graph_eq_zero_lem_344 A.toConvexMeasureNs210 (hL j), mul_zero]

theorem log_card_eq_lem_12 {Γ : Type} [Fintype Γ] {Z : towerBound → Γ} (h : MatrixLinearNs1134 Z) : H Z = Real.log (Fintype.card Γ) := by
  unfold H
  rw [finsum_eq_sum_of_fintype]
  simp only [h.2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | hpos
  · simp [h0]
  · have hc : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast hpos
    simp only [Real.negMulLog, one_div, Real.log_inv]
    field_simp

theorem combinatorics_graph_eq_zero_lem_356 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {σ : Type} [Fintype σ] {Γ : σ → Type}
    {Z : ∀ α, towerBound → Γ α} (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) {β α : σ} (coeff_ne_zero_of_val_lem : β ≠ α) {Δ : Type} (f : Γ β → Δ) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (f ∘ Z β)) (IsMvpolyPolyIdealEqZeroPred12 W (Z α)) = 0 := by
  obtain ⟨g, I, hd, h_lin_indep_not_hyp⟩ := IsConvexMeasureExistsPred82.disjoint_exists_lem_48
  have hL : Loc (f ∘ Z β) := (IsConvexMeasureExistsPred82.1 β).comp f
  rw [← convex_measure_eq_lem_3466 g, convex_measure_eq_lem_5350 g hL, convex_measure_eq_lem_5350 g (IsConvexMeasureExistsPred82.1 α)]
  have h1 : DependsOn (convex_measure_eq_lem_1760 g (f ∘ Z β)) (I β : Set CombinatoricsGraphNs16) := fun _ _ hxy => congrArg f (h_lin_indep_not_hyp β hxy)
  exact (convex_measure_eq_zero_lem_1022 (convex_measure_prop_of_disjoint_lem_2 h1 (h_lin_indep_not_hyp α) (hd coeff_ne_zero_of_val_lem))).2

end AnalyticZeroFree
