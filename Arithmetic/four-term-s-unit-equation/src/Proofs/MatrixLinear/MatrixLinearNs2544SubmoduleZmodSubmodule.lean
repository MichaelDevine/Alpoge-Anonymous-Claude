module

public import Proofs.MatrixLinear.MatrixLinearNs2544SuppIff18
public import Proofs.ConvexMeasure.MatrixLinearNs2544MatrixEqPred40

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
open CoreArithmeticNs3666 CoreArithmeticNs176 Module
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {G : ConvexMeasureNs1340 W j} (T : TensorLiouvilleNs186 (convexMeasureDef_540 W j) (convexMeasureDef_100 G))

def submoduleZmodSubmoduleDef (ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)) : T.N.F := T.low (zmodZmodDef_114 G ComplexAnalyticNs18)
def submoduleZmodDef_2 (d₀ : ℕ) (ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)) : T.N.F := T.matrixLinearDef_1292.convexMeasureDef_370 (zmodZmodDef_114 G ComplexAnalyticNs18 d₀)
def IsSubmoduleZmodEqPred (D : ConvexMeasureNs90 W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.matrixLinearDef_1292.convexMeasureDef_370 (matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀)

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
  {ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} {d₀ : ℕ}
include h hG

private theorem matrix_linear_eventually_lem_48 (d₀ : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (submoduleZmodDef_2 T d₀ (MatrixLinearNs2008 p d₀)) (IsSubmoduleZmodEqPred T D η l d₀) ∧
    (∀ u, FilteredRingGrading.WittSubspacePointsNs4 (matrixLinearDef_644 G d₀) (matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀) u →
      FilteredRingGrading.WittSubspacePointsNs4 (submoduleZmodDef_2 T d₀ (MatrixLinearNs2008 p d₀)) (IsSubmoduleZmodEqPred T D η l d₀) (T.matrixLinearDef_1292.convexMeasureDef_370 u)) ∧
    ∀ x, ConvexMeasureNs1540 (convexMeasureDef_100 G) x → (∀ᶠ d in atTop, FilteredRingGrading.WittSubspacePointsNs4 (matrixLinearDef_644 G d₀) (matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀) (x d)) →
      FilteredRingGrading.WittSubspacePointsNs4 (submoduleZmodDef_2 T d₀ (MatrixLinearNs2008 p d₀)) (IsSubmoduleZmodEqPred T D η l d₀) (T.low x) :=
  T.tensor_liouville_eventually_lem_72 (supp_ne_zero_lem_6 h hG (supp_eq_zero_lem_10 d₀)).1 ((eventually_ge_atTop d₀).mono fun _ hd =>
    matrix_linear_le_lem_1788 h hG ▸ abs_lt_lem_34 h hG bot_le hd)
theorem matrix_linear_le_lem_1612 (d₀ : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (submoduleZmodDef_2 T d₀ (MatrixLinearNs2008 p d₀)) (IsSubmoduleZmodEqPred T D η l d₀) := (matrix_linear_eventually_lem_48 T h hG d₀).1
theorem matrix_linear_le_lem_444 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) : FilteredRingGrading.WittSubspacePointsNs4 (submoduleZmodDef_2 T d₀ (MatrixLinearNs2008 p d₀)) (IsSubmoduleZmodEqPred T D η l d₀) (submoduleZmodDef_2 T d₀ ComplexAnalyticNs18) :=
  (matrix_linear_eventually_lem_48 T h hG d₀).2.1 _ (abs_lt_lem_34 h hG hB le_rfl)
theorem matrix_linear_eq_zero_lem_1392 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) : FilteredRingGrading.WittSubspacePointsNs4 (submoduleZmodDef_2 T d₀ (MatrixLinearNs2008 p d₀)) (IsSubmoduleZmodEqPred T D η l d₀) (submoduleZmodSubmoduleDef T ComplexAnalyticNs18) :=
  (matrix_linear_eventually_lem_48 T h hG d₀).2.2 _ (matrix_linear_eq_lem_4468 h hG hB) ((eventually_ge_atTop d₀).mono fun _ hd => abs_lt_lem_34 h hG hB hd)
private theorem matrix_linear_eq_zero_lem_88 (d₀ : ℕ) : IsSubmoduleZmodEqPred T D η l d₀ ⊞₂ submoduleZmodDef_2 T d₀ (MatrixLinearNs2008 p d₀) = 0 := (convex_measure_eq_lem_5090 _ _).trans (matrix_linear_le_lem_1612 T h hG d₀)
private theorem matrix_linear_prop_lem_1048 {x : T.N.F} (k : FilteredRingGrading.WittSubspacePointsNs4 (submoduleZmodDef_2 T d₀ (MatrixLinearNs2008 p d₀)) (IsSubmoduleZmodEqPred T D η l d₀) x) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 (IsSubmoduleZmodEqPred T D η l d₀) (submoduleZmodDef_2 T d₀ (MatrixLinearNs2008 p d₀)) x := CoreArithmeticNs3666.ConvexMeasureNs1122.symm (((matrix_linear_le_lem_1612 T h hG d₀).polynomial_rings_iff_lem_330 _).1 k)

theorem matrix_linear_eq_lem_12736 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) :
    T.matrixLinearDef_1292.convexMeasureDef_370 (zmodZmodDef_114 G ComplexAnalyticNs18 d₀ ⊞₂ matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀) = submoduleZmodDef_2 T d₀ ComplexAnalyticNs18 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀ :=
  (T.tensor_liouville_eq_lem_688 ((eventually_ge_atTop d₀).mono fun _ hd => matrix_linear_le_lem_1788 h hG ▸ matrix_linear_eq_lem_2058 h hG bot_le hB hd)).2
theorem matrix_linear_eq_lem_1570 {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.matrixLinearDef_1292.convexMeasureDef_370 (IsMatrixLinearExistsPred62 D η l G φ) = submoduleZmodDef_2 T d₀ (LinearMap.ker φ ⊓ MatrixLinearNs2008 p d₀) ⊞₂ IsSubmoduleZmodEqPred T D η l d₀ := by
  rw [convex_measure_eq_lem_4614 h hG hφ hd, matrixLinearDef_254, matrix_linear_eq_lem_12736 T h hG inf_le_right]

theorem matrix_linear_eq_zero_lem_856 : submoduleZmodSubmoduleDef T ⊥ = 0 := by
  rw [submoduleZmodSubmoduleDef, show zmodZmodDef_114 G ⊥ = convexMeasureDef_100 G from funext fun _ => matrix_linear_le_lem_1788 h hG, T.tensor_liouville_eq_zero_lem_74]
theorem matrix_linear_eq_zero_lem_108 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) : (submoduleZmodSubmoduleDef T ComplexAnalyticNs18).integrable_integral_eq_of_tendsto_lem = 0 :=
  T.tensor_liouville_eq_lem_508 (matrix_linear_eq_lem_4468 h hG hB) ((eventually_ge_atTop d₀).mono fun d hd => by
    rw [← matrix_linear_le_lem_1788 h hG, (matrix_linear_le_lem_966 h hG (hB.trans (supp_iff_lem_18 hd))).1.integrable_integral_eq_of_tendsto_lem, (matrix_linear_le_lem_966 h hG bot_le).1.integrable_integral_eq_of_tendsto_lem, sub_zero])
theorem matrix_linear_le_lem_1854 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) : dist (submoduleZmodSubmoduleDef T ComplexAnalyticNs18) (submoduleZmodSubmoduleDef T h_submodule_hyp_56) ^ 2 = finrankSubmoduleLogDef ComplexAnalyticNs18 h_submodule_hyp_56 := by
  rw [submoduleZmodSubmoduleDef, submoduleZmodSubmoduleDef, T.convex_measure_eq_of_zmod_lem_116 (matrix_linear_eq_lem_4468 h hG hB) (matrix_linear_eq_lem_4468 h hG hB') ((eventually_ge_atTop d₀).mono fun d hd =>
    ⟨matrix_linear_eq_lem_2746 h hG (hB.trans (supp_iff_lem_18 hd)) (hB'.trans (supp_iff_lem_18 hd)),
      sqrt_eq_lem_8 h hG (hB.trans (supp_iff_lem_18 hd)) (hB'.trans (supp_iff_lem_18 hd))⟩), Real.sq_sqrt (zmod_le_lem_102 hB hB')]
theorem finrank_eq_zero_lem_12 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (norm_exists_of_closed_lem : ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 = ⊥) : tensorLiouvilleDef_126 (submoduleZmodSubmoduleDef T ComplexAnalyticNs18) (submoduleZmodSubmoduleDef T h_submodule_hyp_56) = 0 := by
  rw [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← matrix_linear_eq_zero_lem_856 T h hG, matrix_linear_le_lem_1854 T h hG hB bot_le, matrix_linear_le_lem_1854 T h hG hB' bot_le, matrix_linear_le_lem_1854 T h hG hB hB']
  rw [finrankSubmoduleLogDef, finrankSubmoduleLogDef, finrankSubmoduleLogDef, norm_exists_of_closed_lem, inf_bot_eq, inf_bot_eq, finrank_bot]
  ring
theorem matrix_linear_eq_lem_12574 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (norm_exists_of_closed_lem : ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 = ⊥) :
    submoduleZmodSubmoduleDef T ComplexAnalyticNs18 ⊞₂ submoduleZmodSubmoduleDef T h_submodule_hyp_56 = submoduleZmodSubmoduleDef T (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) :=
  T.tensor_liouville_eq_lem_422 (matrix_linear_eq_lem_4468 h hG hB) (matrix_linear_eq_lem_4468 h hG hB') (matrix_linear_eq_lem_4468 h hG (sup_le hB hB'))
    ((eventually_ge_atTop d₀).mono fun d hd => ⟨matrix_linear_eq_lem_2746 h hG (hB.trans (supp_iff_lem_18 hd)) (hB'.trans (supp_iff_lem_18 hd)), by
      rw [(finrank_submodule_log_eq_lem h hG (hB.trans (supp_iff_lem_18 hd)) (hB'.trans (supp_iff_lem_18 hd))).2, norm_exists_of_closed_lem, matrix_linear_le_lem_1788 h hG]⟩)

theorem matrix_linear_eq_lem_2942 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (norm_exists_of_closed_lem : ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 = ⊥) :
    submoduleZmodSubmoduleDef T ComplexAnalyticNs18 ⊞₂ submoduleZmodDef_2 T d₀ h_submodule_hyp_56 = submoduleZmodDef_2 T d₀ (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) := by
  have ev := (eventually_ge_atTop d₀).mono fun d hd => matrix_linear_eq_lem_2452 h hG hB hB' norm_exists_of_closed_lem hd
  have e := ev.mono fun _ hd => hd.1.symm
  rw [submoduleZmodSubmoduleDef, submoduleZmodDef_2, T.tensor_liouville_eq_lem_222 (matrix_linear_eq_lem_4468 h hG hB) ((tensor_liouville_eventually_lem_46 _ _).congr e) (ev.mono fun _ hd => hd.2), submoduleZmodDef_2, T.log_height_finrank_ne_zero_of_mvpoly_poly_lem,
    T.abs_eq_zero_lem_146 (tensor_liouville_eventually_lem_46 _ _) e]
theorem matrix_linear_prop_lem_1962 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (norm_exists_of_closed_lem : ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 = ⊥) (sup : ComplexAnalyticNs18 ⊔ h_submodule_hyp_56 = MatrixLinearNs2008 p d₀) :
    FilteredRingGrading.ConvexMeasureShiftNs (submoduleZmodSubmoduleDef T ComplexAnalyticNs18) (submoduleZmodDef_2 T d₀ h_submodule_hyp_56 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) := by
  rw [FilteredRingGrading.ConvexMeasureShiftNs, ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (matrix_linear_eq_zero_lem_88 T h hG d₀) (matrix_linear_prop_lem_1048 T h hG (matrix_linear_eq_zero_lem_1392 T h hG hB))
    (matrix_linear_prop_lem_1048 T h hG (matrix_linear_le_lem_444 T h hG hB')), matrix_linear_eq_lem_2942 T h hG hB hB' norm_exists_of_closed_lem, sup]
  exact matrix_linear_le_lem_1612 T h hG d₀
theorem matrix_linear_le_lem_2280 (hB : ComplexAnalyticNs18 ≤ h_submodule_hyp_56) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) :
    0 ≤ tensorLiouvilleDef_126 (submoduleZmodSubmoduleDef T ComplexAnalyticNs18) (submoduleZmodDef_2 T d₀ h_submodule_hyp_56 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) := by
  rw [← matrix_linear_eq_lem_12736 T h hG hB']
  refine T.tensor_liouville_le_lem_168 (matrix_linear_eq_lem_4468 h hG (hB.trans hB')) _ ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  rw [← matrix_linear_le_lem_1788 h hG, matrix_linear_eq_zero_lem_358 h hG hB hB' hd, matrix_linear_eq_zero_lem_358 h hG bot_le hB' hd, sub_zero]

private theorem matrix_linear_eq_lem_6836 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) :
    dist (submoduleZmodDef_2 T d₀ ComplexAnalyticNs18) (submoduleZmodDef_2 T d₀ h_submodule_hyp_56) = dist (zmodZmodDef_114 G ComplexAnalyticNs18 d₀) (zmodZmodDef_114 G h_submodule_hyp_56 d₀) ∧
      T.matrixLinearDef_1292.convexMeasureDef_370 (zmodZmodDef_114 G ComplexAnalyticNs18 d₀ ⊞₂ zmodZmodDef_114 G h_submodule_hyp_56 d₀) = submoduleZmodDef_2 T d₀ ComplexAnalyticNs18 ⊞₂ submoduleZmodDef_2 T d₀ h_submodule_hyp_56 :=
  T.tensor_liouville_eq_lem_688 ((eventually_ge_atTop d₀).mono fun _ hd => matrix_linear_eq_lem_7628 h hG hB hB' hd)
theorem matrix_linear_eq_lem_1082 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) :
    dist (submoduleZmodDef_2 T d₀ ComplexAnalyticNs18 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) (submoduleZmodDef_2 T d₀ h_submodule_hyp_56 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) ^ 2 = finrankSubmoduleLogDef ComplexAnalyticNs18 h_submodule_hyp_56 := by
  rw [CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_7224 (matrix_linear_eq_zero_lem_88 T h hG d₀) (matrix_linear_prop_lem_1048 T h hG (matrix_linear_le_lem_444 T h hG hB)) (matrix_linear_prop_lem_1048 T h hG (matrix_linear_le_lem_444 T h hG hB')),
    (matrix_linear_eq_lem_6836 T h hG hB hB').1, sqrt_eq_lem_8 h hG hB hB', Real.sq_sqrt (zmod_le_lem_102 hB hB')]
theorem core_arithmetic_ne_zero_lem_404 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (sup : ComplexAnalyticNs18 ⊔ h_submodule_hyp_56 = MatrixLinearNs2008 p d₀) :
    tensorLiouvilleDef_126 (submoduleZmodDef_2 T d₀ ComplexAnalyticNs18 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) (submoduleZmodDef_2 T d₀ h_submodule_hyp_56 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) = 0 := by
  have : Module.Finite (ZMod p) ComplexAnalyticNs18 := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) h_submodule_hyp_56 := Submodule.finiteDimensional_of_le hB'
  have dim := congrArg (Nat.cast : ℕ → ℝ) (Submodule.finrank_sup_add_finrank_inf_eq ComplexAnalyticNs18 h_submodule_hyp_56)
  have zero : submoduleZmodDef_2 T d₀ (MatrixLinearNs2008 p d₀) ⊞₂ IsSubmoduleZmodEqPred T D η l d₀ = 0 := matrix_linear_le_lem_1612 T h hG d₀
  rw [sup, Nat.cast_add, Nat.cast_add] at dim
  rw [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← zero, matrix_linear_eq_lem_1082 T h hG hB le_rfl, matrix_linear_eq_lem_1082 T h hG hB' le_rfl, matrix_linear_eq_lem_1082 T h hG hB hB', finrankSubmoduleLogDef, finrankSubmoduleLogDef,
    finrankSubmoduleLogDef, inf_eq_left.2 hB, inf_eq_left.2 hB']
  linear_combination Real.log p * dim
theorem matrix_linear_eq_lem_5258 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) :
    (submoduleZmodDef_2 T d₀ ComplexAnalyticNs18 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) ⊞₂ (submoduleZmodDef_2 T d₀ h_submodule_hyp_56 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) =
      T.matrixLinearDef_1292.convexMeasureDef_370 (zmodZmodDef_114 G (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) d₀ ⊞₂ zmodZmodDef_114 G (ComplexAnalyticNs18 ⊓ h_submodule_hyp_56) d₀) ⊞₂ IsSubmoduleZmodEqPred T D η l d₀ ⊞₂ IsSubmoduleZmodEqPred T D η l d₀ := by
  have o := matrix_linear_eq_zero_lem_88 T h hG d₀
  have k := matrix_linear_prop_lem_1048 T h hG (matrix_linear_le_lem_444 T h hG hB)
  have k' := matrix_linear_prop_lem_1048 T h hG (matrix_linear_le_lem_444 T h hG hB')
  rw [← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 o (k.box o (convex_measure_eq_lem_1828 o)) k', convex_measure_eq_lem_5090 _ (submoduleZmodDef_2 T d₀ h_submodule_hyp_56), ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 o k' k,
    convex_measure_eq_lem_5090 (submoduleZmodDef_2 T d₀ h_submodule_hyp_56), ← (matrix_linear_eq_lem_6836 T h hG hB hB').2, (finrank_submodule_log_eq_lem h hG hB hB').2]

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
