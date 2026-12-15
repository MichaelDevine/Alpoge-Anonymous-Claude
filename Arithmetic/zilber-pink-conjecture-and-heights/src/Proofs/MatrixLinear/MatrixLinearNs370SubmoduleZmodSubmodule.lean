module

public import Proofs.MatrixLinear.CombinatoricsGraphNs618SuppIff18
public import Proofs.ConvexMeasure.MatrixLinearNs2544MatrixEqPred40Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (tensor_liouville_eventually_lem_46)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544

open CoreArithmeticNs3666 CoreArithmeticNs176 Module

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {G : ConvexMeasureNs1340 W j}
  (T : TensorLiouvilleNs186 (convexMeasureDef_540 W j) (convexMeasureDef_100 G))

def submoduleZmodSubmoduleDef (ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)) : T.N.F := T.low (zmodZmodDef_114 G ComplexAnalyticNs18)

def submoduleZmodDef_2 (d₀ : ℕ) (ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)) : T.N.F := T.matrixLinearDef_1292.convexMeasureDef_370 (zmodZmodDef_114 G ComplexAnalyticNs18 d₀)

def IsSubmoduleZmodEqPred (D : ConvexMeasureNs90 W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.matrixLinearDef_1292.convexMeasureDef_370 (matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀)

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
  {ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} {d₀ : ℕ}

include h hG

private theorem matrix_linear_eventually_lem_148 (d₀ : ℕ) :
    ∀ᶠ d in atTop, FilteredRingGrading.WittSubspacePointsNs4 (matrixLinearDef_644 G d₀) (matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀) (convexMeasureDef_100 G d) := by
  filter_upwards [eventually_ge_atTop d₀] with d hd
  simpa only [matrix_linear_le_lem_1788 h hG] using abs_lt_lem_34 h hG (ComplexAnalyticNs18 := ⊥) bot_le hd

theorem matrix_linear_le_lem_1612 (d₀ : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (submoduleZmodDef_2 T d₀ (MatrixLinearNs2008 p d₀)) (IsSubmoduleZmodEqPred T D η l d₀) :=
  (T.tensor_liouville_eventually_lem_72 (supp_ne_zero_lem_6 h hG (supp_eq_zero_lem_10 d₀)).1 (matrix_linear_eventually_lem_148 h hG d₀)).1

theorem matrix_linear_le_lem_444 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) :
    FilteredRingGrading.WittSubspacePointsNs4 (submoduleZmodDef_2 T d₀ (MatrixLinearNs2008 p d₀)) (IsSubmoduleZmodEqPred T D η l d₀) (submoduleZmodDef_2 T d₀ ComplexAnalyticNs18) :=
  (T.tensor_liouville_eventually_lem_72 (supp_ne_zero_lem_6 h hG (supp_eq_zero_lem_10 d₀)).1 (matrix_linear_eventually_lem_148 h hG d₀)).2.1 _ (abs_lt_lem_34 h hG hB le_rfl)

theorem matrix_linear_eq_zero_lem_1392 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) :
    FilteredRingGrading.WittSubspacePointsNs4 (submoduleZmodDef_2 T d₀ (MatrixLinearNs2008 p d₀)) (IsSubmoduleZmodEqPred T D η l d₀) (submoduleZmodSubmoduleDef T ComplexAnalyticNs18) := by
  refine (T.tensor_liouville_eventually_lem_72 (supp_ne_zero_lem_6 h hG (supp_eq_zero_lem_10 d₀)).1 (matrix_linear_eventually_lem_148 h hG d₀)).2.2 _ (matrix_linear_eq_lem_4468 h hG hB) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact abs_lt_lem_34 h hG hB hd

theorem matrix_linear_eq_lem_12736 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) :
    T.matrixLinearDef_1292.convexMeasureDef_370 (zmodZmodDef_114 G ComplexAnalyticNs18 d₀ ⊞₂ matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀) = submoduleZmodDef_2 T d₀ ComplexAnalyticNs18 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀ := by
  refine (T.tensor_liouville_eq_lem_688 ?_).2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  simpa only [matrix_linear_le_lem_1788 h hG] using matrix_linear_eq_lem_2058 h hG (ComplexAnalyticNs18 := ⊥) bot_le hB hd

theorem matrix_linear_eq_lem_1570 {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.matrixLinearDef_1292.convexMeasureDef_370 (IsMatrixLinearExistsPred62 D η l G φ) = submoduleZmodDef_2 T d₀ (LinearMap.ker φ ⊓ MatrixLinearNs2008 p d₀) ⊞₂ IsSubmoduleZmodEqPred T D η l d₀ := by
  rw [convex_measure_eq_lem_4614 h hG hφ hd]
  exact matrix_linear_eq_lem_12736 T h hG inf_le_right

theorem matrix_linear_eq_zero_lem_856 : submoduleZmodSubmoduleDef T ⊥ = 0 := by
  rw [submoduleZmodSubmoduleDef, show zmodZmodDef_114 G ⊥ = convexMeasureDef_100 G from funext fun _ => matrix_linear_le_lem_1788 h hG]
  exact T.tensor_liouville_eq_zero_lem_74

theorem matrix_linear_eq_zero_lem_108 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) : (submoduleZmodSubmoduleDef T ComplexAnalyticNs18).integrable_integral_eq_of_tendsto_lem = 0 := by
  refine T.tensor_liouville_eq_lem_508 (matrix_linear_eq_lem_4468 h hG hB) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have h0 := (matrix_linear_le_lem_966 h hG (ComplexAnalyticNs18 := ⊥) (d := d) bot_le).1; rw [matrix_linear_le_lem_1788 h hG] at h0
  rw [(matrix_linear_le_lem_966 h hG (hB.trans (supp_iff_lem_18 hd))).1.integrable_integral_eq_of_tendsto_lem, h0.integrable_integral_eq_of_tendsto_lem, sub_zero]

theorem matrix_linear_le_lem_1854 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) :
    dist (submoduleZmodSubmoduleDef T ComplexAnalyticNs18) (submoduleZmodSubmoduleDef T h_submodule_hyp_56) ^ 2 = finrankSubmoduleLogDef ComplexAnalyticNs18 h_submodule_hyp_56 := by
  rw [submoduleZmodSubmoduleDef, submoduleZmodSubmoduleDef, T.convex_measure_eq_of_zmod_lem_116 (matrix_linear_eq_lem_4468 h hG hB) (matrix_linear_eq_lem_4468 h hG hB') (r := √(finrankSubmoduleLogDef ComplexAnalyticNs18 h_submodule_hyp_56)) ?_,
    Real.sq_sqrt (zmod_le_lem_102 hB hB')]
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hm := supp_iff_lem_18 (p := p) hd
  exact ⟨matrix_linear_eq_lem_2746 h hG (hB.trans hm) (hB'.trans hm), sqrt_eq_lem_8 h hG (hB.trans hm) (hB'.trans hm)⟩

theorem finrank_eq_zero_lem_12 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (norm_exists_of_closed_lem : ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 = ⊥) :
    tensorLiouvilleDef_126 (submoduleZmodSubmoduleDef T ComplexAnalyticNs18) (submoduleZmodSubmoduleDef T h_submodule_hyp_56) = 0 := by
  have hn : ∀ {B}, B ≤ MatrixLinearNs2008 p d₀ → norm_integral_eq_of_measurable_lem (submoduleZmodSubmoduleDef T B) ^ 2 = finrankSubmoduleLogDef B ⊥ := fun hB => by
    rw [norm_integral_eq_of_measurable_lem, ← matrix_linear_eq_zero_lem_856 T h hG]; exact matrix_linear_le_lem_1854 T h hG hB bot_le
  unfold tensorLiouvilleDef_126
  rw [hn hB, hn hB', matrix_linear_le_lem_1854 T h hG hB hB']
  simp only [finrankSubmoduleLogDef]
  rw [inf_bot_eq, inf_bot_eq, norm_exists_of_closed_lem, finrank_bot]
  push_cast; ring

theorem matrix_linear_eq_lem_12574 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (norm_exists_of_closed_lem : ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 = ⊥) :
    submoduleZmodSubmoduleDef T ComplexAnalyticNs18 ⊞₂ submoduleZmodSubmoduleDef T h_submodule_hyp_56 = submoduleZmodSubmoduleDef T (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) := by
  refine T.tensor_liouville_eq_lem_422 (matrix_linear_eq_lem_4468 h hG hB) (matrix_linear_eq_lem_4468 h hG hB') (matrix_linear_eq_lem_4468 h hG (sup_le hB hB')) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hm := supp_iff_lem_18 (p := p) hd
  exact ⟨matrix_linear_eq_lem_2746 h hG (hB.trans hm) (hB'.trans hm),
    (matrix_linear_eq_lem_2452 h hG (hB.trans hm) (hB'.trans hm) norm_exists_of_closed_lem le_rfl).1⟩

theorem matrix_linear_eq_lem_2942 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (norm_exists_of_closed_lem : ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 = ⊥) :
    submoduleZmodSubmoduleDef T ComplexAnalyticNs18 ⊞₂ submoduleZmodDef_2 T d₀ h_submodule_hyp_56 = submoduleZmodDef_2 T d₀ (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) := by
  have e : ∀ᶠ d in atTop, zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ zmodZmodDef_114 G h_submodule_hyp_56 d₀ = zmodZmodDef_114 G (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) d₀ ⊞₂ convexMeasureDef_100 G d := by
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact (matrix_linear_eq_lem_2452 h hG hB hB' norm_exists_of_closed_lem hd).1
  have ha := (tensor_liouville_eventually_lem_46 (convexMeasureDef_100 G) (zmodZmodDef_114 G (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) d₀)).congr (e.mono fun _ h => h.symm)
  rw [submoduleZmodSubmoduleDef, submoduleZmodDef_2, T.tensor_liouville_eq_lem_222 (matrix_linear_eq_lem_4468 h hG hB) ha ?_, T.abs_eq_zero_lem_146 ha e, ← T.log_height_finrank_ne_zero_of_mvpoly_poly_lem]
  · rfl
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact (matrix_linear_eq_lem_2452 h hG hB hB' norm_exists_of_closed_lem hd).2

theorem matrix_linear_prop_lem_1962 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (norm_exists_of_closed_lem : ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 = ⊥)
    (sup : ComplexAnalyticNs18 ⊔ h_submodule_hyp_56 = MatrixLinearNs2008 p d₀) : FilteredRingGrading.ConvexMeasureShiftNs (submoduleZmodSubmoduleDef T ComplexAnalyticNs18) (submoduleZmodDef_2 T d₀ h_submodule_hyp_56 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) := by
  have o := matrix_linear_le_lem_1612 T h hG d₀; show _ ⊞₂ _ = 0
  rw [← o.symm.convex_measure_eq_lem_1594 (matrix_linear_eq_zero_lem_1392 T h hG hB).symm (matrix_linear_le_lem_444 T h hG hB').symm,
    matrix_linear_eq_lem_2942 T h hG hB hB' norm_exists_of_closed_lem, sup]
  exact o

theorem matrix_linear_le_lem_2280 (hB : ComplexAnalyticNs18 ≤ h_submodule_hyp_56) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) :
    0 ≤ tensorLiouvilleDef_126 (submoduleZmodSubmoduleDef T ComplexAnalyticNs18) (submoduleZmodDef_2 T d₀ h_submodule_hyp_56 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) := by
  rw [← matrix_linear_eq_lem_12736 T h hG hB']
  refine T.tensor_liouville_le_lem_168 (matrix_linear_eq_lem_4468 h hG (hB.trans hB')) _ ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  rw [matrix_linear_eq_zero_lem_358 h hG hB hB' hd, ← matrix_linear_le_lem_1788 h hG, matrix_linear_eq_zero_lem_358 h hG bot_le hB' hd, sub_zero]

theorem matrix_linear_eq_lem_1082 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) :
    dist (submoduleZmodDef_2 T d₀ ComplexAnalyticNs18 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) (submoduleZmodDef_2 T d₀ h_submodule_hyp_56 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) ^ 2 = finrankSubmoduleLogDef ComplexAnalyticNs18 h_submodule_hyp_56 := by
  rw [(matrix_linear_le_lem_1612 T h hG d₀).symm.convex_measure_eq_lem_7224 (matrix_linear_le_lem_444 T h hG hB).symm (matrix_linear_le_lem_444 T h hG hB').symm,
    submoduleZmodDef_2, submoduleZmodDef_2, (T.tensor_liouville_eq_lem_688 (u := zmodZmodDef_114 G ComplexAnalyticNs18 d₀) (u' := zmodZmodDef_114 G h_submodule_hyp_56 d₀) ?_).1, sqrt_eq_lem_8 h hG hB hB',
    Real.sq_sqrt (zmod_le_lem_102 hB hB')]
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact matrix_linear_eq_lem_7628 h hG hB hB' hd

theorem core_arithmetic_ne_zero_lem_404 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (sup : ComplexAnalyticNs18 ⊔ h_submodule_hyp_56 = MatrixLinearNs2008 p d₀) :
    tensorLiouvilleDef_126 (submoduleZmodDef_2 T d₀ ComplexAnalyticNs18 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) (submoduleZmodDef_2 T d₀ h_submodule_hyp_56 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) = 0 := by
  have o := matrix_linear_le_lem_1612 T h hG d₀
  have hn : ∀ {B}, B ≤ MatrixLinearNs2008 p d₀ → norm_integral_eq_of_measurable_lem (submoduleZmodDef_2 T d₀ B ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) ^ 2 = finrankSubmoduleLogDef B (MatrixLinearNs2008 p d₀) :=
    fun hB => by
      rw [norm_integral_eq_of_measurable_lem, ← show submoduleZmodDef_2 T d₀ (MatrixLinearNs2008 p d₀) ⊞₂ IsSubmoduleZmodEqPred T D η l d₀ = 0 from o]
      exact matrix_linear_eq_lem_1082 T h hG hB le_rfl
  unfold tensorLiouvilleDef_126
  rw [hn hB, hn hB', matrix_linear_eq_lem_1082 T h hG hB hB']
  have := Submodule.finiteDimensional_of_le hB; have := Submodule.finiteDimensional_of_le hB'
  have e := Submodule.finrank_sup_add_finrank_inf_eq ComplexAnalyticNs18 h_submodule_hyp_56
  rw [sup] at e
  simp only [finrankSubmoduleLogDef]
  rw [inf_eq_left.2 hB, inf_eq_left.2 hB']
  have e' : (finrank (ZMod p) (MatrixLinearNs2008 p d₀) : ℝ) +
      finrank (ZMod p) (ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)) =
    finrank (ZMod p) ComplexAnalyticNs18 + finrank (ZMod p) h_submodule_hyp_56 := by exact_mod_cast e
  linear_combination (Real.log p) * e'

theorem matrix_linear_eq_lem_5258 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) :
    (submoduleZmodDef_2 T d₀ ComplexAnalyticNs18 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) ⊞₂ (submoduleZmodDef_2 T d₀ h_submodule_hyp_56 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) =
      T.matrixLinearDef_1292.convexMeasureDef_370 (zmodZmodDef_114 G (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) d₀ ⊞₂ zmodZmodDef_114 G (ComplexAnalyticNs18 ⊓ h_submodule_hyp_56) d₀) ⊞₂ IsSubmoduleZmodEqPred T D η l d₀ ⊞₂
        IsSubmoduleZmodEqPred T D η l d₀ := by
  have o := (matrix_linear_le_lem_1612 T h hG d₀).symm
  have kX := (matrix_linear_le_lem_444 T h hG hB).symm; have kY := (matrix_linear_le_lem_444 T h hG hB').symm
  have e : submoduleZmodDef_2 T d₀ h_submodule_hyp_56 ⊞₂ submoduleZmodDef_2 T d₀ ComplexAnalyticNs18 = T.matrixLinearDef_1292.convexMeasureDef_370 (zmodZmodDef_114 G (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) d₀ ⊞₂ zmodZmodDef_114 G (ComplexAnalyticNs18 ⊓ h_submodule_hyp_56) d₀) := by
    rw [convex_measure_eq_lem_5090, ← (finrank_submodule_log_eq_lem h hG hB hB').2]
    refine ((T.tensor_liouville_eq_lem_688 ?_).2).symm
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact matrix_linear_eq_lem_7628 h hG hB hB' hd
  rw [← o.convex_measure_eq_lem_1594 (o.convex_measure_eq_lem_6714 kX o.convex_measure_eq_lem_3640) kY,
    convex_measure_eq_lem_5090 (submoduleZmodDef_2 T d₀ ComplexAnalyticNs18 ⊞₂ IsSubmoduleZmodEqPred T D η l d₀) (submoduleZmodDef_2 T d₀ h_submodule_hyp_56), ← o.convex_measure_eq_lem_1594 kY kX, e]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
