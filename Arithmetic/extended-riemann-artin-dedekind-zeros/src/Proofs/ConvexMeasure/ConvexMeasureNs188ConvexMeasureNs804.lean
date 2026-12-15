module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {r n : ℕ}

structure ConvexMeasureNs804 (S : WittSubspaceNs1120 D) (n : ℕ) (σ : AbsAbsStruct r) (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) {J : Type}
    (y : J → AbsAbsStruct r) (δ : ℝ) where
  η : CurveReduction p W.M
  convex_measure_eq_lem_2858 : η.ConvexMeasureNs310
  prop_fld_542 : ∀ s : OnePoint (AlgClosureLoc6 p), ConvexMeasureConeNs2 Z (η.convex_measure_eq_lem_120 s)
  zmod_le_fld_6 : ∀ v : Node2, dist (η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (v.IsSubmoduleIffPred p))) (IsAbsZmodPropPred8 S n σ Z v) ≤ δ
  pos : ∀ u : W.M.F, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) η
  neg : ∀ B : WittSubspaceNs122, -sumPrimeDef_8 p n σ - δ ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.mvpoly_poly_eq_lem_14 W)) η
  matrix_linear_le_lem_882 : η.matrix_linear_le_lem_12 ≤ sumPrimeDef_10 p n σ + δ
  gen : ∀ j, ConvexMeasureNs1216 p (y j) → ∀ v : Node2, primePrimeDef_12 p n (y j) σ - δ ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (IsAbsZmodPropPred8 S n (y j) Z v)) η
  con : ∀ j, (∀ (i : Fin r) (l : ℕ), ∀ μ ∈ matrix_linear_eq_lem_80 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y j i.castSucc l μ ≤ y j i.succ l μ + μ.toNNReal) →
    ∀ v : Node2, (v = none → ConvexMeasureNs1216 p (y j)) →
      primeSumPrimeDef p n (y j) σ - δ ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (v.IsSubmoduleIffPred p)) (IsAbsZmodPropPred8 S n (y j) Z v) η

variable (S : WittSubspaceNs1120 D) {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} {σ : AbsAbsStruct r}

def ConvexMeasureNs804.core_arithmetic_prop_of_inj_lem {J J' : Type} {y : J → AbsAbsStruct r} {y' : J' → AbsAbsStruct r} (f : J → J') (hf : ∀ j, y' (f j) = y j)
    {δ δ' : ℝ} (h_step_hyp_10738 : δ' ≤ δ) (c : ConvexMeasureNs804 S n σ Z y' δ') : ConvexMeasureNs804 S n σ Z y δ where
  η := c.η
  convex_measure_eq_lem_2858 := c.convex_measure_eq_lem_2858
  prop_fld_542 := c.prop_fld_542
  zmod_le_fld_6 v := (c.zmod_le_fld_6 v).trans h_step_hyp_10738
  pos := c.pos
  neg B := le_trans (by linarith) (c.neg B)
  matrix_linear_le_lem_882 := c.matrix_linear_le_lem_882.trans (by linarith)
  gen j hj v := by
    have h := c.gen (f j) (by rw [hf]; exact hj) v
    rw [hf] at h
    linarith
  con j hj v core_arithmetic_eq_lem_15176 := by
    have h := c.con (f j) (by rw [hf]; exact hj) v (by rw [hf]; exact core_arithmetic_eq_lem_15176)
    rw [hf] at h
    linarith

end ArtinDedekindLSeries.ConvexMeasureNs188
