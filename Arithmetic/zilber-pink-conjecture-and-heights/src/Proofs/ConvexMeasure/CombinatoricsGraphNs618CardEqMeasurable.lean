module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MatrixLinear314
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableExists4
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConeAbsLe1556

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

theorem card_eq_of_measurable_lem_2 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    zmodDef_6 p N (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) s =
      (N.card : ℝ≥0) • zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := by
  have h3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hε2 : (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← two_mul, mul_inv_le_iff₀ (by linarith)]
    linarith
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := le_tsub_of_add_le_left hε2
  have prop_fld_734 : (N.card : ℝ≥0)⁻¹ ≤ 1 := le_trans le_self_add hε2
  apply ConvexMeasureNs688.abs_le_lem_1556
  · rw [convex_measure_eq_of_measurable_zmod_lem_6 S hW hU hUI hm hε hE]
    refine (card_le_of_measurable_lem_4 S hW hU hUI hm hk hE s).trans (le_of_eq ?_)
    rw [NNReal.coe_sub prop_fld_734]
    push_cast
    field_simp
    ring
  · exact convex_measure_prop_of_measurable_card_lem_22 S hW hU hUI hm hk hE s

end AnalyticZeroFree.Cone
