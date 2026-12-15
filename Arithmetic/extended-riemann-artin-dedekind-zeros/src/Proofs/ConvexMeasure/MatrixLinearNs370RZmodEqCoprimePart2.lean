module

public import Proofs.ConvexMeasure.MatrixLinearNs370RealTendstoZmodEventuallyPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370CoeffSum16Part2
import Proofs.CoreArithmetic.CoreArithmeticNs570CoreArithmeticEqPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370

section R
variable {p : ℕ} [Fact p.Prime]
theorem zmod_eq_of_coprime_lem (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hpos : 0 < convexMeasureDef_200 (fun _ => a) (zmodDef_28 p) f g) :
    coeffDef_78 f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      coeffDef_78 f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) :=
  CoreArithmeticNs570.zmod_eq_of_coprime_lem_10 hp ha h hpos
variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)
theorem card_lt_lem_54 (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) :
    (zmodZmodDef_264 N ω : ℝ) = N.card * ω - 2 ∧ (0 < zmodZmodDef_264 N ω → val_exists_lem N ω = id) := by
  have hd := CoreArithmeticNs570.card_le_lem_454 N ω h₁ h₂
  refine ⟨hd, fun h0 => (CoreArithmeticNs570.card_eq_lem_444 N ω ?_).2⟩
  have hω : (ω : ℝ) ≤ 1 := h₂
  rw [min_eq_left (by linarith)]
  linarith [NNReal.coe_pos.2 h0]

theorem convex_measure_lt_of_card_lem (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) :
    (zmodZmodDef_264 N ω : ℝ) = 4 - 3 * ω ∧ (0 < zmodZmodDef_264 N ω → val_exists_lem N ω = id) := by
  have hd := CoreArithmeticNs570.core_arithmetic_le_of_card_lem_10 N ω h3 h₁ h₂
  refine ⟨hd, fun h0 => (CoreArithmeticNs570.card_eq_lem_444 N ω ?_).2⟩
  have hω : (1 : ℝ) ≤ ω := h₁
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith [NNReal.coe_pos.2 h0]

theorem convex_measure_le_of_card_lem_2 (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) :
    5 * zmodZmodDef_264 N ω ≤ 3 * ω := by
  rw [← NNReal.coe_le_coe]
  push_cast
  linarith [CoreArithmeticNs570.core_arithmetic_le_of_card_lem_20 N ω h3 h]

theorem zmod_eq_lem_354 (hp : 7 ≤ p) (h : 0 < zmodZmodDef_264 (zmodDef_28 p) ω) :
    val_exists_lem (zmodDef_28 p) ω ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      val_exists_lem (zmodDef_28 p) ω ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  obtain ⟨a, f, g, ha, hc, hg, core_arithmetic_eq_lem_15176⟩ := CoreArithmeticNs570.coprime_zmod_exists_lem_2 (zmodDef_28 p) ω h
  exact core_arithmetic_eq_lem_15176 ▸ zmod_eq_of_coprime_lem hp ha hc hg

end R

end PlacedTensorLiouville.MatrixLinearNs370
