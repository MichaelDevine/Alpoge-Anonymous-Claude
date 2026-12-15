module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.GeneralPosition
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

structure ConvexMeasureNs16 {p : ℕ} [Fact p.Prime] (W : primeZmodDef_40 p) (n : ℕ) (h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)) (I₀ : Finset CombinatoricsGraphNs16)
    (N' : Finset (ZMod p)) (η ζ ρ M : ℝ) {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ)
    (sl : Λ → ℤ) (Lv : Λ → towerBound → ℤ) : Prop where
  val_fld_5632 : Nonempty Θ
  val_fld_4728 : Nonempty J
  statement_type_bridge : ∀ j, ((sl (a' j) : ℤ) : ZMod p) = ((sl (a j) : ℤ) : ZMod p)
  edge : ∀ j, Nonempty (ConvexMeasureNs1686 W n (sl (a j)) h_step_hyp_41600 h_zmod_hyp_8 I₀ (Lv (a j)) (Lv (a' j)) η)
  coreArithmeticDef_324 : ∀ θ, ∃ (v : ℤ) (L' : towerBound → ℤ), ((v : ℤ) : ZMod p) = ((sl (ν θ) : ℤ) : ZMod p) ∧
    (Nonempty (ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 I₀ (Lv (ν θ)) L' η) ∨ Nonempty (ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 I₀ L' (Lv (ν θ)) η))
  law : ∀ (f : Λ → ℝ) (C : ℝ), (∀ l, |f l| ≤ C) →
    𝔼 θ, f (ν θ) ≤ 𝔼 j, (f (a j) + f (a' j)) / 2 + C * ζ
  atom : ∀ c : ZMod p, ((Finset.univ.filter fun θ => ((sl (ν θ) : ℤ) : ZMod p) = c).card : ℝ) /
    Fintype.card Θ ≤ ρ
  off : ∀ θ, ((sl (ν θ) : ℤ) : ZMod p) ∉ N'
  prop_fld_622 : ∀ l, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (Lv l)) ≤ M
  prop_fld_172 : ∀ θ, ∃ (v : ℤ) (L' : towerBound → ℤ),
    (((v : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 I₀ (Lv (ν θ)) L' η)) ∨
      (((v + p : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 I₀ L' (Lv (ν θ)) η))

end AnalyticZeroFree.Field.Quantitative.GeneralPosition
