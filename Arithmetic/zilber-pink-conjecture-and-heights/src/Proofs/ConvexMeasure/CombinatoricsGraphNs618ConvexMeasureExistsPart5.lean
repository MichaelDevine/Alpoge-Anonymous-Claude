module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodExistsMeasurable
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart55

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {η l : ℝ}

def IsConvexMeasureExistsPred66 (D : ConvexMeasureNs90 W) (η l : ℝ) {j : ℕ} (G : ConvexMeasureNs1340 W j) (G' q : ConvexMeasureNs1340 W (j + 1)) : Prop :=
  ∃ O : ConvexMeasureNs1798 D η l G, O.Lift 1 (convexMeasureDef_566 η l) G' ∧ O.Lift (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) q ∧
    ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, MatrixLinearNs1134 L →
    dist (exp_le_of_measurable_lem W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
theorem matrix_linear_exists_of_submodule_norm_lem (h : ConvexMeasureNs1122 p η l) {j : ℕ} {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G) :
    ∃ G' q, CoreArithmeticNs3170 D η l (j + 1) G' ∧ IsConvexMeasureExistsPred66 D η l G G' q := by
  obtain ⟨O⟩ := convex_measure_eq_lem_6026 h hG
  have hx : O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal)
      (fun E => l.toNNReal • convexMeasureDef_394 G E) := by
    simpa [Set.indicator_univ, Pi.smul_def] using (O.convex_measure_prop_lem_18 h hG).smul h hG l.toNNReal
  obtain ⟨q, hq, -⟩ := O.zmod_exists_of_measurable_lem h hG MeasurableSet.univ (Set.subset_univ _) hx
  have ⟨G', hG', hd⟩ := O.convex_measure_le_lem_590 h hG hq
  exact ⟨_, q, hG'.IsMatrixLinearPropPred h hG, O, hG', hq, hd⟩
structure WittSubspaceNs138 (D : ConvexMeasureNs90 W) (η l : ℝ) where
  G : ∀ j, ConvexMeasureNs1340 W j
  q : ∀ j, ConvexMeasureNs1340 W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, CoreArithmeticNs3170 D η l j (G j)
  step : ∀ j, IsConvexMeasureExistsPred66 D η l (G j) (G (j + 1)) (q j)

theorem tensor_liouville_exists_lem_56 (h : ConvexMeasureNs1122 p η l) : Nonempty (WittSubspaceNs138 D η l) := by
  choose IsCombinatoricsGraphLePred60 q hg hs using fun j G (hG : CoreArithmeticNs3170 D η l j G) => matrix_linear_exists_of_submodule_norm_lem h hG
  let T : ∀ j, {G : ConvexMeasureNs1340 W j // CoreArithmeticNs3170 D η l j G} := fun j =>
    Nat.rec ⟨_, submodule_sum_mem_lem h⟩ (fun j G => ⟨_, hg j _ G.2⟩) j
  exact ⟨⟨fun j => (T j).1, fun j => q j _ (T j).2, rfl, fun j => (T j).2, fun j => hs j _ (T j).2⟩⟩
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
