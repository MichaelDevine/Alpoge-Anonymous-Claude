module

public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodExistsMeasurable
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart11

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {η l : ℝ}

def IsConvexMeasureExistsPred66 (D : ConvexMeasureNs90 W) (η l : ℝ) {j : ℕ} (G : ConvexMeasureNs1340 W j) (G' q : ConvexMeasureNs1340 W (j + 1)) : Prop :=
  ∃ O : ConvexMeasureNs1798 D η l G, O.Lift 1 (convexMeasureDef_566 η l) G' ∧ O.Lift (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) q ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, MatrixLinearNs1134 L →
    dist (exp_le_of_measurable_lem W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
theorem matrix_linear_exists_of_submodule_norm_lem (h : ConvexMeasureNs1122 p η l) {j : ℕ} {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G) :
    ∃ G' q, CoreArithmeticNs3170 D η l (j + 1) G' ∧ IsConvexMeasureExistsPred66 D η l G G' q := by
  obtain ⟨O⟩ := convex_measure_eq_lem_6026 h hG
  have hf : O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal) fun E => l.toNNReal • convexMeasureDef_394 G E := by
    have := (O.convex_measure_prop_lem_18 h hG).smul h hG l.toNNReal
    convert this using 1
    · simp
    · funext μ; simp
  obtain ⟨q, hq, -⟩ := O.zmod_exists_of_measurable_lem h hG MeasurableSet.univ (Set.subset_univ _) hf
  obtain ⟨G', hG', hρ⟩ := O.convex_measure_le_lem_590 h hG hq
  exact ⟨G', q, hG'.IsMatrixLinearPropPred h hG, O, hG', hq, hρ⟩

structure WittSubspaceNs138 (D : ConvexMeasureNs90 W) (η l : ℝ) where
  G : ∀ j, ConvexMeasureNs1340 W j
  q : ∀ j, ConvexMeasureNs1340 W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, CoreArithmeticNs3170 D η l j (G j)
  step : ∀ j, IsConvexMeasureExistsPred66 D η l (G j) (G (j + 1)) (q j)

theorem tensor_liouville_exists_lem_56 (h : ConvexMeasureNs1122 p η l) : Nonempty (WittSubspaceNs138 D η l) := by
  choose IsCombinatoricsGraphLePred60 q hg hs using fun (j : ℕ) (G : {G : ConvexMeasureNs1340 W j // CoreArithmeticNs3170 D η l j G}) => matrix_linear_exists_of_submodule_norm_lem h G.2
  let S : ∀ j, {G : ConvexMeasureNs1340 W j // CoreArithmeticNs3170 D η l j G} := fun j =>
    Nat.rec ⟨fun _ => 0, submodule_sum_mem_lem h⟩ (fun j G => ⟨IsCombinatoricsGraphLePred60 j G, hg j G⟩) j
  exact ⟨⟨fun j => (S j).1, fun j => q j (S j), rfl, fun j => (S j).2, fun j => hs j (S j)⟩⟩

end PlacedTensorLiouville.MatrixLinearNs370
