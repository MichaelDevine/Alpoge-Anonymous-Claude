module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart22

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs794
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι]

def IsMeasurableDisjointAbsExistsPred (p : ℕ) (δ : ℝ) {κ : Type} (f : κ → ℝ → ℝ) (U : ι → Set ℝ) : Prop :=
  (∀ i, MeasurableSet (U i)) ∧ Pairwise (Function.onFun Disjoint U) ∧ (⋃ i, U i) = matrix_linear_eq_lem_80 p ∧
    (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) ∧
    ∀ k i, ∀ μ ∈ U i, ∀ μ' ∈ U i, |f k μ - f k μ'| ≤ δ

theorem MeasurableAbsStruct2 (hW : IsConvexMeasureIffPred8) {δ : ℝ} (hδ : 0 < δ) {κ : Type} [Fintype κ] (f : κ → ℝ → ℝ)
    (hf : ∀ k, Measurable (f k) ∧ ∃ B : ℝ, ∀ μ, |f k μ| ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ), IsMeasurableDisjointAbsExistsPred p δ f U := by
  have h0 : ConvexMeasureNs1910 0 (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  obtain ⟨ι, hι, U, -, -, h_step_hyp_16730, prop_fld_1338, hUc, hlo, -, -, -, -, -, h_step_hyp_39804⟩ :=
    MeasurableDisjointZmodStruct (p := p) hW (n := 0) (a := fun _ => 0) (c := fun _ => 0) (fun _ => h0) (fun _ => h0)
      (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩) hδ f hf
  exact ⟨ι, hι, U, h_step_hyp_16730, prop_fld_1338, hUc, hlo, h_step_hyp_39804⟩

def matrixLinearDef_1294 (n : ℕ) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0) (m : ℕ) (i : ι) : ℝ≥0 :=
  if m < n then ⨅ μ : U i, (A m μ - C m μ) / (μ : ℝ).toNNReal else 0

def IsSumLtPred20 (n : ℕ) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun j μ => C j μ - ∑ m ∈ (Finset.range n).filter (j < ·), sumDef_426 U (matrixLinearDef_1294 n U A C) m μ

end AnalyticZeroFree.Cone.ConvexMeasureNs794
