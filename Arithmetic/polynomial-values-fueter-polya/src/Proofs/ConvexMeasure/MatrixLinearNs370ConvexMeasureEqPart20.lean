module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphNs2
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs318CombinatoricsGraphNs442

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}

omit [Infinite K] in
theorem convex_measure_eq_lem_5654 (G : CoreArithmeticNs506 M) (P : ℤ → M.Sub Unit) (anti : Antitone P) (c₁ : ∀ i, IsCompl (P i) (G.core_arithmetic_le_lem_36 i))
    (c₂ : ∀ i, IsCompl (P i) (G.suppSumProdDef (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).matrixLinearDef_58 (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).matrixLinearDef_58 (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K 1 1 n)) ≤ P (j - n)) :
    ∃ S : CoreArithmeticNs3906 M, S.toCoreArithmeticNs506 = G ∧ (∀ i, (G.suppSumProdDef i).matrixLinearDef_58 (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, CombinatoricsGraphNs2 (P i) (G.core_arithmetic_le_lem_36 i) T) → (∀ i, CombinatoricsGraphNs2 (P i) (G.suppSumProdDef (-i)) T) →
        S.CoreArithmeticNs50 T := by
  obtain ⟨U, u, hu⟩ := CombinatoricsGraphNs318.convex_measure_exists_lem_126 G anti c₁ k₁
  obtain ⟨V, v, core_arithmetic_eq_lem_15176⟩ := CombinatoricsGraphNs318.convex_measure_exists_lem_126 G.matrixLinearDef_60 anti (fun i => CombinatoricsGraphNs318.core_arithmetic_eq_lem_8542 G i ▸ c₂ i) fun n j => by
    have : (fun i => convexMeasureDef_578 K (-1) 0 n (-i - 1)) = convexMeasureDef_578 K 1 1 n := funext fun i => by
      simp only [convexMeasureDef_578]
      congr 2
      ring
    rw [CombinatoricsGraphNs318.core_arithmetic_eq_lem_13198, this]
    exact k₂ n j
  have top : ∀ i (l : ℕ), G.matrixLinearDef_60.π (-(i + l) - 1 + l) = G.π i := fun i l => congrArg G.π (by ring)
  refine ⟨⟨G, U, V, u, v, hu.zero, core_arithmetic_eq_lem_15176.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_, fun β i j hij => ?_,
    hu.add, core_arithmetic_eq_lem_15176.add, fun i => ?_⟩, rfl, hu.flag, fun T hT h₁ h₂ => ⟨hT, fun l => ⟨hu.artin_galois_exists_of_submodule_lem T hT h₁ l, ?_⟩⟩⟩
  · simpa only [top, CombinatoricsGraphNs318.core_arithmetic_eq_lem_17190] using core_arithmetic_eq_lem_15176.deg (-(i + l) - 1) l
  · simpa only [top, CombinatoricsGraphNs318.core_arithmetic_eq_lem_17190] using core_arithmetic_eq_lem_15176.low β (-(i + l) - 1) l
  · simpa only [CombinatoricsGraphNs318.core_arithmetic_eq_lem_17190] using core_arithmetic_eq_lem_15176.up β (-i - 1) (-j - 1) (by omega)
  · rw [hu.flag, ← G.sum_le_lem_582, core_arithmetic_eq_lem_15176.flag]
  · exact core_arithmetic_eq_lem_15176.artin_galois_exists_of_submodule_lem T (fun i => hT _) (fun i => CombinatoricsGraphNs318.core_arithmetic_eq_lem_8542 G i ▸ h₂ i) l
end PlacedTensorLiouville.MatrixLinearNs370
