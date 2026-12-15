module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphNs2Part2
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs318CombinatoricsGraphNs442Part2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}

omit [Infinite K] in
theorem convex_measure_eq_lem_5654 (G : CoreArithmeticNs506 M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (c₁ : ∀ i, IsCompl (P i) (G.core_arithmetic_le_lem_36 i))
    (c₂ : ∀ i, IsCompl (P i) (G.suppSumProdDef (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).matrixLinearDef_58 (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).matrixLinearDef_58 (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K 1 1 n)) ≤ P (j - n)) :
    ∃ S : CoreArithmeticNs3906 M, S.toCoreArithmeticNs506 = G ∧ (∀ i, (G.suppSumProdDef i).matrixLinearDef_58 (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, CombinatoricsGraphNs2 (P i) (G.core_arithmetic_le_lem_36 i) T) →
        (∀ i, CombinatoricsGraphNs2 (P i) (G.suppSumProdDef (-i)) T) → S.CoreArithmeticNs50 T := by
  have hl : ∀ i, G.matrixLinearDef_60.core_arithmetic_le_lem_36 i = G.suppSumProdDef (-i) := CombinatoricsGraphNs318.core_arithmetic_eq_lem_8542 G
  obtain ⟨U, u, hu⟩ := CombinatoricsGraphNs318.convex_measure_exists_lem_126 G anti c₁ k₁
  obtain ⟨V, v, core_arithmetic_eq_lem_15176⟩ := CombinatoricsGraphNs318.convex_measure_exists_lem_126 G.matrixLinearDef_60 anti (fun i => hl i ▸ c₂ i) fun n j => by
    rw [CombinatoricsGraphNs318.core_arithmetic_eq_lem_13198]; convert k₂ n j using 4; simp only [convexMeasureDef_578]; ring_nf
  refine ⟨⟨G, U, V, u, v, hu.zero, core_arithmetic_eq_lem_15176.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_,
    fun β i j h => ?_, hu.add, core_arithmetic_eq_lem_15176.add, fun i => by rw [hu.flag, ← G.sum_le_lem_582, core_arithmetic_eq_lem_15176.flag]⟩, rfl, hu.flag,
    fun T hπ h₁ h₂ => ⟨hπ, fun l => ⟨hu.artin_galois_exists_of_submodule_lem T hπ h₁ l, core_arithmetic_eq_lem_15176.artin_galois_exists_of_submodule_lem T (fun _ => hπ _) (hl · ▸ h₂ _) l⟩⟩⟩
  · have := core_arithmetic_eq_lem_15176.deg (-i - l - 1) l; dsimp only [CoreArithmeticNs506.matrixLinearDef_60] at this; ring_nf at this ⊢; exact this
  · have := core_arithmetic_eq_lem_15176.low β (-i - l - 1) l; dsimp only [CoreArithmeticNs506.matrixLinearDef_60] at this; ring_nf at this ⊢; exact this
  · have := core_arithmetic_eq_lem_15176.up β (-i - 1) (-j - 1) (by omega); dsimp only [CoreArithmeticNs506.matrixLinearDef_60] at this; ring_nf at this
    exact this

end PlacedTensorLiouville.MatrixLinearNs370
