module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart84
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMatrixPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart7
public import Proofs.MatrixLinear.CoreArithmeticBlocksNs2BlocksMatrixEq2208

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs854
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem artin_galois_prop_of_card_sum_lem_2 (S T : h.W.M.Sub Unit) :
    ConvexMeasureNs826.matrixLinearDef_900 ((h.e Unit S).convexMeasureDef_624 (h.e Unit T)) =
      Fintype.card h.D * ∑ᶠ σ : L ≃ₐ[ℚ] L, ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ h.galois_mem_lem_4 σ Unit T) := by
  classical
  have mvpoly_poly_coeff_eq_lem_106 : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
      (A : h.A.M.Sub ι), (A.map t).map s = A.map (s * t) := by
    intro ι κ μ _ _ _ s t A
    apply Subtype.ext
    simp only [CoreArithmeticNs170.Sub.map, polynomial_rings_eq_lem_878, Submodule.map_comp]
  have matrix_linear_le_lem_796 : ∀ {ι : Type} [Fintype ι] {_ : DecidableEq ι} (A : h.A.M.Sub ι),
      A.map (1 : Matrix ι ι ℚ) = A := by
    intro ι _ _ A
    apply Subtype.ext
    simp [CoreArithmeticNs170.Sub.map]
  have hmono : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A B : h.A.M.Sub ι}, A ≤ B →
      A.map t ≤ B.map t := fun _ _ _ hAB => Submodule.map_mono hAB
  have heq : ((h.e Unit S).convexMeasureDef_624 (h.e Unit T)).map (ArtinGaloisNs730.matrixLinearDef_20 h.b) =
      CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.galois_mem_lem_4 σ Unit T) := by
    refine le_antisymm (ArtinGaloisNs730.artin_galois_eq_lem_4116 h S T) ?_
    calc (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.galois_mem_lem_4 σ Unit T))
        = ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.galois_mem_lem_4 σ Unit T)).map
            (ArtinGaloisNs730.matrixDef_114 h.b)).map (ArtinGaloisNs730.matrixLinearDef_20 h.b) := by
          rw [mvpoly_poly_coeff_eq_lem_106, ArtinGaloisNs730.card_eq_lem_598, matrix_linear_le_lem_796]
      _ ≤ _ := hmono _ (ArtinGaloisNs730.artin_galois_le_lem_1794 h S T)
  rw [← CoreArithmeticBlocksNs2.core_arithmetic_eq_of_matrix_lem_612 (ArtinGaloisNs730.matrix_lt_lem_86 h.b) ((h.e Unit S).convexMeasureDef_624 (h.e Unit T)), heq,
    ConvexMeasureNs826.card_sum_eq_lem_26, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => h.card_eq_fld _

end AnalyticZeroFree.Field.ArtinGaloisNs854
