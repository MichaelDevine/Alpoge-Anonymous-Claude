module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart84
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1732
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisCardPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumMem976
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem star (I J : Finset CombinatoricsGraphNs16) (hIJ : Disjoint I J) (S T : h.W.M.Sub Unit)
    (hS : CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F I) Unit S) (hT : CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F J) Unit T) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ h.galois_mem_lem_4 σ Unit T) = Fintype.card h.D * ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 T := by
  have hd : (0 : ℝ) < Fintype.card h.D := by
    haveI : Nonempty h.D := h.b.index_nonempty
    exact_mod_cast Fintype.card_pos
  have h1 := ArtinGaloisNs854.artin_galois_prop_of_card_sum_lem_2 h S T
  have h2 := ConvexMeasureNs808.mvpoly_poly_val_le_lem h.A.prod hIJ (h.e Unit S) (ArtinGaloisNs854.artin_galois_prop_lem_1732 h I S hS) (h.e Unit T)
    (ArtinGaloisNs854.artin_galois_prop_lem_1732 h J T hT)
  rw [h2, h.card_eq_fld, h.card_eq_fld] at h1
  have h3 : (Fintype.card h.D : ℝ) * ∑ᶠ σ : L ≃ₐ[ℚ] L, ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ h.galois_mem_lem_4 σ Unit T) =
      Fintype.card h.D * (Fintype.card h.D * ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 T) := by
    rw [← h1]; ring
  exact mul_left_cancel₀ hd.ne' h3

theorem card_eq_of_disjoint_sum_lem (I J : Finset CombinatoricsGraphNs16) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : h.ConvexMeasureReductionNs2 y) (hu : h.ConvexMeasureReductionNs2 u)
    (hyI : ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F I) Unit (y.step a))
    (h_mem_hyp_2420 : ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, tensorLiouvilleDef_126 y (h.artin_galois_prop_lem_2248 σ u) = Fintype.card h.D * y.integrable_integral_eq_of_tendsto_lem * u.integrable_integral_eq_of_tendsto_lem := by
  exact ArtinGaloisNs854.artin_galois_prop_of_disjoint_card_lem h (fun I J hIJ S T hS hT => h.star I J hIJ S T hS hT) I J hIJ y u hy hu hyI h_mem_hyp_2420

theorem card_eq_of_sum_lem_2 (p : h.W.M.F) (hp : ConvexMeasureConeNs18 p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, tensorLiouvilleDef_126 y (h.artin_galois_prop_lem_2248 σ p) = Fintype.card h.D * y.integrable_integral_eq_of_tendsto_lem * p.integrable_integral_eq_of_tendsto_lem := by
  exact ArtinGaloisNs854.artin_galois_prop_of_disjoint_card_lem_2 h (fun I J hIJ y u hy hu hyI h_mem_hyp_2420 => h.card_eq_of_disjoint_sum_lem I J hIJ y u hy hu hyI h_mem_hyp_2420) p hp y

end Ext

end AnalyticZeroFree.Field
