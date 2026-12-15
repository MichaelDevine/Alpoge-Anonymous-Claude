module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

open Classical in
theorem log_card_sum_le_lem {artinGaloisDef_1328 : ℝ} {m0 : ℕ} (hL : CoreArithmeticNs134 h artinGaloisDef_1328 m0) (ν : h.ConvexMeasureNs) {P₁ P₂ : Finset (CoreArithmeticNs226 L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) {MatrixLinearNs1282 y₁ f₁ : h.W.M.F} {δ R₁ m : ℝ} (hδ : 0 < δ)
    (h_le_hyp_14022 : δ ≤ R₁) (IsCoreArithmeticEqPred1338 : h.ConvexMeasureReductionNs2 MatrixLinearNs1282) (polynomial_rings_eq_lem_7266 : h.ConvexMeasureReductionNs2 y₁) (artin_galois_prop_of_ideal_lem_22 : h.ConvexMeasureReductionNs2 f₁) (sum_le_lem_864 : h.ConvexMeasureReductionNs2 (MatrixLinearNs1282 ⊞₂ y₁))
    (idealDef_180 : ConvexMeasureNs1194 MatrixLinearNs1282 δ R₁) (my : ConvexMeasureNs1194 y₁ δ R₁) (supp_coeff_eq_lem_2 : ConvexMeasureNs1194 f₁ δ R₁) (mp : ConvexMeasureNs1194 (MatrixLinearNs1282 ⊞₂ y₁) δ R₁)
    (hE : h.height_2 MatrixLinearNs1282 - m ≤ h.height_2 ((MatrixLinearNs1282 ⊞₂ y₁) ⊞₂ f₁)) :
    0 ≤ m + 2 * (artinGaloisDef_1328 * R₁ * Real.log (2 * R₁ / δ)) - zmodDef_96 ν MatrixLinearNs1282 + h.logSumDef_14 ν y₁ +
      ∑ p ∈ P₁, h.galoisLogCardDef p * (h.norm_iff_lem p).b (MatrixLinearNs1282 ⊞₂ y₁) (ν.n p) +
      (h.height_2 f₁ - ∑ p ∈ P₂, h.galoisLogCardDef p * (h.norm_iff_lem p).b f₁ (ν.n p)) +
      ∑ p ∈ P₂, h.galoisLogCardDef p * (h.norm_iff_lem p).b ((MatrixLinearNs1282 ⊞₂ y₁) ⊞₂ f₁) (ν.n p) := by
  classical
  have h1 := hL.box MatrixLinearNs1282 y₁ δ R₁ hδ h_le_hyp_14022 IsCoreArithmeticEqPred1338 polynomial_rings_eq_lem_7266 idealDef_180 my ν ∅ (by simp)
  have h2 := hL.box (MatrixLinearNs1282 ⊞₂ y₁) f₁ δ R₁ hδ h_le_hyp_14022 sum_le_lem_864 artin_galois_prop_of_ideal_lem_22 mp supp_coeff_eq_lem_2
    (⟨P₂, ν.n, ν.convex_measure_eq_lem_7024⟩ : h.ConvexMeasureNs) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero] at h1 h2
  simp only [ConvexMeasureReductionNs.logSumDef_14, zmodDef_96, hsupp, Finset.sum_union hdisj] at h1 h2 ⊢
  linarith

end AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
