module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1792
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3266 (hH : IsExpGaloisExistsPred L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834)
      (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → towerBound → convexMeasureDef_696 w.D ω),
      ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W →
    ∀ (k : convexMeasureDef_312) (IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 : WittSubspaceNs122), (∀ γ, convex_measure_eq_lem_1760 k (X γ) = IsArtinGaloisPropPred70 w X pos W γ) → (∀ α, convex_measure_eq_lem_1760 k (W α) = W α) →
      IsFinrankSubmoduleExistsPred4.Is (fun o α => X (pos α) o) → IsExpNormExistsPred16.Is (fun o α => W α o) → IsExpNormExistsPred16.IsConvexMeasureLePred66 (fun o γ => X γ o) →
      IsFinrankSubmoduleExistsPred4.IsConvexMeasureLePred66 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      k • w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X) = w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 (IsArtinGaloisPropPred70 w X pos W)) := by
  classical
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ X pos ω _ W hG k IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 h_step_hyp_880 h_eq_hyp_678 _ _ _ _
  have h_det_hyp_82 : ∀ γ, MatrixLinearNs1134 (X γ) := (convex_measure_iff_lem_316.mp hG.val_fld_2108).1
  have core_arithmetic_eq_lem_15176 : k • Λ.IsConvexMeasureExistsPred2 X = Λ.IsConvexMeasureExistsPred2 (IsArtinGaloisPropPred70 w X pos W) := by
    simp only [CombinatoricsGraphNs232.ConvexMeasureNs1988.IsConvexMeasureExistsPred2, abs_eq_lem_178]
    congr 1
    funext γ
    rw [Λ.eqv γ k (X γ) (h_det_hyp_82 γ), h_step_hyp_880 γ]
  rw [← core_arithmetic_eq_lem_15176, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureReductionNs.convex_measure_eq_lem_7158]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1792
