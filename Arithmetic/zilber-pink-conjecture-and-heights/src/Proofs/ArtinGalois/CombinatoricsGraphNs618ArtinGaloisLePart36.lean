module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
import Proofs.ConvexMeasure.IndepFramesSurjective
import Proofs.ConvexMeasure.CombinatoricsGraphNs104ConeConvexMeasureEq
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart65
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart47
import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart13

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

theorem artin_galois_le_lem_1098 (hH : IsExpGaloisExistsPred L) :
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
      tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) (IsExpNormExistsPred16.top (w.A.res p.1.P)) = 0 := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ X pos ω _ W hG k IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 _ _ _ h_mem_hyp_3230 h_step_hyp_3994 _
  haveI : w.W.IsDense := Ext.artin_galois_eq_lem_1964 _
  have hind : Indep (fun o γ => X γ o) (fun o α => W α o) := ConvexMeasureNs344.convex_measure_eq_lem_6820 hG.val_fld_4476
  have hfix : ConvexMeasureConeNs2 (fun o γ => X γ o) (Λ.IsConvexMeasureExistsPred2 X) := by
    intro g' hg
    unfold CombinatoricsGraphNs232.ConvexMeasureNs1988.IsConvexMeasureExistsPred2
    rw [abs_eq_lem_178]
    congr 1
    funext γ
    exact (Λ.fix γ (X γ) ((convex_measure_iff_lem_316.1 hG.val_fld_2108).1 γ)).mono (fun o o' h => congrFun h γ) g' hg
  have h0 : tensorLiouvilleDef_126 (Λ.IsConvexMeasureExistsPred2 X) (IsExpNormExistsPred16.top w.W) = 0 := by
    rw [h_mem_hyp_3230.top]
    exact (convex_measure_eq_zero_lem_106 hind hfix).2
  have hk : FilteredRingGrading.WittSubspacePointsNs4 (IsExpNormExistsPred16.top w.W) (IsExpNormExistsPred16.mvpoly_poly_eq_lem_14 w.W) (Λ.IsConvexMeasureExistsPred2 X) := WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred hfix h_step_hyp_3994)
  have hu : CoreArithmeticNs3832 w.toConvexMeasureReductionNs (IsExpNormExistsPred16.top w.W) := by
    rw [h_mem_hyp_3230.top]
    exact core_arithmetic_eq_lem_18084 h_mem_hyp_3230.core_arithmetic_eq_lem_236
  have hr : FilteredRingGrading.ConvexMeasureShiftNs (w.primeDef_126 p (IsExpNormExistsPred16.top w.W)) (w.primeDef_126 p (IsExpNormExistsPred16.mvpoly_poly_eq_lem_14 w.W)) := by
    simpa using artin_galois_prop_lem_448 w.toConvexMeasureReductionNs p IsExpNormExistsPred16 1
  have h_step_hyp_26672 := (artin_galois_eq_lem_10246 w.toConvexMeasureReductionNs p hu (core_arithmetic_eq_lem_6630 IsExpNormExistsPred16) (WittSubspaceNs122.matrix_linear_eq_lem_3368 IsExpNormExistsPred16) (WittSubspaceNs122.matrix_linear_eq_lem_3368 IsExpNormExistsPred16) hk hr).2.1
  rw [← artin_galois_eq_lem_4882 w.toConvexMeasureReductionNs p IsExpNormExistsPred16, h_step_hyp_26672, h0]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1792
