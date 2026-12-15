module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois928
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart36
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart18
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart20
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2518
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1454

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3338 (hH : IsExpGaloisExistsPred L) :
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
      FilteredRingGrading.WittSubspacePointsNs4 (IsExpNormExistsPred16.top (w.A.res p.1.P)) (IsExpNormExistsPred16.mvpoly_poly_eq_lem_14 (w.A.res p.1.P)) (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) ∧
        tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) (IsExpNormExistsPred16.top (w.A.res p.1.P)) = 0 ∧
        dist (k • (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X) ⊞₂ IsExpNormExistsPred16.top (w.A.res p.1.P))) (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X) ⊞₂ IsExpNormExistsPred16.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
        k • w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X) = w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 (IsArtinGaloisPropPred70 w X pos W)) ∧
        FilteredRingGrading.WittSubspacePointsNs4 (IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P)) (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 (w.A.res p.1.P)) (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) ∧
        ∀ C, IsArtinGaloisPropPred124 w p W C → 0 ≤ tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) C := by
  obtain ⟨c1, h1⟩ := ArtinGaloisNs1792.artin_galois_le_lem_1512 hH
  obtain ⟨c2, h2⟩ := ArtinGaloisNs1792.artin_galois_le_lem_1098 hH
  obtain ⟨matrix_linear_eq_lem_12938, h3⟩ := ArtinGaloisNs1792.artin_galois_le_lem_3330 hH
  obtain ⟨combinatoricsGraphDef_634, h4⟩ := ArtinGaloisNs1792.artin_galois_le_lem_3266 hH
  obtain ⟨combinatoricsGraphDef_290, h5⟩ := ArtinGaloisNs1792.artin_galois_le_lem_2292 hH
  obtain ⟨polynomial_rings_prop_lem_1164, core_arithmetic_eq_lem_23628⟩ := ArtinGaloisNs1792.artin_galois_le_lem_1622 hH
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164, ?_⟩
  intro c hc cF hcF w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ X pos ω _ W hG k IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 h_step_hyp_880 h_eq_hyp_678 hBX h_mem_hyp_3230 h_step_hyp_3994 h_step_hyp_39344
  exact ⟨h1 c (by omega) cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X pos ω W hG k IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 h_step_hyp_880 h_eq_hyp_678 hBX h_mem_hyp_3230 h_step_hyp_3994 h_step_hyp_39344, h2 c (by omega) cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X pos ω W hG k IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 h_step_hyp_880 h_eq_hyp_678 hBX h_mem_hyp_3230 h_step_hyp_3994 h_step_hyp_39344, h3 c (by omega) cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X pos ω W hG k IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 h_step_hyp_880 h_eq_hyp_678 hBX h_mem_hyp_3230 h_step_hyp_3994 h_step_hyp_39344, h4 c (by omega) cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X pos ω W hG k IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 h_step_hyp_880 h_eq_hyp_678 hBX h_mem_hyp_3230 h_step_hyp_3994 h_step_hyp_39344, h5 c (by omega) cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X pos ω W hG k IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 h_step_hyp_880 h_eq_hyp_678 hBX h_mem_hyp_3230 h_step_hyp_3994 h_step_hyp_39344, core_arithmetic_eq_lem_23628 c (by omega) cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X pos ω W hG k IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 h_step_hyp_880 h_eq_hyp_678 hBX h_mem_hyp_3230 h_step_hyp_3994 h_step_hyp_39344⟩

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760
