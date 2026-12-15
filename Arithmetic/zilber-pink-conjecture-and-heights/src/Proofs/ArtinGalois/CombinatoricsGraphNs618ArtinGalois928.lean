module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart47
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart41
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart13
public import Proofs.CoreArithmetic.ConvexMeasureShiftNsWittSubspaceEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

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

theorem artin_galois_prop_lem_928 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Ξ h_step_hyp_16826 : W.M.F} (h_step_hyp_60028 : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (u i)) : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (core_arithmetic_prop_lem_1546 s u) := by
  apply FilteredRingGrading.ConvexMeasureShiftNs.matrix_linear_prop_lem_2440 h_step_hyp_60028
  have h₁ := abs_sum_le_lem_160 Ξ s u
  have h₂ := abs_sum_le_lem_160 h_step_hyp_16826 s u
  have h₀ : ∑ i ∈ s, (tensorLiouvilleDef_126 Ξ (u i) + tensorLiouvilleDef_126 h_step_hyp_16826 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [convex_measure_eq_lem_500 Ξ, convex_measure_eq_lem_500 h_step_hyp_16826]; exact FilteredRingGrading.ConvexMeasureShiftNs.matrix_linear_eq_of_matrix_lem_4 h_step_hyp_60028 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 s u) Ξ, convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 s u) h_step_hyp_16826]
  linarith

theorem artin_galois_le_lem_1512 (hH : IsExpGaloisExistsPred L) :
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
      FilteredRingGrading.WittSubspacePointsNs4 (IsExpNormExistsPred16.top (w.A.res p.1.P)) (IsExpNormExistsPred16.mvpoly_poly_eq_lem_14 (w.A.res p.1.P)) (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ X pos ω _ W hG k IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 _ _ _ h_mem_hyp_3230 h_step_hyp_3994 _
  haveI : w.W.IsDense := w.toConvexMeasureReductionNs.artin_galois_eq_lem_1964
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (IsExpNormExistsPred16.top w.W) (IsExpNormExistsPred16.mvpoly_poly_eq_lem_14 w.W) := artin_galois_eq_lem_10388 w.toConvexMeasureReductionNs IsExpNormExistsPred16
  have h_det_hyp_82 : ∀ γ, MatrixLinearNs1134 (X γ) := (convex_measure_iff_lem_316.mp hG.val_fld_2108).1
  have core_arithmetic_le_lem_6836 : ∀ γ ∈ (Finset.univ : Finset ν),
      FilteredRingGrading.WittSubspacePointsNs4 (IsExpNormExistsPred16.top w.W) (IsExpNormExistsPred16.mvpoly_poly_eq_lem_14 w.W) (Λ.part γ (X γ)) := by
    intro γ _
    have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (X γ) (fun o γ' => X γ' o) := fun o o' h => congrFun h γ
    have hfix : ConvexMeasureConeNs2 (fun o γ' => X γ' o) (Λ.part γ (X γ)) := ConvexMeasureConeNs2.mono (Λ.fix γ (X γ) (h_det_hyp_82 γ)) h_eq_hyp_9734
    exact (convex_measure_eq_lem_5446 w.toConvexMeasureReductionNs IsExpNormExistsPred16 (Λ.coreArithmeticDef_824 γ (X γ) (h_det_hyp_82 γ)) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred hfix h_step_hyp_3994)).1
  have hy : FilteredRingGrading.WittSubspacePointsNs4 (IsExpNormExistsPred16.top w.W) (IsExpNormExistsPred16.mvpoly_poly_eq_lem_14 w.W) (Λ.IsConvexMeasureExistsPred2 X) := artin_galois_prop_lem_928 h_eq_hyp_3362 Finset.univ core_arithmetic_le_lem_6836
  have htop : IsExpNormExistsPred16.top w.W = IsMvpolyPolyIdealEqZeroPred12 w.W (fun o α => W α o) := by
    have hB' : Setoid.ker (fun o α => W α o) = IsExpNormExistsPred16.polynomialRingsDef_42 := h_mem_hyp_3230
    unfold IsMvpolyPolyIdealEqZeroPred12 WittSubspaceNs122.top
    rw [hB']
  have hu : CoreArithmeticNs3832 w.toConvexMeasureReductionNs (IsExpNormExistsPred16.top w.W) := by
    rw [htop]
    exact core_arithmetic_eq_lem_18084 h_mem_hyp_3230.core_arithmetic_eq_lem_236
  have hu' : CoreArithmeticNs3832 w.toConvexMeasureReductionNs (IsExpNormExistsPred16.mvpoly_poly_eq_lem_14 w.W) := core_arithmetic_eq_lem_6630 IsExpNormExistsPred16
  have hr : FilteredRingGrading.ConvexMeasureShiftNs (w.primeDef_126 p (IsExpNormExistsPred16.top w.W)) (w.primeDef_126 p (IsExpNormExistsPred16.mvpoly_poly_eq_lem_14 w.W)) := by
    simpa only [one_smul] using artin_galois_prop_lem_448 w.toConvexMeasureReductionNs p IsExpNormExistsPred16 1
  have hk := (artin_galois_eq_lem_10246 w.toConvexMeasureReductionNs p hu hu' h_eq_hyp_3362 h_eq_hyp_3362 hy hr).1
  rwa [artin_galois_eq_lem_4882 w.toConvexMeasureReductionNs p IsExpNormExistsPred16, artin_galois_eq_lem_5518 w.toConvexMeasureReductionNs p IsExpNormExistsPred16] at hk

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1792
