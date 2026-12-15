module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1840
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_550 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ}
    {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834} {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → towerBound → convexMeasureDef_696 w.D ω} (hG : ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W) {k : convexMeasureDef_312} {IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 : WittSubspaceNs122}
    (hk : ∀ γ, convex_measure_eq_lem_1760 k (X γ) = IsArtinGaloisPropPred70 w X pos W γ) (h_eq_hyp_678 : ∀ α, convex_measure_eq_lem_1760 k (W α) = W α)
    (hBX : IsFinrankSubmoduleExistsPred4.Is (fun o α => X (pos α) o)) (h_mem_hyp_3230 : IsExpNormExistsPred16.Is (fun o α => W α o))
    (h_step_hyp_3994 : IsExpNormExistsPred16.IsConvexMeasureLePred66 (fun o γ => X γ o))
    (h_step_hyp_39344 : IsFinrankSubmoduleExistsPred4.IsConvexMeasureLePred66 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    0 ≤ tensorLiouvilleDef_126 (IsExpNormExistsPred16.top (w.A.res p.1.P)) (artinGaloisDef_440 w p X pos t) := by
  have h_le_hyp_4652 : Indep (fun o γ => X γ o) (fun o α => W α o) := (convex_measure_iff_lem_102.1 hG.val_fld_4476).2.2
  have h_abs_hyp_36 : ∀ α, tensorLiouvilleDef_126 (IsExpNormExistsPred16.top (w.A.res p.1.P)) (t α • IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (artinGaloisDef_854 p (X (pos α)))) = 0 := by
    intro α
    have hI : Indep (fun o α => W α o) (artinGaloisDef_854 p (X (pos α))) := by
      refine h_le_hyp_4652.symm.mono (fun _ _ h => h) ?_
      intro o o' h
      have h1 : X (pos α) o = X (pos α) o' := congrFun h (pos α)
      simp only [artinGaloisDef_854, CombinatoricsGraphNs232.artinGaloisDef_1058, h1]
    rw [h_mem_hyp_3230.top, convex_measure_eq_lem_5064, (convex_measure_eq_zero_lem_1022 hI).2, mul_zero]
  have hsum := abs_sum_le_lem_160 (IsExpNormExistsPred16.top (w.A.res p.1.P)) Finset.univ
    (fun α => t α • IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (artinGaloisDef_854 p (X (pos α))))
  simp only [h_abs_hyp_36, Finset.sum_const_zero] at hsum
  simpa [artinGaloisDef_440, coreArithmeticDef_1216] using hsum

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1840
