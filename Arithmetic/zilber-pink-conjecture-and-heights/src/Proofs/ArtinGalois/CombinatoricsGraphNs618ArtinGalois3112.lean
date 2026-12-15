module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart81
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2936
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2652
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois550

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

theorem artin_galois_prop_lem_3112 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ}
    {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834} {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → towerBound → convexMeasureDef_696 w.D ω} (hG : ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W) {k : convexMeasureDef_312} {IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 : WittSubspaceNs122}
    (hk : ∀ γ, convex_measure_eq_lem_1760 k (X γ) = IsArtinGaloisPropPred70 w X pos W γ) (h_eq_hyp_678 : ∀ α, convex_measure_eq_lem_1760 k (W α) = W α)
    (hBX : IsFinrankSubmoduleExistsPred4.Is (fun o α => X (pos α) o)) (h_mem_hyp_3230 : IsExpNormExistsPred16.Is (fun o α => W α o))
    (h_step_hyp_3994 : IsExpNormExistsPred16.IsConvexMeasureLePred66 (fun o γ => X γ o))
    (h_step_hyp_39344 : IsFinrankSubmoduleExistsPred4.IsConvexMeasureLePred66 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    k • IsExpNormExistsPred16.top (w.A.res p.1.P) = IsExpNormExistsPred16.top (w.A.res p.1.P) ∧
    ∃ convexMeasureDef_756 C : (w.A.res p.1.P).M.F, IsArtinGaloisPropPred124 w p W C ∧ convexMeasureDef_756 ⊞₂ C = IsExpNormExistsPred16.top (w.A.res p.1.P) ∧
      norm_integral_eq_of_measurable_lem (IsExpNormExistsPred16.top (w.A.res p.1.P)) ^ 2 - ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤
        tensorLiouvilleDef_126 (IsExpNormExistsPred16.top (w.A.res p.1.P)) C ∧
      FilteredRingGrading.WittSubspacePointsNs4 (IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P)) (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 (w.A.res p.1.P)) convexMeasureDef_756 ∧ FilteredRingGrading.WittSubspacePointsNs4 (IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P)) (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 (w.A.res p.1.P)) (IsExpNormExistsPred16.top (w.A.res p.1.P)) ∧
      dist (k • artinGaloisDef_440 w p X pos t ⊞₂ IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P)) (convexMeasureDef_756 ⊞₂ IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P)) ≤
        Fintype.card κ * (2 * coreArithmeticDef_620 (sc.τ / 4) sc.T) ∧
      0 ≤ tensorLiouvilleDef_126 (IsExpNormExistsPred16.top (w.A.res p.1.P)) (artinGaloisDef_440 w p X pos t) := by
  have hWr : IsExpNormExistsPred16.top (w.A.res p.1.P) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (fun o α => W α o) := by
    unfold WittSubspaceNs122.top IsMvpolyPolyIdealEqZeroPred12
    rw [show Setoid.ker (fun o α => W α o) = IsExpNormExistsPred16.polynomialRingsDef_42 from h_mem_hyp_3230]
  obtain ⟨C, hC, prod_prop_lem, h_step_hyp_16176⟩ := ArtinGaloisNs1840.artin_galois_prop_lem_136 hG hk h_eq_hyp_678 hBX h_mem_hyp_3230 h_step_hyp_3994 h_step_hyp_39344 t ht
  obtain ⟨h₁, h₂⟩ := ArtinGaloisNs1840.artin_galois_prop_lem_62 hG hk h_eq_hyp_678 hBX h_mem_hyp_3230 h_step_hyp_3994 h_step_hyp_39344 t ht
  refine ⟨?_, _, C, hC, prod_prop_lem, h_step_hyp_16176, h₁, h₂, ArtinGaloisNs1840.artin_galois_prop_lem_2652 hG hk h_eq_hyp_678 hBX h_mem_hyp_3230 h_step_hyp_3994 h_step_hyp_39344 t ht,
    ArtinGaloisNs1840.artin_galois_prop_lem_550 hG hk h_eq_hyp_678 hBX h_mem_hyp_3230 h_step_hyp_3994 h_step_hyp_39344 t ht⟩
  rw [hWr, convex_measure_eq_lem_5350 k h_mem_hyp_3230.core_arithmetic_eq_lem_236]
  congr 1
  funext o α
  exact congrFun (h_eq_hyp_678 α) o

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760
