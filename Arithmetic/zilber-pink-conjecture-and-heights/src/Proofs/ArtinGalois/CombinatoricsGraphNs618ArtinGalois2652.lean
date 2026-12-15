module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2442
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1540
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart8
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2582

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

theorem artin_galois_prop_lem_2652 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ}
    {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834} {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → towerBound → convexMeasureDef_696 w.D ω} (hG : ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W) {k : convexMeasureDef_312} {IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 : WittSubspaceNs122}
    (hk : ∀ γ, convex_measure_eq_lem_1760 k (X γ) = IsArtinGaloisPropPred70 w X pos W γ) (h_eq_hyp_678 : ∀ α, convex_measure_eq_lem_1760 k (W α) = W α)
    (hBX : IsFinrankSubmoduleExistsPred4.Is (fun o α => X (pos α) o)) (h_mem_hyp_3230 : IsExpNormExistsPred16.Is (fun o α => W α o))
    (h_step_hyp_3994 : IsExpNormExistsPred16.IsConvexMeasureLePred66 (fun o γ => X γ o))
    (h_step_hyp_39344 : IsFinrankSubmoduleExistsPred4.IsConvexMeasureLePred66 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    dist (k • artinGaloisDef_440 w p X pos t ⊞₂ IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P)) 
      (coreArithmeticDef_1216 (w.A.res p.1.P) (fun α => artinGaloisDef_854 p (W α)) t ⊞₂ IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P)) ≤
        Fintype.card κ * (2 * coreArithmeticDef_620 (sc.τ / 4) sc.T) := by
  rw [ArtinGaloisNs1678.artin_galois_prop_lem_2442 hG hk t]
  have prod_prop_lem := ArtinGaloisNs1678.artin_galois_prop_lem_2582 hG hBX t ht
  have hf : 0 ≤ 2 * coreArithmeticDef_620 (sc.τ / 4) sc.T := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  calc _ = dist (coreArithmeticDef_1216 (w.A.res p.1.P) (fun α => artinGaloisDef_854 p (IsArtinGaloisPropPred70 w X pos W (pos α))) t ⊞₂ IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P))
          (coreArithmeticDef_1216 (w.A.res p.1.P) (fun α o => artinGaloisDef_854 p (X (pos α)) o + artinGaloisDef_854 p (W α) o) t ⊞₂ IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P)) := by rw [prod_prop_lem]
    _ ≤ dist (coreArithmeticDef_1216 (w.A.res p.1.P) (fun α => artinGaloisDef_854 p (IsArtinGaloisPropPred70 w X pos W (pos α))) t)
          (coreArithmeticDef_1216 (w.A.res p.1.P) (fun α o => artinGaloisDef_854 p (X (pos α)) o + artinGaloisDef_854 p (W α) o) t) + dist (IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P)) (IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P)) := convex_measure_eq_lem_7224 _ _ _ _
    _ ≤ ∑ α, (t α : ℝ) * (2 * coreArithmeticDef_620 (sc.τ / 4) sc.T) := by
        rw [dist_self, add_zero]
        exact ArtinGaloisNs1678.artin_galois_prop_lem_2204 hG t
    _ ≤ ∑ _α : κ, (1 : ℝ) * (2 * coreArithmeticDef_620 (sc.τ / 4) sc.T) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (by exact_mod_cast ht α) hf
    _ = Fintype.card κ * (2 * coreArithmeticDef_620 (sc.τ / 4) sc.T) := by simp

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1840
