module

public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphEqPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1678
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_2582 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ}
    {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834} {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → towerBound → convexMeasureDef_696 w.D ω} (hG : ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W) {IsFinrankSubmoduleExistsPred4 : WittSubspaceNs122} (hBX : IsFinrankSubmoduleExistsPred4.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    coreArithmeticDef_1216 (w.A.res p.1.P) (fun α o => artinGaloisDef_854 p (X (pos α)) o + artinGaloisDef_854 p (W α) o) t ⊞₂ IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P) =
      coreArithmeticDef_1216 (w.A.res p.1.P) (fun α => artinGaloisDef_854 p (W α)) t ⊞₂ IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P) := by
  rw [← ArtinGaloisNs1576.artin_galois_prop_lem_148 hG hBX t _ (Or.inl rfl),
    ← ArtinGaloisNs1576.artin_galois_prop_lem_148 hG hBX t _ (Or.inr rfl), ArtinGaloisNs1576.artin_galois_prop_lem_1368 hG hBX t ht]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1678
