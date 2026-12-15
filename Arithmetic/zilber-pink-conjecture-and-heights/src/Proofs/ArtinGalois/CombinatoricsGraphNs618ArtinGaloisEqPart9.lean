module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct284

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2930

variable {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ} {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834}
  {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi'} {h_step_hyp_50238 : L ≃ₐ[ℚ] L} (AbelianHeightsNs314 : ArtinGaloisNs172 I h_step_hyp_50238)

theorem artin_galois_eq_lem_1800 : AbelianHeightsNs314.core_arithmetic_le_lem_22 AbelianHeightsNs314.D.c₀ = AbelianHeightsNs314.val_fld_6180.IsConvexMeasureExistsPred2 X := by
  have hX : AbelianHeightsNs314.D.zmodDef_102 AbelianHeightsNs314.D.c₀ = X x := by
    funext o
    have h0 : AbelianHeightsNs314.D.ul AbelianHeightsNs314.D.c₀ = 0 := AbelianHeightsNs314.D.val_fld_3358
    show coreArithmeticDef_818 _ (AbelianHeightsNs314.D.MatrixLinearNs2022.X o) (AbelianHeightsNs314.D.ul AbelianHeightsNs314.D.c₀ * _) = X x o
    rw [h0, zero_mul, AbelianHeightsNs314.hD.2.2.1]
    funext j
    simp [coreArithmeticDef_818, zmodDef_370]
  show AbelianHeightsNs314.val_fld_6180.IsConvexMeasureExistsPred2 (Function.update X x (AbelianHeightsNs314.D.zmodDef_102 AbelianHeightsNs314.D.c₀)) = AbelianHeightsNs314.val_fld_6180.IsConvexMeasureExistsPred2 X
  rw [hX, Function.update_eq_self]

end ArtinGaloisNs2930

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
