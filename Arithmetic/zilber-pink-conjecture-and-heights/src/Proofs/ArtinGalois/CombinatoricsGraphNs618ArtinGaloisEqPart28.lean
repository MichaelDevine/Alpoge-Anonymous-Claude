module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct284
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart3
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs172.ArtinGaloisNs380

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
  AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ} {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834}
  {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi'} {h_step_hyp_50238 : L ≃ₐ[ℚ] L} (AbelianHeightsNs314 : ArtinGaloisNs172 I h_step_hyp_50238)

theorem artin_galois_eq_lem_4068 (v : AbelianHeightsNs314.C) : ∃ g : convexMeasureDef_312, ∀ γ, convex_measure_eq_lem_1760 g (X γ) = Function.update X x (AbelianHeightsNs314.D.zmodDef_102 v) γ := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := AbelianHeightsNs314.hD
  obtain ⟨g, hg1, hg2⟩ := ArtinGaloisNs1192.artin_galois_ne_lem_122 w X I.deriv_norm_eventually_lem I.hxy (AbelianHeightsNs314.D.ul v)
  refine ⟨g, fun γ => ?_⟩
  rcases eq_or_ne γ x with rfl | hγ
  · rw [Function.update_self, hg1]
    (simp only [ArtinGaloisNs750.zmodDef_102, ArtinGaloisNs750.Y, hXD, hUy]) <;> rfl
  · rw [Function.update_of_ne hγ, hg2 γ hγ]

theorem convex_measure_eq_lem_2300 (v : AbelianHeightsNs314.C) : MatrixLinearNs1134 (AbelianHeightsNs314.D.zmodDef_102 v) := by
  obtain ⟨g, hg⟩ := artin_galois_eq_lem_4068 AbelianHeightsNs314 v
  have h := MatrixLinearNs1134.convex_measure_eq_lem_1760 (ArtinGaloisNs1192.artin_galois_prop_lem_1966 w X I.deriv_norm_eventually_lem x) g
  rwa [hg, Function.update_self] at h

theorem artin_galois_exists_lem_724 (v : AbelianHeightsNs314.C) : Loc (w.artinGaloisDef_1058 1 (AbelianHeightsNs314.D.zmodDef_102 v)) := (convex_measure_eq_lem_2300 AbelianHeightsNs314 v).1.comp (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1))

theorem artin_galois_eq_lem_5262 (v : AbelianHeightsNs314.C) : ∃ g : convexMeasureDef_312, AbelianHeightsNs314.IsSchemesCurvesNeZeroPred v = g • Λ.IsConvexMeasureExistsPred2 X ∧ AbelianHeightsNs314.core_arithmetic_le_lem_22 v = g • AbelianHeightsNs314.val_fld_6180.IsConvexMeasureExistsPred2 X := by
  obtain ⟨g, hg⟩ := artin_galois_eq_lem_4068 AbelianHeightsNs314 v
  exact ⟨g, (ArtinGaloisNs2788.matrix_linear_exists_lem_1284 Λ X _ (ArtinGaloisNs1192.artin_galois_prop_lem_1966 w X I.deriv_norm_eventually_lem) g hg).symm,
    (ArtinGaloisNs2788.matrix_linear_exists_lem_1284 AbelianHeightsNs314.val_fld_6180 X _ (ArtinGaloisNs1192.artin_galois_prop_lem_1966 w X I.deriv_norm_eventually_lem) g hg).symm⟩

theorem artin_galois_eq_lem_7242 : AbelianHeightsNs314.D.zmodDef_102 AbelianHeightsNs314.D.c₀ = X x := by
  obtain ⟨-, -, hXD, -⟩ := AbelianHeightsNs314.hD
  funext o
  simp [ArtinGaloisNs750.zmodDef_102, AbelianHeightsNs314.D.val_fld_3358, hXD, coreArithmeticDef_818, AnalyticZeroFree.Field.core_arithmetic_eq_zero_lem_828]

theorem artin_galois_eq_lem_1850 : AbelianHeightsNs314.IsSchemesCurvesNeZeroPred AbelianHeightsNs314.D.c₀ = Λ.IsConvexMeasureExistsPred2 X := by
  unfold ArtinGaloisNs172.IsSchemesCurvesNeZeroPred
  rw [artin_galois_eq_lem_7242, Function.update_eq_self]

theorem inj_eq_lem_416 : AbelianHeightsNs314.core_arithmetic_le_lem_22 AbelianHeightsNs314.D.c₀ = AbelianHeightsNs314.val_fld_6180.IsConvexMeasureExistsPred2 X := by
  unfold ArtinGaloisNs172.core_arithmetic_le_lem_22
  rw [artin_galois_eq_lem_7242, Function.update_eq_self]

theorem inj_prop_lem_66 (hpos : Function.Injective pos) (hy : y ∉ Set.range pos) :
    Function.Injective (Function.update pos α₀ y) := by
  intro a b hab
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
    exact absurd ⟨b, hab.symm⟩ hy
  · rw [hb, Function.update_of_ne ha, Function.update_self] at hab
    exact absurd ⟨a, hab⟩ hy
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact hpos hab

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs172.ArtinGaloisNs380
