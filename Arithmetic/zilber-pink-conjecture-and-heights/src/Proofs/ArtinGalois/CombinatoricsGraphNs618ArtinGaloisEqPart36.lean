module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct284
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart28
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart46
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMemPart4
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart6
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2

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

namespace ArtinGaloisNs172

variable {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ} {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834}
  {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi'} {h_step_hyp_50238 : L ≃ₐ[ℚ] L} (AbelianHeightsNs314 : ArtinGaloisNs172 I h_step_hyp_50238)

theorem artin_galois_eq_lem_8732 (v : AbelianHeightsNs314.C) : AbelianHeightsNs314.D.MatrixLinearExpansionNs (AbelianHeightsNs314.D.ul v) (AbelianHeightsNs314.IsSchemesCurvesNeZeroPred v) := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := AbelianHeightsNs314.hD
  refine ⟨w.artinGaloisDef_1058 1 (AbelianHeightsNs314.D.zmodDef_102 v), ArtinGaloisNs380.artin_galois_exists_lem_724 AbelianHeightsNs314 v, ?_,
    ArtinGaloisNs1150.artin_galois_eq_lem_5472 K I.ok I.deriv_norm_eventually_lem AbelianHeightsNs314.hD Λ (AbelianHeightsNs314.D.zmodDef_102 v) (ArtinGaloisNs380.convex_measure_eq_lem_2300 AbelianHeightsNs314 v)⟩
  show card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (AbelianHeightsNs314.D.zmodDef_102 v) o ≠ w.artinGaloisDef_1058 1 AbelianHeightsNs314.D.MatrixLinearNs2022.X o + AbelianHeightsNs314.D.ul v * w.artinGaloisDef_1058 1 (AbelianHeightsNs314.D.MatrixLinearNs2022.U (.inr ())) o) ≤ _
  rw [hXD, hUy]
  exact ArtinGaloisNs1680.artin_galois_ne_lem_128 AbelianHeightsNs314 v

theorem artin_galois_eq_lem_4814 (v : AbelianHeightsNs314.C) : AbelianHeightsNs314.E.MatrixLinearExpansionNs (AbelianHeightsNs314.D.ul v) (AbelianHeightsNs314.core_arithmetic_le_lem_22 v) := by
  obtain ⟨-, -, hXE, -, -, h_step_hyp_63428, -, -⟩ := AbelianHeightsNs314.hE
  have hK := ArtinGaloisNs756.artin_galois_eq_of_inj_lem_18 K AlgebraicNumbers I.ok.2 pos I.matrix_linear_eq_lem_8496
  refine ⟨w.artinGaloisDef_1058 1 (AbelianHeightsNs314.D.zmodDef_102 v), ArtinGaloisNs380.artin_galois_exists_lem_724 AbelianHeightsNs314 v, ?_,
    ArtinGaloisNs1150.artin_galois_eq_lem_5472 K hK I.deriv_norm_eventually_lem AbelianHeightsNs314.hE AbelianHeightsNs314.val_fld_6180 (AbelianHeightsNs314.D.zmodDef_102 v) (ArtinGaloisNs380.convex_measure_eq_lem_2300 AbelianHeightsNs314 v)⟩
  show card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (AbelianHeightsNs314.D.zmodDef_102 v) o ≠ w.artinGaloisDef_1058 1 AbelianHeightsNs314.E.MatrixLinearNs2022.X o + AbelianHeightsNs314.D.ul v * w.artinGaloisDef_1058 1 (AbelianHeightsNs314.E.MatrixLinearNs2022.U (.inr ())) o) ≤ _
  rw [hXE, h_step_hyp_63428]
  exact ArtinGaloisNs1680.artin_galois_ne_lem_128 AbelianHeightsNs314 v

theorem artin_galois_eq_lem_7278 : AbelianHeightsNs314.E.IsFinrankCoeffNatDegExistsPred AbelianHeightsNs314.u' := by
  classical
  obtain ⟨hτ, -⟩ := AbelianHeightsNs314.hE
  have hK := ArtinGaloisNs756.artin_galois_eq_of_inj_lem_18 K AlgebraicNumbers I.ok.2 pos I.matrix_linear_eq_lem_8496
  have ha' := ArtinGaloisNs1218.artin_galois_eq_of_inj_lem_38 pos I.matrix_linear_eq_lem_8496 α₀ x y I.val_fld_2528 I.val_fld_2062 σ (artinGaloisDef_364 K)
  have ha'' : CombinatoricsGraphNs232.artinGaloisDef_306 (Function.update pos α₀ y) σ (artinGaloisDef_364 K) =
      CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K) ∘ Equiv.swap (x, σ) (y, σ) := by
    convert ha'
  have h := ArtinGaloisNs1150.artin_galois_prop_lem_2512 K hK I.deriv_norm_eventually_lem AbelianHeightsNs314.hE ha'' AbelianHeightsNs314.val_fld_3182
  unfold ArtinGaloisNs750.IsFinrankCoeffNatDegExistsPred
  rw [hτ]
  convert h
  rfl

theorem artin_galois_eq_lem_6740 (v : AbelianHeightsNs314.C) : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (AbelianHeightsNs314.IsSchemesCurvesNeZeroPred v)) = norm_integral_eq_of_measurable_lem (w.primeDef_126 p (AbelianHeightsNs314.IsSchemesCurvesNeZeroPred AbelianHeightsNs314.D.c₀)) := by
  obtain ⟨g, hx, -⟩ := ArtinGaloisNs380.artin_galois_eq_lem_5262 AbelianHeightsNs314 v
  have h1 : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (g • Λ.IsConvexMeasureExistsPred2 X)) = norm_integral_eq_of_measurable_lem (g • Λ.IsConvexMeasureExistsPred2 X) := (ConvexMeasureReductionNs.convex_measure_eq_lem_1674 _ _ _).2
  have h2 : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) = norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 X) := (ConvexMeasureReductionNs.convex_measure_eq_lem_1674 _ _ _).2
  rw [hx, ArtinGaloisNs380.artin_galois_eq_lem_1850 AbelianHeightsNs314, h1, h2, ArtinGaloisNs1192.artin_galois_eq_lem_3828]

theorem artin_galois_eq_lem_10364 (v : AbelianHeightsNs314.C) : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (AbelianHeightsNs314.core_arithmetic_le_lem_22 v)) = norm_integral_eq_of_measurable_lem (w.primeDef_126 p (AbelianHeightsNs314.core_arithmetic_le_lem_22 AbelianHeightsNs314.D.c₀)) := by
  obtain ⟨g, -, hu⟩ := ArtinGaloisNs380.artin_galois_eq_lem_5262 AbelianHeightsNs314 v
  have h1 : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (g • AbelianHeightsNs314.val_fld_6180.IsConvexMeasureExistsPred2 X)) = norm_integral_eq_of_measurable_lem (g • AbelianHeightsNs314.val_fld_6180.IsConvexMeasureExistsPred2 X) := (ConvexMeasureReductionNs.convex_measure_eq_lem_1674 _ _ _).2
  have h2 : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (AbelianHeightsNs314.val_fld_6180.IsConvexMeasureExistsPred2 X)) = norm_integral_eq_of_measurable_lem (AbelianHeightsNs314.val_fld_6180.IsConvexMeasureExistsPred2 X) := (ConvexMeasureReductionNs.convex_measure_eq_lem_1674 _ _ _).2
  rw [hu, ArtinGaloisNs380.inj_eq_lem_416 AbelianHeightsNs314, h1, h2, ArtinGaloisNs1192.artin_galois_eq_lem_3828]

theorem integral_eq_lem_164 (v : AbelianHeightsNs314.C) :
    tensorLiouvilleDef_126 (w.primeDef_126 p (AbelianHeightsNs314.IsSchemesCurvesNeZeroPred v)) (w.primeDef_126 p (AbelianHeightsNs314.core_arithmetic_le_lem_22 v)) = tensorLiouvilleDef_126 (w.primeDef_126 p (AbelianHeightsNs314.IsSchemesCurvesNeZeroPred AbelianHeightsNs314.D.c₀)) (w.primeDef_126 p (AbelianHeightsNs314.core_arithmetic_le_lem_22 AbelianHeightsNs314.D.c₀)) := by
  obtain ⟨g, hx, hu⟩ := ArtinGaloisNs380.artin_galois_eq_lem_5262 AbelianHeightsNs314 v
  have hr : ∀ z : w.W.M.F, w.primeDef_126 p (g • z) = g • w.primeDef_126 p z := fun z => ConvexMeasureReductionNs.convex_measure_eq_lem_7158 _ _ g z
  rw [hx, hu, ArtinGaloisNs380.artin_galois_eq_lem_1850 AbelianHeightsNs314, ArtinGaloisNs380.inj_eq_lem_416 AbelianHeightsNs314, hr, hr, convex_measure_eq_lem_3466]

theorem artin_galois_eq_lem_222 : AbelianHeightsNs314.IsSchemesCurvesNeZeroPred AbelianHeightsNs314.D.c₀ = Λ.IsConvexMeasureExistsPred2 X := by
  exact ArtinGaloisNs380.artin_galois_eq_lem_1850 AbelianHeightsNs314

theorem artin_galois_eq_lem_9568 : AbelianHeightsNs314.core_arithmetic_le_lem_22 AbelianHeightsNs314.D.c₀ =
    K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) (K.artin_galois_prop_lem_2710 fun α => I.ok.2 (pos α)) fun α => X (pos α) := by
  rw [ArtinGaloisNs380.inj_eq_lem_416 AbelianHeightsNs314]
  exact AbelianHeightsNs314.prop_fld_98 X (ConvexMeasureNs2178.artin_galois_eq_of_inj_lem_6 AlgebraicNumbers pos I.matrix_linear_eq_lem_8496 X I.deriv_norm_eventually_lem)

theorem artin_galois_eq_lem_5926 : AbelianHeightsNs314.u' = K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (Function.update pos α₀ y α)) (K.artin_galois_prop_lem_2710 fun α => I.ok.2 _)
    fun α => X (Function.update pos α₀ y α) := by
  exact AbelianHeightsNs314.prop_fld_556 X (ConvexMeasureNs2178.artin_galois_eq_of_inj_lem_6 AlgebraicNumbers _ (ArtinGaloisNs380.inj_prop_lem_66 I.matrix_linear_eq_lem_8496 I.val_fld_2062) X I.deriv_norm_eventually_lem)

end ArtinGaloisNs172

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
