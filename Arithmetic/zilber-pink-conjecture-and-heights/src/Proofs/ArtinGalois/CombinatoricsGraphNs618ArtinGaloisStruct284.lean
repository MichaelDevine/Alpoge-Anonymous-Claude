module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisCardPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearExpansion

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

structure ArtinGaloisStruct284 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) {ν : Type} [Fintype ν] [DecidableEq ν]
    (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834)
    (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) : Prop where
  prop_fld_2132 : matrix_linear_eq_lem_3834 ≤ (sc.T ^ 5)⁻¹
  ok : K.IsArtinGaloisPropPred120 AlgebraicNumbers a
  card : (Fintype.card ν : ℝ) ≤ val_fld_3224 ^ 4
  deriv_norm_eventually_lem : MatrixLinearNs1134 (fun o γ => X γ o)
  tot_deg_le_lem_52 : norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 X) ^ 2 ≤ val_fld_3224 ^ 6
  hxy : x ≠ y
  hσ : σ ≠ 1
  convex_measure_le_lem_1784 : g.β ≤ lo
  lo_le : lo ≤ hi
  sum_le_lem_802 : hi ≤ g.β * val_fld_3224 ^ 2
  val_fld_1412 : K.SchemesCurvesNs40 (AlgebraicNumbers x)
  val_fld_4378 : K.SchemesCurvesNs40 (AlgebraicNumbers y)
  ratio : (AlgebraicNumbers y : ℝ) * K.Γ ≤ AlgebraicNumbers x
  matrix_linear_eq_lem_8496 : Function.Injective pos
  prop_fld_2228 : ∀ α, K.SchemesCurvesNs40 (AlgebraicNumbers (pos α))
  val_fld_2528 : pos α₀ = x
  val_fld_2062 : y ∉ Set.range pos
  prop_fld_2060 : ∀ m μ, (IsLogExpNeZeroPred g (K.iA α₀) (artinGaloisDef_1616 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi'

abbrev artinGaloisDef_364 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) : κ → ℕ → ℝ → ℝ≥0 :=
  fun α => IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)

structure ArtinGaloisNs172 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
    {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ} {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834}
    {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
    (I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi') (h_step_hyp_50238 : L ≃ₐ[ℚ] L) where
  C : Type
  [polynomial_rings_eq_lem_3538 : Fintype C]
  [discrDef_14 : DecidableEq C]
  card_fld_4 : Fintype.card C = artinGaloisDef_310 p ^ artinGaloisDef_1386 p
  D : ArtinGaloisNs750 w sc g c (CoreArithmeticNs706 x y) (ArtinGaloisStruct256 w AlgebraicNumbers x y) (convexMeasureDef_696 w.D (AlgebraicNumbers y)) (AlgebraicNumbers x) (coreArithmeticDef_1582 AlgebraicNumbers x y) C p
  hD : IsArtinGaloisPropPred126 x y I.hxy X a h_step_hyp_50238 g.β D.MatrixLinearNs2022
  E : ArtinGaloisNs750 w sc g c (CoreArithmeticNs706 x y) (ArtinGaloisStruct256 w AlgebraicNumbers x y) (convexMeasureDef_696 w.D (AlgebraicNumbers y)) (AlgebraicNumbers x) (coreArithmeticDef_1582 AlgebraicNumbers x y) C p
  hE : IsArtinGaloisPropPred126 x y I.hxy X (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K)) σ lo E.MatrixLinearNs2022
  val_fld_5774 : E.c₀ = D.c₀
  val_fld_4746 : E.ul = D.ul
  val_fld_6180 : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K)) (sc.T ^ 5)⁻¹
  prop_fld_98 : ∀ X' : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ), MatrixLinearNs1134 (fun t α => X' (pos α) t) →
    val_fld_6180.IsConvexMeasureExistsPred2 X' = K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) (K.artin_galois_prop_lem_2710 fun α => I.ok.2 (pos α)) fun α => X' (pos α)
  h_step_hyp_34714 : ∀ γ, γ ∉ Set.range pos → val_fld_6180.part γ = 0
  val_fld_3182 : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers (CombinatoricsGraphNs232.artinGaloisDef_306 (Function.update pos α₀ y) σ (artinGaloisDef_364 K)) (sc.T ^ 5)⁻¹
  prop_fld_556 : ∀ X' : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ), MatrixLinearNs1134 (fun t α => X' (Function.update pos α₀ y α) t) →
    val_fld_3182.IsConvexMeasureExistsPred2 X' = K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (Function.update pos α₀ y α)) (K.artin_galois_prop_lem_2710 fun α => I.ok.2 _)
      fun α => X' (Function.update pos α₀ y α)
  prop_fld_1364 : ∀ γ, γ ∉ Set.range (Function.update pos α₀ y) → val_fld_3182.part γ = 0

attribute [instance] ArtinGaloisNs172.polynomial_rings_eq_lem_3538 ArtinGaloisNs172.discrDef_14

namespace ArtinGaloisNs172

variable {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ} {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834}
  {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi'} {h_step_hyp_50238 : L ≃ₐ[ℚ] L} (AbelianHeightsNs314 : ArtinGaloisNs172 I h_step_hyp_50238)

def IsSchemesCurvesNeZeroPred (v : AbelianHeightsNs314.C) : w.W.M.F := Λ.IsConvexMeasureExistsPred2 (Function.update X x (AbelianHeightsNs314.D.zmodDef_102 v))

def core_arithmetic_le_lem_22 (v : AbelianHeightsNs314.C) : w.W.M.F := AbelianHeightsNs314.val_fld_6180.IsConvexMeasureExistsPred2 (Function.update X x (AbelianHeightsNs314.D.zmodDef_102 v))

def u' : w.W.M.F := AbelianHeightsNs314.val_fld_3182.IsConvexMeasureExistsPred2 X

end ArtinGaloisNs172

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
