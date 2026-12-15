module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4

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

structure ArtinGaloisStruct598 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {matrix_linear_eq_lem_3834 : ℝ}
    (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834) (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω]
    (W : κ → towerBound → convexMeasureDef_696 w.D ω) : Prop where
  prop_fld_2132 : matrix_linear_eq_lem_3834 ≤ (sc.T ^ 5)⁻¹
  prop_fld_76 : K.IsArtinGaloisPropPred120 AlgebraicNumbers a
  card : (Fintype.card ν : ℝ) ≤ val_fld_3224 ^ 4
  val_fld_2108 : MatrixLinearNs1134 (fun o γ => X γ o)
  sum_eq_lem_268 : norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 X) ^ 2 ≤ val_fld_3224 ^ 6
  inj : Function.Injective pos
  val_fld_4476 : MatrixLinearNs1134 (fun o => ((fun γ => X γ o), (fun α => W α o)))
  dvd : artinGaloisDef_310 p ∣ ω
  side : ∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * AlgebraicNumbers (pos α) / 4

def IsArtinGaloisPropPred124 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {κ : Type} {ω : ℕ} (W : κ → towerBound → convexMeasureDef_696 w.D ω)
    (C : (w.A.res p.1.P).M.F) : Prop :=
  ∃ (n : ℕ) (Γ : Fin n → Type) (f : ∀ i, (κ → convexMeasureDef_696 w.D ω) → Γ i) (s : Fin n → ℝ≥0),
    C = core_arithmetic_prop_lem_1546 Finset.univ fun i => s i • IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (fun o => f i fun α => W α o)

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760
