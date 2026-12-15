import Proofs.ComplexAnalytic.ZPolynomialRingsNs1582
import Proofs.ComplexAnalytic.PolynomialRingsNs736ComplexAnalyticExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z
open PureShimura PureShimura.Z PureShimura.H Matrix
open Module (finrank)
open Height (logHeight₁)
def CardStruct40 : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → ℂ) (f : ℕ → ℕ) (s : ℕ), ContainsSpecialLinear s → (∀ n, CoreArithmeticNs1418.absDef_436 3 n ≤ f n) →
  ∃ i ≤ 2 ^ Fintype.card ι, ∃ I p, ArtinGaloisNs298.H.MatrixLinearNs1644 x ∅ ∅ (CoreArithmeticNs1418.absDef_436 1 (f^[i] s)) (f^[i + 1] s) I p
def IsAbelianHeightsEqPred770 : Prop := ∀ (k : AlgClosureLoc10) [NumberField k] (s R : ℕ) (w : Fin s → k) (z : k), ContainsSpecialLinear R → s ≤ R → PolynomialRingsNs1582 R w z →
  logHeight₁ z ≤ A 1 R * (∑ a, logHeight₁ (w a) + finrank ℚ k)
def IsAbelianHeightsEqPred326 : Prop := ArtinGaloisNs298.H.MvpolyPolyInfPlaceStruct4 (CoreArithmeticNs1418.absDef_436 20) → IsAbelianHeightsEqPred770 → IsComplexAnalyticEqPred54 → IsCoreArithmeticExistsPred242 → IsFinrankExistsPred78 → IsMvpolyPolyCardExistsPred22 → IsPolynomialRingsEqPred76 → CardStruct134 → IsComplexAnalyticEventuallyPred10
section
variable (D : PolynomialRingsNs280) (R b : ℕ)
def IsAbelianHeightsExistsPred126 : Prop := ∀ q ≤ R, 0 < q → ∀ α, MatrixLinearNs2350 D q α → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, MatrixLinearNs1734 b (submoduleDef_162 γ * α)
def IsAbelianHeightsExistsPred218 : Prop := ∀ q ≤ R, 0 < q → ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ), M + a ≤ b ∧ 𝒜 0 = 1 ∧ ConvexMeasureCellNs8 M 𝒜 ∧ (∀ i, MatrixLinearNs1734 b (𝒜 i)) ∧
  ∀ α, MatrixLinearNs2350 D q α → ∃ i, ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α = submoduleDef_162 δ * 𝒜 i
variable {D}
def IsFinrankEqPred24 (C : D.LinearRecurrenceNs6) (c : ℕ) : Prop := ∀ y (k : AlgClosureLoc10) [NumberField k] (r : ℝ), C.ArtinGaloisNs846 k y → CombinatoricsGraphNs72 C k y r →
  C.PolynomialRingsNs56 k y ((finrank ℚ k + 2) ^ c * (r + 1))
end
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def IsFinrankNcardAbsLePred4 := PolynomialRingsNs736.ComplexAnalyticNs36 F IsAbelianHeightsExistsPred126
def IsMvpolyPolyMatrixEventuallyPred := PolynomialRingsNs736.ComplexAnalyticNs36 F IsAbelianHeightsExistsPred218
def IsAbelianHeightsExistsPred74 : Prop := ∀ D R, ArtinGaloisNs818 D R → ∃ c, CoreArithmeticStruct168 (S.C D) c F (F R)
def IsAbelianHeightsEqPred618 : Prop := ∀ D R, ArtinGaloisNs818 D R → IsFinrankEqPred24 (S.C D) (F R)
def IsAbelianHeightsEqPred644 : Prop := ∀ F, PolynomialRingsNs712 F → PureShimuraBounds.IsArtinGaloisExistsPred504 F → PolynomialRingsNs736.IsDetIffPred8 F → IsFinrankNcardAbsLePred4 (IsCombinatoricsGraphLePred60 F)
def IsPolynomialRingsEqPred1014 : Prop := ∀ F, PolynomialRingsNs712 F → IsFinrankNcardAbsLePred4 F → IsMvpolyPolyMatrixEventuallyPred (IsCombinatoricsGraphLePred60 F)
def IsAbelianHeightsEqPred46 : Prop := ∀ F S, PolynomialRingsNs712 F → ExplicitInequalities F S → PureShimuraBounds.IsArtinGaloisExistsPred504 F → PolynomialRingsNs736.IsDiffAbsExistsPred F → PolynomialRingsNs736.IsDiffExistsPred10 F → PolynomialRingsNs736.complexAnalyticDef_122 F → PolynomialRingsNs736.complexAnalyticDef_18 F S → PolynomialRingsNs736.IsIdealTotDegLtPred F S → PolynomialRingsNs736.complexAnalyticDef_108 F S →
  IsMvpolyPolyMatrixEventuallyPred F → IsAbelianHeightsExistsPred74 (IsCombinatoricsGraphLePred60 F) S
def IsAbelianHeightsEqPred1144 : Prop := IsLogHeightDiscrFinrankExistsPred30 → ∀ F S, PolynomialRingsNs712 F → IsAbelianHeightsExistsPred74 F S → IsAbelianHeightsEqPred618 (IsCombinatoricsGraphLePred60 (artinGaloisDef (IsCombinatoricsGraphLePred60 F))) S
end PureShimuraBounds.Z
