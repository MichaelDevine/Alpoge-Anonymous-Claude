import Proofs.CoreArithmetic.CoreArithmeticNs2858ConvexMeasureNe
import Proofs.CoreArithmetic.ArtinGaloisNs2270MvpolyPolyCard
import Proofs.CoreArithmetic.MatrixLinearNs1270PolyExistsPred2
import Proofs.CoreArithmetic.BinaryPolynomialCoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
import Proofs.ArtinGalois.MatrixLinearNs1854AlgClosureLoc10
import Proofs.ArtinGalois.MatrixLinearNs790CombinatoricsGraphNs6
import Proofs.ArtinGalois.MatrixLinearNs790CoreArithmeticNs3878
import Proofs.MatrixLinear.MatrixLinearNs2372ConvexMeasureNs1494

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs328
open PureShimura ArtinGaloisNs2270
open PureShimura.Top (ArtinGaloisNs1640)
open MatrixLinearNs2372 (artinGaloisDef_1040)
variable (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) (U₀ : MatrixLinearNs1520 D.n) (g R : ℕ)

def coreArithmeticDef_1390 := IsMvpolyPolyCardExistsPred10 fun h : E.artinGaloisDef_1054 S => h D
def IsCoreArithmeticExistsPred366 : Prop := (∃ c ≤ R, coreArithmeticDef_1390 S D c) ∧ (∃ c ≤ R, coreArithmeticDef_966 S D c) ∧ (∃ c ≤ R, coreArithmeticDef_462 S D c) ∧ (∃ c ≤ R, primeDef_12 c) ∧
  ∃ c ≤ R, primeDef_124 (Fin D.n) 3 (2 * D.n ^ 2) 1 c
def coreArithmeticDef_2870 (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs2372.MatrixLinearNs1934 ∧ 0 < c => h.1 κ c h.2
structure MatrixLinearNs1282 : Prop where
  io : Fintype.card (artinGaloisDef_1040 g) ≤ R
  core_arithmetic_eq_of_matrix_lem_476 : ∃ M ≤ R, 0 < M ∧ 12 ∣ M ∧ (∃ c 𝒯, MatrixLinearNs2372.Base g M c 𝒯) ∧ MatrixLinearNs2372.IsMatrixLinearExistsPred524 g M ∧
    ∃ a ≤ R, ∃ b ≤ R, norm_le_of_abs_lem_20 (fun h : MatrixLinearNs2372.IsArtinGaloisExistsPred502 ⊥ M (MatrixLinearNs2372.absDef_314 g) => h) a b
  polyIdealPrimeDef : ∃ e ≤ R, IsMvpolyPolyCardExistsPred10 (fun h : MatrixLinearNs2372.CardStruct106 => h g) e
  red : ∃ c₀ c₁ c₂ C : ℝ, IsMvpolyPolyCardExistsPred10 (fun h : MatrixLinearNs2372.IsArtinGaloisExistsPred504 => h g) c₀ ∧ IsMvpolyPolyCardExistsPred10 (fun h : MatrixLinearNs2372.PolynomialRingsNs136 ∧ 0 < c₀ => h.1 g c₀ h.2) c₁ ∧
    IsMvpolyPolyCardExistsPred10 (fun h : MatrixLinearNs2372.ArtinGaloisNs46 ∧ 0 < c₁ => h.1 (artinGaloisDef_1040 g) c₁ h.2) c₂ ∧ coreArithmeticDef_2870 (artinGaloisDef_1040 g × artinGaloisDef_1040 g) (min c₁ c₂ ^ 2) C ∧ C ≤ R
def IsMvpolyPolyDerivExistsPred10 : Prop := ∀ g R, ContainsSpecialLinear R → g ≤ R → MatrixLinearNs1282 g (A 9 R)

def coreArithmeticDef_1496 := IsMvpolyPolyCardExistsPred10 fun h : Top.IsArtinGaloisEqPred986 S ∧ ArtinGaloisNs1640 D U₀ => h.1 D U₀ h.2
def IsArtinGaloisEqPred986 (F : ℕ → ℕ) : Prop := ∀ D U₀ R, ContainsSpecialLinear R → ArtinGaloisNs846 S D U₀ R → IsCoreArithmeticExistsPred366 S D R → ∃ c ≤ F R, coreArithmeticDef_1496 S D U₀ c
structure CoreArithmeticNs1898 : Prop where
  complex_analytic_eq_lem_432 : MatrixLinearNs2372.F.IsAbsExistsPred170 ∧ MatrixLinearNs2372.coefficientNorm ∧ MatrixLinearNs2372.ArtinGaloisNs94 ∧ MatrixLinearNs2372.ConvexMeasureNs386 ∧ MatrixLinearNs2372.MatrixLinearNs992 ∧ MatrixLinearNs2372.MatrixLinearNs2856 ∧ MatrixLinearNs2372.PolynomialRingsNs1912 ∧ MatrixLinearNs2372.ArtinGaloisNs2432 ∧ MatrixLinearNs2372.PolynomialRingsNs2336 ∧ MatrixLinearNs2372.MatrixLinearNs2454 ∧ MatrixLinearNs2372.IsConvexMeasureEqPred2 ∧ MatrixLinearNs2372.IsArtinGaloisExistsPred268 ∧ MatrixLinearNs2372.IsArtinGaloisExistsPred34 ∧
    MatrixLinearNs2372.MatrixLinearNs1854.IsArtinGaloisMemPred32 ∧ MatrixLinearNs790.MatrixStruct112 ∧ MatrixLinearNs790.PolynomialRingsNs1186
  xs : F.MatrixLinearNs992 ∧ F.PolynomialRingsNs1912 ∧ IsZetaLseriesExistsPred ∧ IsMatrixLinearEqPred1402 ∧ MatrixLinearNs806.IsMatrixLinearEqPred1416 ∧ MatrixLinearNs806.PolynomialRingsNs736 ∧ MatrixLinearNs1270.IsCoreArithmeticEqPred2504 ∧ BinaryPolynomial.IsMatrixLinearLePred12 S ∧ BinaryPolynomial.PolynomialRingsNs1888 S
  e : ArtinGaloisNs896.MvpolyPolyMatrixStruct6 ∧ PolynomialRingsNs606.IsMvpolyPolyMatrixIffPred2 ∧ ArtinGaloisNs896.IsAbelianHeightsExistsPred2 ∧ (E.PolynomialRingsMapsNs → ArtinGaloisNs896.FinrankSubmoduleStruct2) ∧ ArtinGaloisNs896.IsDiscrFinrankEqPred ∧ ArtinGaloisNs896.IsPrimeExistsPred94 ∧ PolynomialRingsNs606.IsPolynomialRingsEqPred1598 ∧ ArtinGaloisNs896.IsSubmoduleSumIffPred4 ∧ ArtinGaloisNs896.IsSeparableExistsPred12 ∧ ArtinGaloisNs896.IsPrimeEqPred10 ∧ PolynomialRingsNs606.Ext S
def IsCoreArithmeticEqPred848 : Prop := K.IsPolyDiscrFinrankExistsPred2 → IsCoreArithmeticEqPred1666 → IsMvpolyPolyDerivExistsPred10 → ∀ S, CoreArithmeticNs1898 S → ∀ F, PolynomialRingsNs712 F → CoreArithmeticNs2858.TensorLiouvilleNs18 F → IsArtinGaloisEqPred986 S (IsCombinatoricsGraphLePred60 F)
end PureShimuraBounds.CoreArithmeticNs328
