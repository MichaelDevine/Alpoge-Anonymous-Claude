import Proofs.ArtinGalois.PureShimuraBoundsContainsSpecialLinear
import Proofs.LinearRecurrence.BAbsLe986
import Proofs.MatrixLinear.MatrixLinearNs1606CoreArithmeticNs2718
import Proofs.ArtinGalois.ComplexAnalyticNs108PrimeLt

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ArtinGaloisNs2270
open PureShimura ArtinGaloisNs896
open PureShimura.Top (IsMvpolyPolyMvpolyExistsPred18 ArtinGaloisNs1640)
open CoreArithmeticNs3740 (ArtinGaloisNs72)
def IsMvpolyPolyCardExistsPred10 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def norm_le_of_abs_lem_20 {X : Prop} {α β : Type} {P : α → β → Prop} (_ : X → ∃ a b, P a b) := P
def coreArithmeticDef_1958 {X : Prop} {α β γ : Type} {P : α → β → γ → Prop} (_ : X → ∃ a b c, P a b c) := P
variable (S : WittSubspaceNs1120) (D D' : PolynomialRingsNs280) (U₀ : MatrixLinearNs1520 D.n) (h_step_hyp_51246 : MatrixLinearNs1520 D'.n) (n f R : ℕ)

def coreArithmeticDef_244 := IsMvpolyPolyCardExistsPred10 fun h : E.PolynomialRingsMapsNs => h
def coreArithmeticDef_2156 := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs2372.ComplexAnalyticNs108.IsTotDegExistsPred4 => h
def coreArithmeticDef_2108 := IsMvpolyPolyCardExistsPred10 fun h => PolynomialRingsNs606.MatrixLinearNs1606.polynomial_rings_eq_lem_6994 h n
def IsCoreArithmeticEqPred1666 : Prop := ∀ n (ε : CoreArithmeticNs1920 n ℂ), IsMvpolyPolyCardExistsPred10 (fun h => B.linear_recurrence_ne_zero_of_mvpoly_poly_lem h ε) (2 * n ^ 2)
def coreArithmeticDef_176 := norm_le_of_abs_lem_20 fun h : PolynomialRingsNs606.IsDiscrPrimeValExistsPred S ∧ IsMvpolyPolyMvpolyExistsPred18 D => h.1 D h.2
def coreArithmeticDef_2344 := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs806.IsMatrixLinearExistsPred296 => h D
def IsArtinGaloisExistsPred84 (r₀ : ℕ) [Fact r₀.Prime] := coreArithmeticDef_1958 fun h : ArtinGaloisNs1064.IsPrimeExistsPred8 S ∧ IsMvpolyPolyMvpolyExistsPred18 D ∧ 2 < r₀ => h.1 D h.2.1 r₀ h.2.2
def IsAbsEqZeroPred6 (r₀ : ℕ) [Fact r₀.Prime] := norm_le_of_abs_lem_20 fun h : CoreArithmeticNs1734.IsConvexMeasureEqPred220 S ∧ IsDedekindZetaDiffOnDiffExistsPred ∧ IsMvpolyPolyMvpolyExistsPred18 D ∧ Lie.ConvexMeasureNs18 D.L ∧ 2 < r₀ => h.1 h.2.1 D h.2.2.1 h.2.2.2.1 r₀ h.2.2.2.2
def IsAbsExistsPred48 (C : ℕ) : Prop := ∀ x ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ U N, D.ArtinGaloisNs1668 U (arithmeticAction γ x) → D.SchemesCurvesNs30 U N →
  ∃ v, D.MatrixLinearNs80 U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ)
def MatrixLinearNs466 : Prop := D.n ≤ R ∧ ∀ i j k, (D.L.c i j k).natAbs ≤ R
def IsSumExistsPred4 : Prop := ContainsSpecialLinear R ∧ (∃ c ≤ R, coreArithmeticDef_244 c) ∧ ∃ c ≤ R, coreArithmeticDef_2156 c
structure ArtinGaloisNs846 : Prop where
  IsCoreArithmeticExistsPred526 : ArtinGaloisNs1640 D U₀
  sz : MatrixLinearNs466 D R
  finrankDef_12 : (S.C D).r 3 ≤ R ∧ PolynomialRingsNs410 R ((S.C D).ζ 3)
  matrix_linear_ne_zero_lem_412 : ∃ c ≤ R, ∃ n ≤ R, coreArithmeticDef_176 S D c n
  abs_exists_lem_148 : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ matrixLinearDef_666 U₀ → CoreArithmeticNs1450.CoreArithmeticNs3798 D r₀ y) ∧
    (∃ c, ∃ c' ≤ R, ∃ ζ, PolynomialRingsNs410 R ζ ∧ IsArtinGaloisExistsPred84 S D r₀ c c' ζ) ∧ (ArtinGaloisNs72 D → ∃ c, ∃ c' ≤ R, IsAbsEqZeroPred6 S D r₀ c c')
def IsCoreArithmeticExistsPred148 : Prop := ArtinGaloisNs72 D ∧ (∃ c ≤ R, coreArithmeticDef_2344 D c) ∧ (∃ C ≤ R, IsAbsExistsPred48 D C) ∧ ∃ c ≤ R, coreArithmeticDef_2108 (1 + D.n + D.n) c

def primeDef_268 := IsMvpolyPolyCardExistsPred10 fun h : E.IsMatrixLinearEqPred740 => h n
def primeDef_254 (l : ℕ) [Fact l.Prime] := IsMvpolyPolyCardExistsPred10 fun h : E.IsMatrixPrimeExistsPred6 => h n l
def coreArithmeticDef_1010 := IsMvpolyPolyCardExistsPred10 fun h : CoreArithmeticNs2568.IsTotDegExistsPred4 => h n
def coreArithmeticDef_966 := IsMvpolyPolyCardExistsPred10 fun h : E.IsDiscrFinrankLogExistsPred14 S => h D
def coreArithmeticDef_462 := IsMvpolyPolyCardExistsPred10 fun h : E.IsAbelianHeightsLtPred4 S => h D
def primeDef_12 := IsMvpolyPolyCardExistsPred10 fun h : FinrankSubmoduleStruct2 => h
def primeDef_124 (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ) := IsMvpolyPolyCardExistsPred10 fun h : MvpolyPolyMatrixStruct6 => h κ l d s
def coreArithmeticDef_1220 := IsMvpolyPolyCardExistsPred10 fun h : IsFinrankLogPrimeExistsPred S ∧ IsMvpolyPolyMvpolyExistsPred18 D ∧ IsMvpolyPolyMvpolyExistsPred18 D' => h.1 D D' h.2.1 h.2.2
def coreArithmeticDef_2230 := IsMvpolyPolyCardExistsPred10 fun h : IsSeparableExistsPred12 => h D
def coreArithmeticDef_918 := coreArithmeticDef_1958 fun h : IsFinrankLogExistsPred S ∧ ArtinGaloisNs1640 D U₀ => h.1 D U₀ h.2
def coreArithmeticDef_526 := IsMvpolyPolyCardExistsPred10 fun h : MatrixStruct20 => h D
def coreArithmeticDef_2610 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs1888 => h D
def coreArithmeticDef_486 := norm_le_of_abs_lem_20 fun h : IsPolynomialRingsEqPred850 S ∧ ArtinGaloisNs1640 D U₀ ∧ ArtinGaloisNs72 D => h.1 D U₀ h.2.1 h.2.2
def coreArithmeticDef_460 := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs126 => h n
def coreArithmeticDef_1724 := IsMvpolyPolyCardExistsPred10 fun h : combinatoricsGraphDef_604 => h D
def coreArithmeticDef_1428 := IsMvpolyPolyCardExistsPred10 fun h : normSumDef_14 => h D
def coreArithmeticDef_398 := IsMvpolyPolyCardExistsPred10 fun h : ArtinGaloisNs896.IsAbsExistsPred366 S => h D
def coreArithmeticDef_170 := IsMvpolyPolyCardExistsPred10 fun h : ArtinGaloisNs896.IsTotDegExistsPred4 S => h f D
def coreArithmeticDef_2664 := IsMvpolyPolyCardExistsPred10 fun h : IsConvexMeasureEqPred224 S => h D' D

def ArtinGaloisStruct516 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.ArtinGaloisNs1956 S ∧ ArtinGaloisNs1640 D U₀ => h.1 D U₀ h.2
def coreArithmeticDef_370 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsSubmoduleMatrixSumExistsPred S ∧ ArtinGaloisNs1640 D U₀ ∧ ArtinGaloisNs72 D ∧ ArtinGaloisNs1640 D' h_step_hyp_51246 => h.1 f D U₀ D' h_step_hyp_51246 h.2.1 h.2.2.1 h.2.2.2
def IsMatrixLinearExistsPred70 : Prop := ∀ D U₀ R, IsSumExistsPred4 R → ArtinGaloisNs846 S D U₀ R → ∃ c ≤ A 300 R, ArtinGaloisStruct516 S D U₀ c
def IsCoreArithmeticExistsPred506 : Prop := ∀ D D' U₀ h_step_hyp_51246 f R, IsSumExistsPred4 R → ArtinGaloisNs846 S D U₀ R → IsCoreArithmeticExistsPred148 D R → ArtinGaloisNs846 S D' h_step_hyp_51246 R → f ≤ R → ∃ c ≤ A 300 R, coreArithmeticDef_370 S D D' U₀ h_step_hyp_51246 f c
def IsCoreArithmeticEqPred222 : Prop := F.CanonicalHeights → F.MatrixLinearNs992 → F.PolynomialRingsNs1912 → F.PolynomialRingsNs2336 → IsArtinGaloisExistsPred504 → IsAbsExistsPred70 → MatrixLinearNs806.IsMatrixLinearExistsPred296 → ArtinGaloisNs1064.IsValIffPred16 → MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred → IsCoreArithmeticEqPred1666 →
  ∀ S, PolynomialRingsNs606.Ext S → PolynomialRingsNs606.IsPrimeMemPred6 S → PolynomialRingsNs606.IsLinearRecurrenceLePred2 → IsMatrixLinearExistsPred70 S ∧ IsCoreArithmeticExistsPred506 S
end PureShimuraBounds.ArtinGaloisNs2270
