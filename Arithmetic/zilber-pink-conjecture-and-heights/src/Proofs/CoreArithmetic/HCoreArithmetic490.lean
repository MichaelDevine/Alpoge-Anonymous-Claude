import Proofs.ArtinGalois.PureShimuraBoundsArtinGalois144
import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLePart2
import Proofs.PolynomialRings.PolynomialRingsNs768CoreArithmeticNs3798
import Proofs.MatrixLinear.MatrixLinearNs1216MatrixLinearNs2678
import Proofs.PolynomialRings.CurveReductionPolynomialRingsExists
import Proofs.PolynomialRings.ComplexAnalyticNs108MvpolyPolyExists
import Proofs.MatrixLinear.ComplexAnalyticNs108LinIndepSubmodule
import Proofs.PolynomialRings.ComplexAnalyticNs108ExpNcardExists
import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsExistsPart2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.H
open PureShimura PureShimura.H PureShimura.MatrixLinearNs1216 ArtinGaloisNs2270
variable (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) (R : ℕ)
def Le (j : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ A j R, P c

def coreArithmeticDef_490 := IsMvpolyPolyCardExistsPred10 fun h : complexAnalyticDef_104 => h D
structure CombinatoricsGraphNs140 : Prop where
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ContainsSpecialLinear R
  sz : ArtinGaloisNs2270.MatrixLinearNs466 D R
  sumDef_200 : ‖D.y₀‖ ≤ R
  co : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ R
  us : ∃ c ≤ R, coreArithmeticDef_490 D c
def coreArithmeticDef_678 := IsMvpolyPolyCardExistsPred10 fun h : IsComplexAnalyticExistsPred14 => h D
def coreArithmeticDef_2042 := IsMvpolyPolyCardExistsPred10 fun h : IsLinIndepExistsPred20 => h D
def artinGaloisDef_1152 (n : ℕ) := IsMvpolyPolyCardExistsPred10 fun h : IsPolynomialRingsIffPred => h n
def coreArithmeticDef_508 := IsMvpolyPolyCardExistsPred10 fun h : ArtinGaloisNs992 => h D
def coreArithmeticDef_1598 := IsMvpolyPolyCardExistsPred10 fun h : IsPolynomialRingsEqPred1350 => h D
def coreArithmeticDef_244 := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs1216.PolynomialRingsMapsNs => h D
def coreArithmeticDef_2390 (c₀ : ℕ) := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs1840 => h D c₀
def coreArithmeticDef_2524 (c₀ : ℕ) (d : Type) [Fintype d] := IsMvpolyPolyCardExistsPred10 fun h : IsMvpolyPolyIdealExistsPred162 => h D c₀ d
def CoreArithmeticNs3954 : Prop := ∀ D R c₀, CombinatoricsGraphNs140 D R → c₀ ≤ R → Le R 120 (coreArithmeticDef_678 D) ∧ Le R 120 (coreArithmeticDef_2042 D) ∧ Le R 120 (artinGaloisDef_1152 D.n) ∧ Le R 120 (coreArithmeticDef_508 D) ∧
  Le R 120 (coreArithmeticDef_1598 D) ∧ Le R 120 (coreArithmeticDef_244 D) ∧ Le R 120 (coreArithmeticDef_2390 D c₀)
def IsCoreArithmeticEqPred1016 : Prop := N.PolynomialRingsMapsNs → N.IsArtinGaloisExistsPred448 → F.CanonicalHeights → F.MatrixLinearNs992 → F.MatrixLinearNs2856 → F.PolynomialRingsNs1912 → MatrixLinearNs2372.ComplexAnalyticNs108.IsDiffOnDiffCardEqZeroPred → MatrixLinearNs2372.ComplexAnalyticNs108.LinIndepSubmoduleCardStruct → CoreArithmeticNs3954
def IsMvpolyPolyIdealExistsPred54 : Prop := ∀ D R c₀ (d : Type) [Fintype d], CombinatoricsGraphNs140 D R → c₀ ≤ R → Le R 200 (coreArithmeticDef_2524 D c₀ d)
def IsPolynomialRingsEqPred1378 : Prop := ComplexAnalyticNs6.MatrixZmodStruct → MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyExistsPred212 → MatrixLinearNs2372.ComplexAnalyticNs108.IsExpNcardExistsPred2 → MatrixLinearNs2372.ComplexAnalyticNs108.ComplexAnalyticStruct → IsMvpolyPolyMemPred → CoreArithmeticNs3954 → IsMvpolyPolyIdealExistsPred54

section
variable {D} (C : D.LinearRecurrenceNs6) (ζ : ℂ)
def coreArithmeticDef_1442 := IsMvpolyPolyCardExistsPred10 fun h : IsExpNormAbsExistsPred2 => h D C
def coreArithmeticDef_2344 (m : ℕ) := IsMvpolyPolyCardExistsPred10 fun h : IsCoreArithmeticExistsPred432 C ζ m => h
def IsCoreArithmeticExistsPred50 : Prop := ∀ c₀, ∃ 𝓔, (∀ f ∈ 𝓔, MatrixLinearNs2372.CurveReduction.MatrixLinearNs1270 f R (2 ^ R)) ∧ IsMvpolyPolyCardExistsPred10 (fun h : IsMvpolyPolyExistsPred210 ∧ IsArtinGaloisMemPred14 C ζ => h.1 D C ζ h.2 c₀) 𝓔
structure MatrixLinearNs942 : Prop where
  mvpoly_poly_tot_deg_le_lem_236 : CombinatoricsGraphNs140 D R
  hasDerivDef_8 : IsArtinGaloisMemPred14 C ζ
  submoduleDef_248 : PolynomialRingsNs768.MatrixLinearNs942 C ζ R
  artin_galois_le_lem_818 : ∃ b ≤ R, coreArithmeticDef_1442 C (b : ℕ)
  norm_le_lem_740 : ∃ c ≤ R, PureShimuraBounds.PolynomialRingsNs2324 C c
  eqn : IsCoreArithmeticExistsPred50 R C ζ
def coreArithmeticDef_754 (m n : ℕ) := IsMvpolyPolyCardExistsPred10 fun h : CanonicalHeights ∧ IsArtinGaloisMemPred14 C ζ ∧ H.PolynomialRingsNs2324 C => h.1 D C ζ h.2.1 m n h.2.2
def coreArithmeticDef_1462 (m₀ m c₁ : ℕ) := IsMvpolyPolyCardExistsPred10 fun h : IsFinrankPrimeValExistsPred ∧ IsArtinGaloisMemPred14 C ζ ∧ H.PolynomialRingsNs2324 C ∧ IsCoreArithmeticExistsPred432 C ζ m₀ => h.1 D C ζ h.2.1 m₀ m c₁ h.2.2.1 h.2.2.2
def IsCoreArithmeticExistsPred432 : Prop := ∃ ζ, PolynomialRingsNs410 R ζ ∧ IsArtinGaloisMemPred14 C ζ ∧ ∃ m ≤ R, ∃ c ≤ R, coreArithmeticDef_2344 C ζ m c
end
def coreArithmeticDef_1520 := IsMvpolyPolyCardExistsPred10 fun h : IsLogHeightDiscrFinrankExistsPred30 S => h D
def IsCoreArithmeticEqPred2966 := IsMvpolyPolyCardExistsPred10 fun h : IsLogHeightFinrankLogExistsPred2 S => h D
def IsMvpolyPolyTotDegExistsPred44 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) ζ R m n, MatrixLinearNs942 R C ζ → m ≤ R → n ≤ R → Le R 260 (coreArithmeticDef_754 C ζ m n)
def IsArtinGaloisEqPred1822 : Prop := ComplexAnalyticNs6.IsDiffExistsPred10 → ComplexAnalyticNs6.UniformBounds → MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs100 → ComplexAnalyticNs6.IsInjExistsPred34 → ComplexAnalyticNs6.MatrixStruct112 → ComplexAnalyticNs6.MatrixZmodStruct → MatrixLinearNs2372.CurveReduction.PolynomialRingsNs244 → MatrixLinearNs2372.CurveReduction.MatrixLinearNs1458 → MatrixLinearNs2372.CurveReduction.IsMatrixExistsPred210 → MatrixLinearNs790.MatrixLinearNs1124 → MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyExistsPred238 →
  MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyCardExistsPred38 → MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct452 → IsPolynomialRingsEqPred1450 → IsPolynomialRingsExistsPred454 → IsMvpolyPolyPrimeEqPred2 → CombinatoricsGraphNs804 → IsPrimeNeZeroPred16 → MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyFinrankIffPred2 → MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct390 → MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyValIffPred4 → MatrixLinearNs2372.ComplexAnalyticNs108.NcardStruct14 → MatrixLinearNs2372.ComplexAnalyticNs108.DisjointNcardStruct → IsMvpolyPolyIdealExistsPred54 → IsMvpolyPolyTotDegExistsPred44
def IsFinrankPrimeValExistsPred6 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) ζ R m₀ m c₁, MatrixLinearNs942 R C ζ → m₀ ≤ R → m ≤ R → c₁ ≤ R → (∃ c ≤ R, coreArithmeticDef_2344 C ζ m₀ c) →
  Le R 320 (coreArithmeticDef_1462 C ζ m₀ m c₁)
def IsArtinGaloisEqPred2000 : Prop := MatrixLinearNs2372.CurveReduction.IsMvpolyPolyAbsExistsPred50 → MatrixLinearNs2372.CurveReduction.IsMvpolyPolyFinrankExistsPred52 → MatrixLinearNs2372.CurveReduction.PolynomialRingsStruct424 → MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyExistsPred238 → MatrixLinearNs2372.ComplexAnalyticNs108.IsValExistsPred78 → MatrixLinearNs2372.ComplexAnalyticNs108.IsFinrankLogAbsExistsPred → MatrixLinearNs2372.ComplexAnalyticNs108.IsPrimeValNormExistsPred → ArtinGaloisStruct128 → IsPolynomialRingsExistsPred170 → MatrixLinearNs2372.F.IsArtinGaloisExistsPred448 →
  IsMvpolyPolyTotDegExistsPred44 → IsFinrankPrimeValExistsPred6
def IsWittSubspaceExistsPred94 : Prop := ∀ (S : WittSubspaceNs1120) D ζ R m₀, MatrixLinearNs942 R (S.C D) ζ → IsPolynomialRingsLtPred34 (S.C D) → m₀ ≤ R → (∃ c ≤ R, coreArithmeticDef_2344 (S.C D) ζ m₀ c) → Le R 360 (IsCoreArithmeticEqPred2966 S D)
def IsArtinGaloisEqPred1830 : Prop := F.MatrixLinearNs992 → MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred → IsFinrankPrimeValExistsPred6 → PolynomialRingsNs768.MatrixLinearNs812 true → PolynomialRingsNs768.MatrixLinearNs812 false → IsWittSubspaceExistsPred94
def IsValExistsPred46 : Prop := ∀ (S : WittSubspaceNs1120) D R, ContainsSpecialLinear R → (∃ c ≤ R, coreArithmeticDef_1520 S D c) → (∃ c ≤ R, IsCoreArithmeticEqPred2966 S D c) → PolynomialRingsNs1464 (S.C D) (A 9 R)
def IsCoreArithmeticExistsPred256 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) R, ContainsSpecialLinear R → C.r 3 + 2 ≤ R → PolynomialRingsNs768.IsMvpolyPolyIffPred28 C R → IsCoreArithmeticExistsPred432 R C →
  ∃ ζ, PolynomialRingsNs410 (A 20 R) ζ ∧ IsArtinGaloisMemPred14 C ζ ∧ IsCoreArithmeticExistsPred50 (A 20 R) C ζ ∧ ∃ m ≤ R, ∃ c ≤ R, coreArithmeticDef_2344 C ζ m c

structure ArtinGaloisNs846 : Prop where
  mvpoly_poly_tot_deg_le_lem_236 : CombinatoricsGraphNs140 D R
  r : (S.C D).r 3 + 2 ≤ R
  cl : PolynomialRingsNs768.IsMvpolyPolyIffPred28 (S.C D) R
  artin_galois_le_lem_818 : ∃ b ≤ R, coreArithmeticDef_1442 (S.C D) (b : ℕ)
  norm_le_lem_740 : ∃ c ≤ R, PureShimuraBounds.PolynomialRingsNs2324 (S.C D) c
  sz : ∃ c ≤ R, coreArithmeticDef_1520 S D c
  matrix_linear_le_lem_2338 : IsCoreArithmeticExistsPred432 R (S.C D)
def IsAbelianHeightsEqPred770 : Prop := ∀ S D R, ArtinGaloisNs846 S D R → PolynomialRingsNs1464 (S.C D) (A 400 R)
def IsArtinGaloisEqPred492 : Prop := (∀ (S : WittSubspaceNs1120) D, IsPolynomialRingsLtPred34 (S.C D)) → IsCoreArithmeticExistsPred256 → IsWittSubspaceExistsPred94 → IsValExistsPred46 → IsAbelianHeightsEqPred770
end PureShimuraBounds.H
