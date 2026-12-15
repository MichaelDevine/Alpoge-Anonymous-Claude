import Proofs.AbelianHeights.PlaneOcticSumEq856

noncomputable section
namespace Arithmetic2.PlaneOctic
open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

def CoreArithmeticNs2126 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), IsPolynomialRingsPropPred2 s →
  (IsPolynomialRingsEqPred1046 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
    logHeight s ≤ ack 13 28 * IsPrimeSpectrumValExistsPred4 s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

def PlaquetteModels : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (IsPolynomialRingsPropPred2 fun i => c i * x i ^ N) → HeightLe 28 N c x

def AbelianHeightsNs112 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L], MatrixLinearNs232 k L →
  genus k L ≤ 1 → ArtinGaloisNs1942 k L

def AbelianHeightsStruct72 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], MatrixLinearNs232 k L →
  FiniteDimensional k (core_arithmetic_eq_lem_2900 k L)

def AbelianHeightsStruct4 : Prop := ∀ (K : Type) [Field K] (u : Fin 4 → K), IsPolynomialRingsEqPred1046 u → IsAbelianHeightsExistsPred284 u

def SumStruct84 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (u : Fin 4 → K), ∑ i, u i = 0 →
  IsAbelianHeightsExistsPred284 u → IsPolynomialRingsEqPred1046 u

def IsAbelianHeightsEqPred708 : Prop := CoreArithmeticEvalNs → SumStruct84

def PolynomialRingsNs70 : Prop := ∀ (F : Type) [Field F] [CharZero F],
  {u : Fin 4 → F | u 3 = -32 ∧ ∑ i, u i = 0 ∧ abelianHeightsDef_30 u = 0 ∧ u ∉ matrix_linear_eq_of_matrix_lem_4 '' polynomial_rings_eq_lem_5214 F}.Finite

def AbelianHeightsNs386 : Prop := CoreArithmeticEvalNs → Birational → PolynomialRingsNs70

def IsAbelianHeightsEqPred730 : Prop := CoreArithmeticNs2126 → AbelianHeightsStruct4 → PrimeSpectrumLogHeightDiscrStruct

def IsAbelianHeightsEqPred258 : Prop := PrimeSpectrumLogHeightDiscrStruct → PolynomialRingsNs70 → PrimeSpectrumValAbsStruct6

def IsArtinGaloisEqPred1282 : Prop := PrimeSpectrumLogHeightDiscrStruct → PolynomialRingsNs70 → PrimeSpectrumValAbsStruct4

def IsAbelianHeightsEqPred1024 : Prop := PlaquetteModels → OffLines

def CombinatoricsGraphNs30 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (f : Polynomial k), Squarefree f →
  0 < f.natDegree → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (t y : L), MatrixLinearNs232 k L ∧ ConvexMeasureNs64 f t y

def IsAbelianHeightsEqPred48 : Prop := CoreArithmeticEvalNs → CombinatoricsGraphNs30 → MvpolyPolyPrimeSpectrumStruct4

def AbelianHeightsStruct22 (k : Type) [Field k] : Prop := ∀ (L : Type) [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L), 7 ≤ N →
  MatrixLinearNs232 k L → genus k L ≤ 1 → PolynomialRingsNs910 k a → (IsPolynomialRingsPropPred2 fun i => a i ^ N) → IsAbelianHeightsExistsPred284 fun i => a i ^ N

def IsAbelianHeightsEqPred8 : Prop := CoreArithmeticNs862.SumStruct104 → AbelianHeightsStruct4 → AbelianHeightsStruct22 ℂ

def IsAbsExistsPred44 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], AbelianHeightsStruct22 k

def IsCoreArithmeticEqPred1330 : Prop := AbelianHeightsNs112 → ArtinGaloisNs490 → CombinatoricsGraphNs30 → AbelianHeightsStruct22 ℂ → IsAbsExistsPred44

def IsCoreArithmeticFrequentlyPred : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (P : L × L) (τ : L) (c : k)
  (m n : ℕ), MatrixLinearNs232 k L → P ∈ polynomial_rings_eq_lem_5214 L → Transcendental k P.1 → c ≠ 0 → 0 < m → 2 * m < n →
    τ ^ n = c • (P.1 + 1) ^ m → 2 ≤ genus k L

def IsPolynomialRingsEqPred1284 : Prop := AbelianHeightsStruct72 → IsCoreArithmeticFrequentlyPred

def SumStruct44 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L), 7 ≤ N →
  MatrixLinearNs232 k L → genus k L ≤ 1 → PolynomialRingsNs910 k a → ∑ i, a i ^ N = 0 → (IsAbelianHeightsExistsPred284 fun i => a i ^ N) →
    N = 8 ∧ ∀ i j, i ≠ j → Transcendental k (a i / a j)

def IsAbelianHeightsEqPred636 : Prop := CoreArithmeticEvalNs → Birational → IsCoreArithmeticFrequentlyPred → SumStruct44

def PolynomialRingsNs74 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (a : Fin 4 → L),
  (IsPolynomialRingsEqPred1046 fun i => algebraMap L (AlgebraicClosure L) (a i ^ 8)) →
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ IsAbelianHeightsEqPred604 δ β γ (a ∘ derivDef_2 j)

def AbsStruct38 : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (ζ η : k) (a : Fin 4 → L),
  PolynomialRingsNs910 k a → IsAbelianHeightsEqPred152 ζ η a → cone_2 k a = {x | IsAbelianHeightsEqPred152 ζ η x}

def AbsStruct116 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (δ β γ : k)
  (a : Fin 4 → L), δ ^ 2 = -2 → β ^ 8 = 4 → γ ^ 8 = 4 → PolynomialRingsNs910 k a → IsAbelianHeightsEqPred604 δ β γ a →
    cone_2 k a = {x | IsAbelianHeightsEqPred604 δ β γ x}

def SumStruct152 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (δ β γ : k), δ ^ 2 = -2 → β ^ 8 = 4 →
  γ ^ 8 = 4 → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L), MatrixLinearNs232 k L ∧ genus k L = 1 ∧
    PolynomialRingsNs910 k a ∧ IsAbelianHeightsEqPred604 δ β γ a ∧ ∑ i, a i ^ 8 = 0

def IsAbelianHeightsEqPred940 : Prop := ArtinGaloisNs490 → CombinatoricsGraphNs30 → SumStruct152

def IsCoreArithmeticEqPred1414 : Prop := IsAbsExistsPred44 → SumStruct44 → SumStruct84 → PolynomialRingsNs74 → AbsStruct38 → AbsStruct116 → SumStruct152 → AbelianHeightsStruct178

end Arithmetic2.PlaneOctic
