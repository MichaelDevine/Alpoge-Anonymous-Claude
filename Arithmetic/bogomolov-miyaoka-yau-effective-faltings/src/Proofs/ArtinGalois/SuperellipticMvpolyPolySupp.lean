module
public import Proofs.CoreArithmetic.AbcStatementSharpInequalityAt

@[expose] public section

noncomputable section
namespace Arithmetic2.Superelliptic
open NumberField IsDedekindDomain Module Polynomial AbcStatement

section
variable {F : Type} [Field F] [NumberField F]

def mvpolyPolySuppDef_64 (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)

variable (F) in
def primeSpectrumDiscrFinrankDef : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def CoreArithmeticNs3170 {ι : Type} (b : ι → F) (v : HeightOneSpectrum (𝓞 F)) : Prop := ∀ i, v.valuation F (b i) = 1

def primeSpectrumIdealNormIdealDef_4 {ι : Type} (b : ι → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ¬ CoreArithmeticNs3170 b v), Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def IsValExistsPred44 {ι κ : Type} (b : ι → F) (n : ℕ) (α : κ → F) (x : F) : Prop :=
  ∀ v, CoreArithmeticNs3170 b v → v.valuation F 6 = 1 ∧ (∀ i j, i ≠ j → v.valuation F (α i - α j) = 1) ∧
    ∀ i, v.valuation F (x - α i) < 1 → ∃ w : F, v.valuation F (x - α i) = v.valuation F w ^ n
end

def Hyperbolic (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m

def IsFinrankNatDegLePred (m d : ℕ) (C : ℝ) : Prop := ∀ N, Hyperbolic N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f → f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * primeSpectrumDiscrFinrankDef F + 200 * m ^ 2 * (mvpolyPolySuppDef_64 f + 1) + C

def WittSubspaceNs64 : Prop := ∀ m d, ∃ C, IsFinrankNatDegLePred m d C
def IsComputableExistsPred210 : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ m d, IsFinrankNatDegLePred m d (C m d)

def IsArtinGaloisEqZeroPred4 (D : ℕ) (ε C : ℝ) : Prop := 0 ≤ ε ∧ 0 ≤ C ∧ ∀ d ≤ D, SharpInequalityAt d ε C

def FinrankInjSumStruct8 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 5 → F) (x : F)
  (ε C : ℝ), (∀ i, b i ≠ 0) → Function.Injective α → IsValExistsPred44 b 2 α x → IsArtinGaloisEqZeroPred4 (16 * finrank ℚ F) ε C →
    (1 - 3 * ε) * ht x ≤ 16 * (1 + ε) * (primeSpectrumIdealNormIdealDef_4 b + primeSpectrumDiscrFinrankDef F + 3) + 16 * C + 3 * ∑ i, ht (α i) + 10

def FinrankInjSumStruct6 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 4 → F) (x : F)
  (ε C : ℝ), (∀ i, b i ≠ 0) → Function.Injective α → IsValExistsPred44 b 3 α x → IsArtinGaloisEqZeroPred4 (54 * finrank ℚ F) ε C →
    (2 - ε) * ht x ≤ 9 * (1 + ε) * (primeSpectrumIdealNormIdealDef_4 b + primeSpectrumDiscrFinrankDef F + 5) + 9 * C + 6 * ∑ i, ht (α i) + 30

def FinrankInjSumStruct : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 3 → F) (x : F)
  (n : ℕ) (ε C : ℝ), 0 < n → (∀ i, b i ≠ 0) → Function.Injective α → IsValExistsPred44 b n α x →
    IsArtinGaloisEqZeroPred4 (finrank ℚ F) ε C →
    (1 - 3 * (1 + ε) / n) * ht x ≤ (1 + ε) * (primeSpectrumIdealNormIdealDef_4 b + primeSpectrumDiscrFinrankDef F + 1) + C + 3 * ∑ i, ht (α i) + 10

def IsArtinGaloisEqPred1188 : Prop := ∀ (m d : ℕ) (C : ℝ), IsArtinGaloisEqZeroPred4 (54 * m.factorial * d) (1 / 67) C → IsFinrankNatDegLePred m d (17 * C)

def IsLogLePred30 : Prop :=
  (∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (x : F),
    ht (algebraMap F L x) = ht x) ∧
  ∀ (F : Type) [Field F] [NumberField F] (x y : F) (n : ℕ), 0 ≤ ht x ∧ ht x⁻¹ = ht x ∧ ht (-x) = ht x ∧
    ht (x ^ n) = n * ht x ∧ ht (x * y) ≤ ht x + ht y ∧ ht (x + y) ≤ ht x + ht y + Real.log 2 ∧ ht (n : F) = Real.log n

def PrimeSpectrumIdealDerivStruct2 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (θ : L)
  (G : F[X]) (P : HeightOneSpectrum (𝓞 L)), IntermediateField.adjoin F {θ} = ⊤ → G.Monic → aeval θ G = 0 →
    (∀ i, P.valuation L (algebraMap F L (G.coeff i)) ≤ 1) →
    ∃ δ ∈ differentIdeal (𝓞 F) (𝓞 L), P.valuation L (δ : L) = P.valuation L (aeval θ (derivative G))

def PrimeSpectrumIdealNormIdealStruct16 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (k : HeightOneSpectrum (𝓞 L) →₀ ℤ),
    (∀ P, ∃ δ ∈ differentIdeal (𝓞 F) (𝓞 L), WithZero.exp (-k P) ≤ P.valuation L (δ : L)) →
    primeSpectrumDiscrFinrankDef L ≤ primeSpectrumDiscrFinrankDef F + (k.sum fun P j => j * Real.log (Ideal.absNorm P.asIdeal)) / finrank ℚ L

def LogValStruct : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [Finite ι]
  (b : ι → F) (n : ℕ) (z : F) (β : L), n = 2 ∨ n = 3 → (∀ i, b i ≠ 0) → z ≠ 0 → β ^ n = algebraMap F L z →
    IntermediateField.adjoin F {β} = ⊤ → (∀ v, CoreArithmeticNs3170 b v → ∃ w : F, v.valuation F z = v.valuation F w ^ n) →
    primeSpectrumIdealNormIdealDef_4 (algebraMap F L ∘ b) + primeSpectrumDiscrFinrankDef L ≤ primeSpectrumIdealNormIdealDef_4 b + primeSpectrumDiscrFinrankDef F + Real.log n
def IsArtinGaloisEqPred1968 : Prop := PrimeSpectrumIdealDerivStruct2 → PrimeSpectrumIdealNormIdealStruct16 → LogValStruct

def IsFinrankLogValExistsPred : Prop := ∀ (k : ℕ) (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (n : ℕ)
  (z : Fin k → F), n = 2 ∨ n = 3 → (∀ i, b i ≠ 0) → (∀ j, z j ≠ 0) →
    (∀ j v, CoreArithmeticNs3170 b v → ∃ w : F, v.valuation F (z j) = v.valuation F w ^ n) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (r : Fin k → L),
      finrank ℚ L ≤ n ^ k * finrank ℚ F ∧ (∀ j, r j ^ n = algebraMap F L (z j)) ∧
      primeSpectrumIdealNormIdealDef_4 (algebraMap F L ∘ b) + primeSpectrumDiscrFinrankDef L ≤ primeSpectrumIdealNormIdealDef_4 b + primeSpectrumDiscrFinrankDef F + k * Real.log n
def IsArtinGaloisEqPred1320 : Prop := LogValStruct → IsFinrankLogValExistsPred

def IsArtinGaloisEqPred940 : Prop := ∀ (F L ι κ : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (b : ι → F) (n : ℕ) (α : κ → F) (x : F), IsValExistsPred44 b n α x →
    IsValExistsPred44 (algebraMap F L ∘ b) n (algebraMap F L ∘ α) (algebraMap F L x)

def IsMatrixLinearPropPred40 {F : Type} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (k : ℕ) (u : F) : Prop :=
  ∀ y, y = u ∨ y = u - 1 ∨ y = u⁻¹ → v y < 1 → v y ≤ WithZero.exp (-k : ℤ)

def LogValStruct2 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (k : ℕ) (u : F), 0 < k →
  (∀ i, b i ≠ 0) → u ≠ 0 → u ≠ 1 → (∀ v, CoreArithmeticNs3170 b v → IsMatrixLinearPropPred40 (v.valuation F) k u) →
    logarithmicRadical u ≤ primeSpectrumIdealNormIdealDef_4 b + (3 * ht u + Real.log 2) / k

def ArtinGaloisStruct206 : Prop := ∀ (F : Type) [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (r : Fin 4 → F),
  v 2 = 1 → (∀ i j, i ≠ j → v (r i ^ 2 - r j ^ 2) = 1) →
    IsMatrixLinearPropPred40 v 4 ((r 0 - r 1) * (r 2 - r 3) / ((r 0 - r 2) * (r 1 - r 3)))

def ArtinGaloisStruct348 : Prop := ∀ (F : Type) [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (ζ X Y Z : F),
  ζ ^ 2 + ζ + 1 = 0 → v 3 = 1 → v (X ^ 3 - Y ^ 3) = 1 → v (Y ^ 3 - Z ^ 3) = 1 → v (Z ^ 3 - X ^ 3) = 1 →
    IsMatrixLinearPropPred40 v 9 (-((X - ζ * Y) * (ζ * Y - ζ ^ 2 * Z) * (ζ ^ 2 * Z - X)) / ((X - Y) * (Y - Z) * (Z - X)))

def IsArtinGaloisEqPred788 : Prop := IsLogLePred30 → IsFinrankLogValExistsPred → IsArtinGaloisEqPred940 → LogValStruct2 → ArtinGaloisStruct206 → FinrankInjSumStruct8
def IsArtinGaloisEqPred304 : Prop := IsLogLePred30 → IsFinrankLogValExistsPred → IsArtinGaloisEqPred940 → LogValStruct2 → ArtinGaloisStruct348 → FinrankInjSumStruct6
def IsArtinGaloisEqPred182 : Prop := IsLogLePred30 → LogValStruct2 → FinrankInjSumStruct

def DerivNatDegStruct2 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (f : F[X])
  (ρ : L), aeval ρ f = 0 → aeval ρ (derivative f) ≠ 0 → IntermediateField.adjoin F {ρ} = ⊤ →
    primeSpectrumDiscrFinrankDef L ≤ primeSpectrumDiscrFinrankDef F + f.natDegree * (mvpolyPolySuppDef_64 f + 2)
def IsArtinGaloisEqPred700 : Prop := IsLogLePred30 → PrimeSpectrumIdealDerivStruct2 → PrimeSpectrumIdealNormIdealStruct16 → DerivNatDegStruct2

def CoreArithmeticNs214 : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), Squarefree f →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (α : Fin f.natDegree → L),
    finrank ℚ L ≤ f.natDegree.factorial * finrank ℚ F ∧ Function.Injective α ∧
    f.map (algebraMap F L) = C (algebraMap F L f.leadingCoeff) * ∏ i, (X - C (α i)) ∧
    (∀ i, ht (α i) ≤ mvpolyPolySuppDef_64 f + 1) ∧ primeSpectrumDiscrFinrankDef L ≤ primeSpectrumDiscrFinrankDef F + f.natDegree ^ 2 * (mvpolyPolySuppDef_64 f + 2)
def IsArtinGaloisEqPred1904 : Prop := IsLogLePred30 → DerivNatDegStruct2 → CoreArithmeticNs214

def SumStruct106 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (b : ι → F), (∀ i, b i ≠ 0) →
  0 ≤ primeSpectrumIdealNormIdealDef_4 b ∧ primeSpectrumIdealNormIdealDef_4 b ≤ 2 * ∑ i, ht (b i)

def IsArtinGaloisEqPred24 : Prop := IsLogLePred30 → CoreArithmeticNs214 → SumStruct106 → FinrankInjSumStruct8 → FinrankInjSumStruct6 → FinrankInjSumStruct → IsArtinGaloisEqPred1188
def IsArtinGaloisEqPred1308 : Prop := IsArtinGaloisEqPred1188 → (IsCoreArithmeticExistsPred98 → WittSubspaceNs64) ∧ (IsComputableExistsPred54 → IsComputableExistsPred210)

end Arithmetic2.Superelliptic
