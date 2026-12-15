import Proofs.ArtinGalois.MilnorWoodInjStruct
import Proofs.PolynomialRings.PolynomialRingsNs966Divisorial

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

structure ConvexMeasureNs2086 (d : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  n : ℕ
  y : Fin (d + 2) → K
  T : Fin n → Fin (d + 2)
  D : Basis (Fin n) K (Derivation ℚ K K)
  injective : Function.Injective y
  zero : y 0 = 0
  one : y 1 = 1
  top : gen y = ⊤
  basis : IsTranscendenceBasis ℚ (y ∘ T)
  dual : IsPolynomialRingsEqPred858 D (y ∘ T)

attribute [instance] ConvexMeasureNs2086.field ConvexMeasureNs2086.charZero

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def ArtinGaloisNs30 (s : ℕ) (τ : Fin n → K) (O : ValuationSubring K) : Prop := ∃ z : Fin (n - 1) → K, SchemesCurvesSchemeNs O z ∧
  (∀ i, AlgOfSize s τ (z i)) ∧ ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1

def IsSubmoduleEqPred28 (τ : Fin n → K) (l : Fin n) (O : ValuationSubring K) : Prop := IsMvpolyPolyEqPred2 O (Function.update τ l (τ l)⁻¹) l

abbrev submodule_abs_le_of_matrix_lem {N : ℕ} (e : Fin N → K) : Submodule ℚ K := Submodule.span ℚ (Set.range e)
end

namespace ConvexMeasureNs2086
variable {d : ℕ} (X : ConvexMeasureNs2086 d)

abbrev τ : Fin X.n → X.K := X.y ∘ X.T
def ConvexMeasureNs1988 (s : ℕ) {N : ℕ} (e : Fin N → X.K) : Prop := N ≤ s ∧ ∀ i, AlgOfSize s X.τ (e i)
def CoreArithmeticNs3170 (O : ValuationSubring X.K) : Prop := SchemesCurvesSchemeNs O X.y ∧ ∀ a b, a ≠ b → O.valuation (X.y a - X.y b) = 1
def Le (O : ValuationSubring X.K) (m : ℕ) (f : X.K) (u : Fin X.n → X.K) : Prop :=
  O.valuation f ≤ O.valuation (matrixLinearDef_1496 X.D u) ^ m
def CoreArithmeticNs2582 (m : ℕ) (f : X.K) : Prop := ∀ O, IsDivisorial X.n O → ∃ u, X.Le O m f u
def IsForm (m : ℕ) (f : X.K) : Prop :=
  ∀ O, IsDivisorial X.n O → ∃ u, (X.CoreArithmeticNs3170 O → ∀ i, O.valuation (u i) = 1) ∧ X.Le O m f u
def IsValExistsPred84 (O : ValuationSubring X.K) (L m : ℕ) (f : X.K) : Prop := ∃ u, (∀ i, O.valuation (u i) = 1) ∧
  (X.Le O m f u ∨ ∃ π ≠ (0 : X.K), O.valuation π < 1 ∧ 1 ≤ O.valuation (π ^ L * matrixLinearDef_1496 X.D u))
def WittSubspaceNs266 (L m j : ℕ) (f : X.K) : Prop := (∀ a, X.CoreArithmeticNs2582 m (X.y a ^ j * f)) ∧ ∀ O, X.CoreArithmeticNs3170 O → X.IsValExistsPred84 O L m f
def ArtinGaloisNs3030 (s : ℕ) (b : X.K) (S : Set X.K) : Prop :=
  ∃ O l, ArtinGaloisNs30 s X.τ O ∧ AlgOfSize s X.τ l ∧ b * l ∉ O ∧ ∀ f ∈ S, f * l ∈ O
end ConvexMeasureNs2086

def IsMvpolyPolyPrimeLtPred4 : Prop := ∀ (d : ℕ) (X : ConvexMeasureNs2086 d) (O : ValuationSubring X.K),
  (∀ q : MvPolynomial (Fin X.n) ℚ, Prime q → SchemesCurvesSchemeNs O X.τ → O.valuation (aeval X.τ q) < 1 →
    (∀ c : MvPolynomial (Fin X.n) ℚ, ¬ q ∣ c → O.valuation (aeval X.τ c) = 1) →
      IsDivisorial X.n O ∧ ∀ u, aeval X.τ q * matrixLinearDef_1496 X.D u ∈ O) ∧
  ∀ l, IsSubmoduleEqPred28 X.τ l O → IsDivisorial X.n O ∧ ∀ u, matrixLinearDef_1496 X.D u ∈ O

def MvpolyPolyValStruct4 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (u : Fin n → K)
  (D : Fin n → Derivation ℚ K K), AlgebraicIndependent ℚ u → IsPolynomialRingsEqPred858 D u → SchemesCurvesSchemeNs O u → (∀ j, ∀ x ∈ O, D j x ∈ O) →
    ∃ I : Fin (n - 1) → Fin n, ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval (u ∘ I) P) = 1

def IsPadicNormPadicValExpExistsPred : Prop := ∀ (d : ℕ) (X : ConvexMeasureNs2086 d) (O : ValuationSubring X.K) (π : X.K), IsDivisorial X.n O → π ≠ 0 →
  O.valuation π < 1 → ∃ u₀, (∀ i, O.valuation (u₀ i) = 1) ∧ ∀ u, X.Le O 1 (π * matrixLinearDef_1496 X.D u) u₀

def MatrixLinearDefsNs2 : Prop := ∀ (d L m j : ℕ) (X : ConvexMeasureNs2086 d) (b : X.K) (Δ : MvPolynomial (Fin (d + 2)) ℤ), X.WittSubspaceNs266 L m (j + 1) b →
  Δ.totalDegree ≤ L → aeval X.y Δ * b ∈ Algebra.adjoin ℚ (Set.range X.y) →
    ∀ a, X.IsForm (m * L) (X.y a ^ (j * L) * (b ^ L * aeval X.y Δ))

variable (G : ℕ → ℕ)

def IsMvpolyPolyValExistsPred : Prop := ∀ (g d : ℕ) (X : ConvexMeasureNs2086 d), X.ConvexMeasureNs1988 g X.y → ∃ H : MvPolynomial (Fin X.n) ℤ, H ≠ 0 ∧
  Bounded2 (G g) H ∧ ∀ O : ValuationSubring X.K, SchemesCurvesSchemeNs O X.τ → O.valuation (aeval X.τ H) = 1 →
    X.CoreArithmeticNs3170 O ∧ ∀ x, IsIntegral (ring X.τ) x → ∀ j, X.D j x ∈ O

def CardNatDegStruct : Prop := ∀ (g d : ℕ) (X : ConvexMeasureNs2086 d), X.ConvexMeasureNs1988 g X.y → ∃ H : MvPolynomial (Fin X.n) ℤ, H ≠ 0 ∧
  Bounded2 (G g) H ∧ ∀ m f, X.IsForm m f → IsIntegral (ring X.τ) (aeval X.τ H ^ m * f)

def IsPolynomialRingsExistsPred324 : Prop := ∀ (g d : ℕ) (X : ConvexMeasureNs2086 d), X.ConvexMeasureNs1988 g X.y → ∃ (N : ℕ) (e : Fin N → X.K), X.ConvexMeasureNs1988 (G g) e ∧
  ∀ x, IsIntegral (ring X.τ) x → (∀ l O, IsSubmoduleEqPred28 X.τ l O → x / X.τ l ^ g ∈ O) → x ∈ submodule_abs_le_of_matrix_lem e

def IsPolynomialRingsExistsPred190 : Prop := ∀ (g d m : ℕ) (X : ConvexMeasureNs2086 d), X.ConvexMeasureNs1988 g X.y → m ≤ g → ∃ (N : ℕ) (e : Fin N → X.K),
  X.ConvexMeasureNs1988 (G g) e ∧ ∀ f, X.IsForm m f → f ∈ submodule_abs_le_of_matrix_lem e

def IsPolynomialRingsExistsPred108 : Prop := ∀ (s d m N : ℕ) (X : ConvexMeasureNs2086 d) (e : Fin N → X.K), X.ConvexMeasureNs1988 s X.y → X.ConvexMeasureNs1988 s e → m ≤ s →
  ∀ f ∈ submodule_abs_le_of_matrix_lem e, X.CoreArithmeticNs2582 m f → ∀ O : ValuationSubring X.K, (∀ q : ℚ, (q : X.K) ∈ O) → ∃ u, X.ConvexMeasureNs1988 (G s) u ∧ X.Le O m f u

def IsPolynomialRingsExistsPred268 : Prop := ∀ (s d N : ℕ) (X : ConvexMeasureNs2086 d) (w : Fin N → X.K) (φ : X.K) (O : ValuationSubring X.K),
  X.ConvexMeasureNs1988 s X.y → X.ConvexMeasureNs1988 s w → (∀ i, X.τ i ∈ gen w) → SchemesCurvesSchemeNs O w → φ ∉ O → ∃ O', ArtinGaloisNs30 (G s) X.τ O' ∧ SchemesCurvesSchemeNs O' w ∧ φ ∉ O'

def CutOutInWeight : Prop := ∀ (s d N : ℕ) (X : ConvexMeasureNs2086 d) (φ : Fin N → X.K) (O : ValuationSubring X.K), X.ConvexMeasureNs1988 s X.y → X.ConvexMeasureNs1988 s φ →
  ArtinGaloisNs30 s X.τ O → (∃ l, φ l ∉ O) → ∃ a : Fin N → ℤ, a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 2 ^ G s) ∧
    ∀ c : Fin N → ℚ, ∑ i, c i • φ i ∈ O → ∑ i, c i * a i = 0

def IsAbsLePred162 : Prop := ∀ (s d m N : ℕ) (X : ConvexMeasureNs2086 d) (e : Fin N → X.K) (b : X.K), X.ConvexMeasureNs1988 s X.y → X.ConvexMeasureNs1988 s e → m ≤ s →
  ¬ X.CoreArithmeticNs2582 m b → X.ArtinGaloisNs3030 (G s) b {f | f ∈ submodule_abs_le_of_matrix_lem e ∧ X.CoreArithmeticNs2582 m f}

def IsCoreArithmeticExistsPred14 : Prop := ∀ (s d m : ℕ) (X : ConvexMeasureNs2086 d) (b : X.K) (O : ValuationSubring X.K) (u : Fin X.n → X.K), X.ConvexMeasureNs1988 s X.y →
  m ≤ s → AlgOfSize s X.τ b → X.CoreArithmeticNs3170 O → X.ConvexMeasureNs1988 s u → (∀ i, O.valuation (u i) = 1) → matrixLinearDef_1496 X.D u ≠ 0 →
  X.Le O m b u ∨ (∃ u', X.ConvexMeasureNs1988 (G s) u' ∧ (∀ i, O.valuation (u' i) = 1) ∧
    O.valuation (matrixLinearDef_1496 X.D u) < O.valuation (matrixLinearDef_1496 X.D u')) ∨ X.ArtinGaloisNs3030 (G s) b {f | X.IsForm m f}

def IsAbsLePred6 : Prop := ∀ (s d L m : ℕ) (X : ConvexMeasureNs2086 d) (b : X.K) (O : ValuationSubring X.K), X.ConvexMeasureNs1988 s X.y → 0 < L →
  L ≤ s → m ≤ s → AlgOfSize s X.τ b → X.CoreArithmeticNs3170 O → X.IsValExistsPred84 O L m b ∨ X.ArtinGaloisNs3030 (G s) b {f | X.IsForm m f}

def CoreArithmeticNs24 : Prop := ∀ (s d L m j N : ℕ) (X : ConvexMeasureNs2086 d) (e : Fin (N + 1) → X.K), X.ConvexMeasureNs1988 s X.y → X.ConvexMeasureNs1988 s e → 0 < L →
  L + m + j ≤ s → (∃ l, ¬ X.WittSubspaceNs266 L m j (e l)) → ∃ e' : Fin N → X.K, X.ConvexMeasureNs1988 (G s) e' ∧ (∀ i, e' i ∈ submodule_abs_le_of_matrix_lem e) ∧
    ∀ f ∈ submodule_abs_le_of_matrix_lem e, (∀ a, X.IsForm m (X.y a ^ j * f)) → f ∈ submodule_abs_le_of_matrix_lem e'

def IsWittSubspaceExistsPred2 : Prop := ∀ (s d L m j N : ℕ) (X : ConvexMeasureNs2086 d) (e : Fin N → X.K), X.ConvexMeasureNs1988 s X.y → X.ConvexMeasureNs1988 s e → 0 < L →
  L + m + j ≤ s → ∀ f ∈ submodule_abs_le_of_matrix_lem e, f ≠ 0 → (∀ a, X.IsForm m (X.y a ^ j * f)) →
    ∃ b ∈ submodule_abs_le_of_matrix_lem e, b ≠ 0 ∧ AlgOfSize (G s) X.τ b ∧ X.WittSubspaceNs266 L m j b

def IsPolynomialRingsExistsPred382 : Prop := ∀ (g d : ℕ) (X : ConvexMeasureNs2086 d), X.ConvexMeasureNs1988 g X.y → ∃ (m j : ℕ) (f : X.K), 0 < m ∧ m + j ≤ G g ∧
  g * m ≤ (g + 1) * j ∧ f ≠ 0 ∧ AlgOfSize (G g) X.τ f ∧ ∀ a, X.IsForm m (X.y a ^ j * f)

def IsPolynomialRingsEqPred324 : Prop := PolynomialRingsNs1984 → PolynomialRingsStruct372 → MatrixLinearNs2156 → IsMvpolyPolyPrimeLtPred4
def IsPolynomialRingsEqPred1430 : Prop := PolynomialRingsNs1742 → MvpolyPolyValStruct4
def IsPolynomialRingsEqPred1668 : Prop := PolynomialRingsStruct372 → MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2526.PolynomialRingsStruct226 → IsPadicNormPadicValExpExistsPred
def IsPolynomialRingsEqPred1312 : Prop := IsPadicNormPadicValExpExistsPred → MatrixLinearDefsNs2
def IsPolynomialRingsEqPred1684 : Prop := PolynomialRingsNs22 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → AbelianHeightsNs20 G → IsMvpolyPolyValExistsPred G'
def WittSubspaceNs1030 : Prop := MatrixLinearNs2526.MvpolyPolyPrimeStruct40 → IsMvpolyPolyPrimeLtPred4 → ∀ G, IsMvpolyPolyValExistsPred G → CardNatDegStruct G
def IsPolynomialRingsEqPred1048 : Prop := MatrixLinearNs2526.MvpolyPolyPrimeStruct40 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → AbelianHeightsNs20 G → IsPolynomialRingsExistsPred324 G'
def IsPolynomialRingsEqPred864 : Prop := IsMvpolyPolyPrimeLtPred4 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → CardNatDegStruct G → IsPolynomialRingsExistsPred324 G → IsPolynomialRingsExistsPred190 G'
def IsPolynomialRingsEqPred338 : Prop := MatrixLinearNs2526.MvpolyPolyPrimeStruct40 → ∀ G, PolynomialRingsNs10.PolynomialRingsNs292 G → IsPolynomialRingsExistsPred268 G
def IsArtinGaloisEqPred1278 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → CutOutInWeight G'
def IsPolynomialRingsEqPred1146 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → IsPolynomialRingsExistsPred108 G → IsPolynomialRingsExistsPred268 G → IsAbsLePred162 G'
def WittSubspaceNs1068 : Prop := MatrixLinearNs2156 → MvpolyPolyValStruct4 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → ArtinGaloisNs748 G → CoreArithmeticNs50 G → IsCoreArithmeticExistsPred14 G'
def IsPolynomialRingsEqPred98 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → IsCoreArithmeticExistsPred14 G → IsAbsLePred6 G'
def AbelianHeightsNs546 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → CutOutInWeight G → IsAbsLePred162 G → IsAbsLePred6 G → CoreArithmeticNs24 G'
def IsCoreArithmeticEqPred2550 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → CoreArithmeticNs24 G → IsWittSubspaceExistsPred2 G'
def IsPolynomialRingsEqPred434 : Prop := InjValStruct → MatrixLinearDefsNs2 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsPolynomialRingsExistsPred190 G → IsWittSubspaceExistsPred2 G → IsPolynomialRingsExistsPred382 G'

end Arithmetic2.MilnorWood.PolynomialRingsNs966
