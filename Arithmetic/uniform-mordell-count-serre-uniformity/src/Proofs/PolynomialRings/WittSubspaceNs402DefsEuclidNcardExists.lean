module
public import Proofs.MatrixLinear.CurvesDefsCombinatoricsGraphNs10
public import Proofs.AbelianHeights.CorollariesDefsAbsPoly
public import Proofs.AbelianHeights.CorollariesWittSubspaceNs508

@[expose] public section

noncomputable section
namespace Corollaries.WittSubspaceNs402
open NumberField IsDedekindDomain Module Real AbcStatement IntermediateField
open Corollaries.Curves Corollaries.ArtinGaloisNs490

def IsEuclidNcardExistsPred8 : Prop := ∃ N : ℕ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsEuclidExistsPred S → N < S.encard →
  ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def IsEuclidNcardExistsPred2 : Prop := ∃ N : ℕ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsEuclidExistsPred S →
  (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) → (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) →
    S.encard ≤ N

def IsComputableEqPred : Prop := IsMvpolyPolyIdealExistsPred134 abelianHeightsDef_684 → IsPolyFinrankNcardExistsPred → IsFinrankNcardExistsPred4 → IsEuclidNcardExistsPred8 ∧ IsEuclidNcardExistsPred2

section Defs
variable {K : Type} [Field K] [NumberField K]

def IsPolynomialRingsExistsPred344 (σ : K ≃ₐ[ℚ] K) (S : Set K) : Prop := ∀ z ∈ S, ∀ w ∈ S, ∃ q : ℚ, (z - w) * σ (z - w) = (q : K) ^ 2

def IsNcardAbsEqZeroPred4 (σ : K ≃ₐ[ℚ] K) (S : Set K) (B : ℕ) : Prop := ∀ a b c d : K, (a, b, c, d) ≠ (0, 0, 0, 0) →
  {z ∈ S | a * z * σ z + b * z + c * σ z + d = 0}.encard ≤ B

def tensorLiouvilleDef_8 (a b c z : K) : K := (a - c) * (z - b) / ((a - b) * (z - c))

def mass_2 {N : ℕ} (e e' : Fin N → K) (Q : HeightOneSpectrum (𝓞 K) → Prop) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : CoreArithmeticNs1506 e v ∧ CoreArithmeticNs1506 e' v ∧ Q v), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ K

def matrixLinearDef_792 {N : ℕ} (e e' : Fin N → K) (x : K) : ℝ := logHeightFinrankDef (abelianHeightsDef_388 e x) -
  mass_2 e e' fun v => 1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1

def IsValExistsPred58 {N : ℕ} (e e' : Fin N → K) (x : K) : ℝ :=
  mass_2 e e' fun v => ∃ a, v.valuation K (x - e a) = WithZero.exp (-1 : ℤ)
end Defs

def IsFinrankNcardExistsPred8 : Prop := ∀ B, ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → σ ≠ 1 → IsPolynomialRingsExistsPred344 σ S → IsNcardAbsEqZeroPred4 σ S B → S.encard ≤ N

def IsLinearRecurrenceEventuallyPred4 : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (a b c : K),
  a ≠ b → a ≠ c → b ≠ c → Set.InjOn (tensorLiouvilleDef_8 a b c) {c}ᶜ ∧
    (∀ z, z ≠ c → ht z ≤ ht (tensorLiouvilleDef_8 a b c z) + C * (1 + ht a + ht b + ht c)) ∧
    (∀ a' b' c' z, a' ≠ c → b' ≠ c → c' ≠ c → z ≠ c →
      tensorLiouvilleDef_8 (tensorLiouvilleDef_8 a b c a') (tensorLiouvilleDef_8 a b c b') (tensorLiouvilleDef_8 a b c c') (tensorLiouvilleDef_8 a b c z) = tensorLiouvilleDef_8 a' b' c' z) ∧
    (a ∈ S → b ∈ S → c ∈ S → IsPolynomialRingsExistsPred344 σ S → IsPolynomialRingsExistsPred344 σ (tensorLiouvilleDef_8 a b c '' (S \ {c}))) ∧
    ∀ B, IsNcardAbsEqZeroPred4 σ S B → IsNcardAbsEqZeroPred4 σ (tensorLiouvilleDef_8 a b c '' (S \ {c})) B

def IsMvpolyPolyFinrankExistsPred110 : Prop := ∃ C : ℝ, ∀ (a M : ℕ), 4 * M ≤ (a + 1) ^ 2 → ∃ C' : ℝ, ∀ (K : Type) [Field K] [NumberField K]
  (σ : K ≃ₐ[ℚ] K) (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧ (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
      ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ C * a * (ht z + J) + C'

def MvpolyPolyStruct198 : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (M : ℕ) (e : Fin M → K) (z : K)
  (P : MvPolynomial (Fin 2) ℤ), (∀ i, IsSquare ((z - e i) * σ (z - e i))) →
    (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) → MvPolynomial.aeval ![z, σ z] P ≠ 0 →
      IsValExistsPred58 e (σ ∘ e) z ≤ ht (MvPolynomial.aeval ![z, σ z] P) + ht z

def PolynomialRingsStruct28 : Prop := ∀ (K : Type) [Field K] [NumberField K] (M : ℕ) (e e' : Fin M → K) (x : K), 6 ≤ M →
  IsPrimeSpectrumInjNeZeroPred e → (∀ a, x ≠ e a) → ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ht (tensorLiouvilleDef_8 (e a) (e b) (e c) x) ≤ matrixLinearDef_792 e e' x + 3 * IsValExistsPred58 e e' x / M + log 2

def IsDiscrFinrankNcardExistsPred2 : Prop := ∀ (M d : ℕ), ∀ η > (0 : ℝ), ∃ (R : ℕ) (C : ℝ), ∀ (K : Type) [Field K] [NumberField K]
  (e e' : Fin M → K) (T : Set K), finrank ℚ K = d → IsPrimeSpectrumInjNeZeroPred e → IsPrimeSpectrumInjNeZeroPred e' → R < T.encard →
    ∃ x ∈ T, (∀ a, x ≠ e a) ∧
      matrixLinearDef_792 e e' x ≤ η * (ht x + sumDef_416 e + sumDef_416 e' + log |(discr K : ℝ)|) + C

def IsMvpolyPolyFinrankExistsPred92 : Prop := ∀ B, ∃ n N : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → IsPolynomialRingsExistsPred344 σ S → IsNcardAbsEqZeroPred4 σ S B → N < S.encard →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ n) ∧
      {z ∈ tensorLiouvilleDef_8 a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ N

def PolyDerivStruct2 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : Polynomial (Polynomial k)) (t y : K)
  (a b : k), IsModel G t y → G.evalEval a b = 0 → G.derivative.evalEval a b ≠ 0 →
    ∃ (φ : K →ₐ[k] LaurentSeries k) (s : PowerSeries k), PowerSeries.constantCoeff s = b ∧ φ y = (s : LaurentSeries k) ∧
      φ t = ((PowerSeries.C a + PowerSeries.X : PowerSeries k) : LaurentSeries k)

def IsCoreArithmeticFrequentlyPred : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (A : Finset k),
  MatrixLinearNs232 k K → Transcendental k t → 2 * finrank k⟮t⟯ K < A.card →
    (∀ c ∈ A, ∃ (O : ValuationSubring K) (y : K), (∀ x : k, algebraMap k K x ∈ O) ∧ O.valuation y < 1 ∧
      O.valuation (t - algebraMap k K c) < O.valuation y) → 2 ≤ genus k K

def IsPolyExistsPred4 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E]
  [Algebra k E] [Algebra K E] [IsScalarTower k K E] (G φ : Polynomial (Polynomial k)) (t y : K) (r : E),
    IsModel G t y → DegreeLe G n → DegreeLe φ n → MatrixLinearNs232 k E → K⟮r⟯ = ⊤ →
      r ^ 2 = algebraMap K E (φ.eval₂ (Polynomial.aeval t : Polynomial k →ₐ[k] K).toRingHom y) → genus k E ≤ c

def IsPolyFinrankIrredExistsPred : Prop := ∀ n d, ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F] (G : Polynomial (Polynomial F))
  (T : Set (F × F)), finrank ℚ F = d → Irreducible G → 2 ≤ G.natDegree → DegreeLe G n →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0) → (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ N

def IsEuclidNcardExistsPred : Prop := ∃ B : ℕ, ∀ S T : Set (EuclideanSpace ℝ (Fin 2)), IsEuclidExistsPred S → T ⊆ S → B < T.encard →
  (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
    ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def IsPolynomialRingsEqPred1706 : Prop := IsAbelianHeightsNePred6 → PolynomialRingsStruct28
def IsPolynomialRingsEqPred1410 : Prop := IsMvpolyPolyIdealExistsPred134 abelianHeightsDef_684 → IsAbelianHeightsExistsPred274 → IsDiscrFinrankNcardExistsPred2
def IsArtinGaloisEqPred1648 : Prop := IsLinearRecurrenceEventuallyPred4 → IsMvpolyPolyFinrankExistsPred110 → MvpolyPolyStruct198 → PolynomialRingsStruct28 → IsDiscrFinrankNcardExistsPred2 →
  Arithmetic2.AbelianHeightsNs460.CombinatoricsGraphNs18 → Arithmetic2.AbelianHeightsNs460.IsLogHeightFinrankNcardExistsPred → IsMvpolyPolyFinrankExistsPred92
def IsPolynomialRingsEqPred1284 : Prop := ArtinGaloisNs2778 → WittSubspaceNs276 → LinIndepSubmoduleBijStruct → IsCoreArithmeticFrequentlyPred
def IsPolynomialRingsEqPred1586 : Prop := WittSubspaceNs276 → IsPolyExistsPred4
def IsPolynomialRingsEqPred466 : Prop := PolyDerivStruct2 → IsCoreArithmeticFrequentlyPred → IsPolyExistsPred4 → IsFinrankNcardExistsPred4 → IsPolyFinrankIrredExistsPred
def IsPolynomialRingsEqPred350 : Prop := IsLinearRecurrenceEventuallyPred4 → IsMvpolyPolyFinrankExistsPred92 → IsPolyFinrankIrredExistsPred → IsFinrankNcardExistsPred8
def IsPolynomialRingsEqPred1394 : Prop := IsPolyFinrankNcardExistsPred → IsEuclidNcardExistsPred
def IsPolynomialRingsEqPred1616 : Prop := IsAbelianHeightsExistsPred156 → IsSqrtExistsPred18 → IsFinrankNcardExistsPred8 → IsEuclidNcardExistsPred → IsEuclidNcardExistsPred8
def IsPolynomialRingsEqPred1614 : Prop := IsEuclidNcardExistsPred8 → IsEuclidNcardExistsPred2

end Corollaries.WittSubspaceNs402
