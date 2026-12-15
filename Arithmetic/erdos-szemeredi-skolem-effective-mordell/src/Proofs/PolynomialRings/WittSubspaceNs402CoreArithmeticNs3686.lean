module
public import Proofs.PolynomialRings.WittSubspaceNs402DefsEuclidNcardExists
public import Proofs.ArtinGalois.CurvesFinrankNcardStruct2

@[expose] public section

noncomputable section
namespace Corollaries.WittSubspaceNs402
open NumberField Module Real AbcStatement IntermediateField Arithmetic2.V.EffectiveForm
open Corollaries.Curves Corollaries.ArtinGaloisNs490 Corollaries.CoreArithmeticNs1128

def CoreArithmeticNs3686 (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsEuclidExistsPred S → N < S.encard →
  ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def CoreArithmeticNs2032 (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsEuclidExistsPred S →
  (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) → (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) →
    S.encard ≤ N

def IsWittSubspaceEqPred988 : Prop := ∀ G G' : ℕ → ℕ, CoreArithmeticNs78 1 G G' → IsWittSubspaceLePred134 G → FinrankNcardStruct2 G →
  IsFinrankNcardAbsEqZeroPred G → CoreArithmeticNs3686 (G' 0) ∧ CoreArithmeticNs2032 (G' 0)

def IsNcardLePred2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (a b c z : K), a ≠ b → a ≠ c → b ≠ c → z ≠ c →
  ht z ≤ ht (tensorLiouvilleDef_8 a b c z) + 10 * (1 + ht a + ht b + ht c)

def IsMvpolyPolyFinrankExistsPred38 : Prop := ∀ (a M : ℕ), 4 * M ≤ (a + 1) ^ 2 → ∀ (K : Type) [Field K] [NumberField K]
  (σ : K ≃ₐ[ℚ] K) (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧ (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
      ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ 100 * a * (1 + ht z + J)

def IsDiscrFinrankNcardExistsPred (G : ℕ → ℕ) : Prop := ∀ (k M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K)
  (T : Set K), M ≤ k → finrank ℚ K ≤ k → IsPrimeSpectrumInjNeZeroPred e → IsPrimeSpectrumInjNeZeroPred e' → G k < T.encard → ∃ x ∈ T, (∀ a, x ≠ e a) ∧
    matrixLinearDef_792 e e' x ≤ (ht x + sumDef_416 e + sumDef_416 e' + log |(discr K : ℝ)|) / (k + 1) + G k

def IsMvpolyPolyFinrankExistsPred54 (G : ℕ → ℕ) : Prop := ∀ (B : ℕ) (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → IsPolynomialRingsExistsPred344 σ S → IsNcardAbsEqZeroPred4 σ S B → G B < S.encard →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧
      (∀ i, P.degreeOf i ≤ G B) ∧ {z ∈ tensorLiouvilleDef_8 a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ G B

def IsPolyLePred2 : Prop := ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E]
  [Algebra k E] [Algebra K E] [IsScalarTower k K E] (G φ : Polynomial (Polynomial k)) (t y : K) (r : E),
    IsModel G t y → DegreeLe G n → DegreeLe φ n → MatrixLinearNs232 k E → K⟮r⟯ = ⊤ →
      r ^ 2 = algebraMap K E (φ.eval₂ (Polynomial.aeval t : Polynomial k →ₐ[k] K).toRingHom y) →
        genus k E ≤ (n + 2) ^ 9

def IsPolyFinrankIrredEqZeroPred (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (P : Polynomial (Polynomial F))
  (T : Set (F × F)), Irreducible P → 2 ≤ P.natDegree → DegreeLe P n → (∀ p ∈ T, P.evalEval p.1 p.2 = 0) →
    (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ G (n + finrank ℚ F)

def IsFinrankNcardLePred (G : ℕ → ℕ) : Prop := ∀ (B : ℕ) (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → IsPolynomialRingsExistsPred344 σ S → IsNcardAbsEqZeroPred4 σ S B → S.encard ≤ G B

def IsPolyEuclidNcardExistsPred : Prop := ∀ B : ℕ,
  (∀ f : Polynomial ℚ, f.natDegree = 6 → Squarefree f → (absPolyDef 2 f).encard ≤ B) →
    ∀ S T : Set (EuclideanSpace ℝ (Fin 2)), IsEuclidExistsPred S → T ⊆ S → (B + 3 : ℕ) < T.encard →
      (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
        ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def IsPolynomialRingsEqPred1332 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → IsWittSubspaceLePred134 G → IsDiscrFinrankNcardExistsPred G'
def IsPolynomialRingsEqPred1630 : Prop := IsLinearRecurrenceEventuallyPred4 → IsNcardLePred2 → IsMvpolyPolyFinrankExistsPred38 → MvpolyPolyStruct198 → PolynomialRingsStruct28 →
  ∀ G G' : ℕ → ℕ, Lift G G' → DiscrFinrankLogStruct6 G → IsDiscrFinrankNcardExistsPred G → IsMvpolyPolyFinrankExistsPred54 G'
def IsPolynomialRingsEqPred736 : Prop := WittSubspaceNs276 → IsPolyLePred2
def IsPolynomialRingsEqPred440 : Prop := PolyDerivStruct2 → IsCoreArithmeticFrequentlyPred → IsPolyLePred2 → ∀ G G' : ℕ → ℕ, Lift G G' →
  FinrankNcardStruct2 G → IsPolyFinrankIrredEqZeroPred G'
def IsPolynomialRingsEqPred1360 : Prop := IsLinearRecurrenceEventuallyPred4 → ∀ G G' : ℕ → ℕ, Lift G G' → IsMvpolyPolyFinrankExistsPred54 G → IsPolyFinrankIrredEqZeroPred G →
  IsFinrankNcardLePred G'
def IsPolynomialRingsEqPred1648 : Prop := IsAbelianHeightsExistsPred156 → IsSqrtExistsPred18 → NatDegStruct12 → IsPolyEuclidNcardExistsPred →
  ∀ G G' : ℕ → ℕ, Lift G G' → IsFinrankNcardAbsEqZeroPred G → IsFinrankNcardLePred G → CoreArithmeticNs3686 (G' 0)
def IsPolynomialRingsLePred74 : Prop := ∀ N, 8 ≤ N → CoreArithmeticNs3686 N → CoreArithmeticNs2032 N

end Corollaries.WittSubspaceNs402
