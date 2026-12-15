import Proofs.ArtinGalois.LogCotangentMvpolyPolyPred14
import Proofs.PolynomialRings.LogCotangentMvpolyPolyTot

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

def MatrixLinearNs708.IsMvpolyPolyAbsNeZeroPred (S : MatrixLinearNs708) (g : ℕ) (θ : S.k) : Prop :=
  S.PolynomialRingsNs1340 g θ ∧ ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
    (Z : S.G.CoreArithmeticNs62 K₀) (h_eq_hyp_7248 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.PolynomialRingsNs1212 g Z h_eq_hyp_7248 ζ T₀ ∧ S.abelianHeightsDef_224 Z = Set.univ

def MatrixLinearNs708.IsArtinGaloisMemPred8 (S : MatrixLinearNs708) (N : ℕ) (x : S.G.CoreArithmeticNs62 S.E) : Prop :=
  ∀ O : ValuationSubring S.E, (N : S.E)⁻¹ ∈ O → S.Integral O x

variable (G : ℕ → ℕ)

def IsPolyExistsPred2 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.IsMvpolyPolyAbsNeZeroPred g θ → ∀ O : ValuationSubring S.E, S.ArtinGaloisNs3078 O →
    (∀ u : S.G.CoreArithmeticNs62 S.E, IsOfFinAddOrder u → S.Integral O u) →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → q ≤ g → IsNormLePred4 O q σ → ∃ Φ : Polynomial ℤ, IsPolyPolyExistsPred Φ ∧
      CoeffStruct26 (G g) Φ ∧ ∀ u : S.G.CoreArithmeticNs62 S.E, IsOfFinAddOrder u → S.CoreArithmeticNs22 O (Polynomial.aeval (S.arithmeticAction σ) Φ u) 0

def IsArtinGaloisExistsPred456 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.IsMvpolyPolyAbsNeZeroPred g θ → ∃ V : Finset S.E, PolynomialRingsNs2214 (G g) V ∧
    ∀ (m : ℕ) (u : S.G.CoreArithmeticNs62 S.E) y b, m ≠ 0 → m ≤ g → m • u = 0 → u.ConvexMeasureNs74 y → y b = 1 → ∀ l, y l ∈ V

def IsArtinGaloisExistsPred174 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.IsMvpolyPolyAbsNeZeroPred g θ → ∃ V : Finset S.E, PolynomialRingsNs2214 (G g) V ∧
    ∀ O : ValuationSubring S.E, (∀ t ∈ V, t ∈ O) → S.ArtinGaloisNs3078 O

def IsFinrankPrimeCardExistsPred : Prop :=
  ∀ (g N : ℕ) (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (V : Finset E),
    N ≠ 0 → N.primeFactors.card ≤ g → PolynomialRingsNs2214 g V → ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ ¬ p ∣ N ∧
      g < p ∧ p ≤ G g ∧ O.valuation (p : E) < 1 ∧
      (∀ t ∈ V, t ∈ O) ∧ ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ q ≤ p ^ (finrank ℚ k * finrank k F) ∧ IsNormLePred4 O q σ) ∧
          {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F.fixingSubgroup, IsNormLePred4 O 1 τ → τ a = a) ∧
            O.valuation a = γ}.encard ≤ (finrank ℚ k * finrank k F + 1 : ℕ)

def IsMvpolyPolyExistsPred300 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.IsMvpolyPolyAbsNeZeroPred g θ →
    ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.CoreArithmeticNs62 L) o b T (H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)), S.PolynomialRingsNs1212 g δ o b T → S.abelianHeightsDef_224 δ = H →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.IsAbelianHeightsEqZeroPred8 o e → (0 : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E) (V : Finset S.E), n ≠ 0 ∧ n ≤ G g ∧
      PolynomialRingsNs2214 (G g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ (p : S.G.CoreArithmeticNs62 S.E) x, p.ConvexMeasureNs74 x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.CoreArithmeticNs62 S.E,
        p'.ConvexMeasureNs74 (fun l => eval x (f l)) ∧ p' - n • p ∈ H ∧
          ∀ s ∈ H, ∀ y, (p + s).ConvexMeasureNs74 y → y o = 1 → eval y (f o) ≠ 0 → p'.ConvexMeasureNs74 fun l => eval y (f l)

def IsPolyFinrankCardExistsPred : Prop :=
  ∀ (S : MatrixLinearNs708) (g N : ℕ) (θ : S.k), S.IsMvpolyPolyAbsNeZeroPred g θ → N ≠ 0 → N.primeFactors.card ≤ g → S.G.IsMvpolyPolyPropPred14 N →
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.CoreArithmeticNs62 Ω) o ξ T (Ψ : S.PolynomialRingsNs368 g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ), PolynomialRingsNs2214 (G g) V ∧ Ψ.V ⊆ V ∧
      σ ∈ F.fixingSubgroup ∧ (∀ t ∈ V, σ t = t) ∧ IsPolyPolyExistsPred Φ ∧ CoeffStruct26 (G g) Φ ∧
      ∀ (x : S.G.CoreArithmeticNs62 S.E) w (n : ℕ), x.ConvexMeasureNs74 w → General (G g) ξ T w → n ≠ 0 → S.IsArtinGaloisMemPred8 N x →
        (∀ τ ∈ F.fixingSubgroup, S.arithmeticAction τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          Polynomial.aeval (S.arithmeticAction σ) Φ (S.arithmeticAction τ x - x) ∈ Ψ.H

def IsFinrankCardExistsPred18 : Prop :=
  ∀ (S : MatrixLinearNs708) (g N : ℕ) (θ : S.k), S.IsMvpolyPolyAbsNeZeroPred g θ → N ≠ 0 → N.primeFactors.card ≤ g → S.G.IsMvpolyPolyPropPred14 N →
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.CoreArithmeticNs62 Ω) o ξ T (Ψ : S.PolynomialRingsNs368 g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (R : ℕ), PolynomialRingsNs2214 (G g) V ∧ Ψ.V ⊆ V ∧ R ≠ 0 ∧ R ≤ G g ∧
      ∀ (x : S.G.CoreArithmeticNs62 S.E) w (n : ℕ), x.ConvexMeasureNs74 w → General (G g) ξ T w → n ≠ 0 → S.IsArtinGaloisMemPred8 N x →
        (∀ τ ∈ F.fixingSubgroup, S.arithmeticAction τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          R • (S.arithmeticAction τ x - x) ∈ Ψ.H

def IsArtinGaloisEqPred1348 : Prop := ArtinGaloisNs2028 → MatrixLinearNs902 → ArtinGaloisNs1264 → PolynomialRingsNs924 →
  ∀ G G', CoreArithmeticNs78 1 G G' → IsMvpolyPolyTotDegLePred4 G → IsPolyExistsPred2 G'
def IsArtinGaloisEqPred1532 : Prop := ∀ G G' G'', CoreArithmeticNs78 1 G G' → CoreArithmeticNs78 1 G' G'' → PolynomialRingsNs54 G → PolynomialRingsNs788 G G' → PolynomialRingsNs394 G →
  PolynomialRingsNs1600 G → IsArtinGaloisExistsPred456 G''
def IsArtinGaloisEqPred800 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → IsArtinGaloisExistsPred456 G → IsArtinGaloisExistsPred174 G'
def IsArtinGaloisEqPred1044 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → IsFinrankPrimeValExistsPred2 G → IsFinrankPrimeCardExistsPred G'
def IsArtinGaloisEqPred228 : Prop :=
  ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → PolynomialRingsNs1250 G → IsPolynomialRingsEqPred1504 G → IsMvpolyPolyCardExistsPred28 G → IsMvpolyPolyExistsPred300 G'
def IsArtinGaloisEqPred1580 : Prop := PolynomialRingsNs924 → PolynomialRingsNs1814 → CombinatoricsGraphNs320 → ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G →
  IsPolyExistsPred2 G → IsArtinGaloisExistsPred456 G → IsArtinGaloisExistsPred174 G → IsFinrankPrimeCardExistsPred G → PolynomialRingsNs1600 G → IsMvpolyPolyExistsPred300 G → IsPolyFinrankCardExistsPred G'
def IsArtinGaloisEqPred1098 : Prop :=
  ∀ G G', CoreArithmeticNs78 1 G G' → IsPolyFinrankCardExistsPred G → IsPolyNeZeroPred2 G → IsFinrankCardExistsPred18 G'
def IsArtinGaloisEqPred630 : Prop := PolynomialRingsNs924 → ∀ G G' G'', CoreArithmeticNs78 1 G G' → CoreArithmeticNs78 1 G' G'' → PolynomialRingsNs54 G →
  PolynomialRingsNs788 G G' → PolynomialRingsNs1036 G → PolynomialRingsNs394 G → IsPolynomialRingsEqPred460 G → IsFinrankCardExistsPred18 G → IsPolynomialRingsExistsPred202 G →
  IsPolynomialRingsEqPred1072 G → ArtinGaloisBoundsNs4 G → IsArtinGaloisExistsPred174 G → IsPolynomialRingsLePred200 G → IsDiscrFinrankLogExistsPred2 G → IsMvpolyPolyCardNeZeroPred G''

end Corollaries.LogCotangent
