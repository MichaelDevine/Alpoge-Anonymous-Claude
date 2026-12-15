module
public import Proofs.WittSubspace.MatrixLinearNs768MatrixLinearNs82
public import Proofs.WittSubspace.TensorLiouvilleTellNsPolyFinrankTendsto

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open AbcStatement NumberField MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.CoreArithmeticNs144 Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs
open Fintype (card)
variable (G : ℕ → ℕ)

def NcardAbsStruct10 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ), card E.τ ≤ g →
  {f | AlgOfSize g E.y f}.Finite ∧ {f | AlgOfSize g E.y f}.ncard ≤ G g

def IsPolyCoeffNatDegNeZeroPred4 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (P : Polynomial E.K) (x : E.K), card E.τ ≤ g → P ≠ 0 → P.natDegree ≤ g →
  (∀ k, AlgOfSize g E.y (P.coeff k)) → P.eval x = 0 → AlgOfSize (G g) E.y x

def ArtinGaloisNs2460 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K) (x : E.K), E.ConvexMeasureNs1988 g c →
  AlgOfSize g E.y x → IsAlgebraic (gen c) x →
    (minpoly (gen c) x).natDegree ≤ G g ∧ ∀ k, AlgOfSize (G g) E.y ((minpoly (gen c) x).coeff k : E.K)

def IsPolynomialRingsPropPred6 (E : ArtinGaloisNs758) (O : ValuationSubring E.K) (strict : Prop) (D : Derivation ℚ E.K E.K) (L : Set E.K) (g : ℕ) :
    Prop := ∀ f ∈ L, AlgOfSize g E.y f → IsValLePred10 O strict D f

def IsAbsMemPred12 : Prop := ∀ (E : ArtinGaloisNs758) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.ConvexMeasureNs1988 g c → ∀ strict D, IsPolynomialRingsPropPred6 E O strict D (gen c) (G g) →
    IsPolynomialRingsPropPred6 E O strict D {x | IsAlgebraic (gen c) x} g

def IsProdExistsPred18 : Prop := ∀ (E : ArtinGaloisNs758) [IsAlgClosed E.K] (g : ℕ) (γ : Type) [Fintype γ] (c : Option γ → E.K) (f : E.K),
  E.ConvexMeasureNs1988 g c → f ∈ gen c → f ≠ 0 → AlgOfSize g E.y f →
    ∃ (a : E.K) (R : Finset E.K) (n : E.K → ℤ), f = a * ∏ b ∈ R, (c none - b) ^ n b ∧ FewOptimal (G g) E.y R ∧
      AlgOfSize (G g) E.y a ∧ IsAlgebraic (gen (c ∘ some)) a ∧
      ∀ b ∈ R, IsAlgebraic (gen (c ∘ some)) b ∧ (n b).natAbs ≤ G g

def ArtinGaloisValuationNs : Prop := ∀ (E : ArtinGaloisNs758) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type)
  [Fintype γ] (c : Option γ → E.K), E.ConvexMeasureNs1988 g c → Transcendental (gen (c ∘ some)) (c none) → ∀ strict D,
    IsPolynomialRingsPropPred6 E O strict D {x | IsAlgebraic (gen (c ∘ some)) x} (G g) →
      ∃ D' : Derivation ℚ E.K E.K, (∀ x ∈ gen (c ∘ some), D' x = D x) ∧ IsPolynomialRingsPropPred6 E O strict D' (gen c) g

def IsPolynomialRingsExistsPred484 : Prop := ∀ (E : ArtinGaloisNs758) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type) [Fintype γ]
  (c : γ → E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.ConvexMeasureNs1988 g c → ∀ strict D, IsPolynomialRingsPropPred6 E O strict D (gen c) (G g) →
    ∃ D' : Derivation ℚ E.K E.K, (∀ x ∈ gen c, D' x = D x) ∧ IsPolynomialRingsPropPred6 E O strict D' Set.univ g

def IsValExistsPred32 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (α β : Type) [Fintype α] [Fintype β] (a : α → E.K) (b : β → E.K),
  E.ConvexMeasureNs1988 g a → E.ConvexMeasureNs1988 g b → (∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
    (∀ i, algebraMap E.K _ (a i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E.K _ (b k))) →
  ∀ (F : Type) [Field F] [CharZero F] (z : CoreArithmeticNs62 E.K F) (w : AbsoluteValue F ℝ), IsWittSubspaceMemPred14 (G g) E.y z →
    (∀ i, w (z.val (a i)) ≤ 1) → ∃ N ≤ G g, 0 < N ∧ ∃ k, w (N : F) ≤ matrixLinearDef_886 w (G g) * w (z.val (b k))

def WittSubspaceSizeNs : Prop := ∀ (X : ComplexAnalyticNs64) (g b : ℕ) (J : ℝ) (ξ : Fin X.s → X.K) (D : Fin X.s → Derivation ℚ X.K X.K)
  (t : Fin b → X.K), X.SchemesCurvesNs180 g (G g) J → IsArtinGaloisPropPred130 X.κ D ξ → X.MatrixLinearNs220 g D → (∀ i, AlgOfSize g X.y (ξ i)) →
  AlgebraicIndependent X.κ t → (∀ k, AlgOfSize g X.y (t k)) → ∀ w, ∃ (τ : Fin b → X.K) (B : Fin b → Fin X.s),
    (∀ k, τ k ∈ artinGaloisDef_1028 X.κ t ∧ AlgOfSize (G g) X.y (τ k)) ∧ 1 ≤ G g * padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 (D ∘ B) τ)) ∧
    ∀ q : Nat.Primes, w = some q → G g < q → 1 ≤ padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 (D ∘ B) τ)) ∧
      ((∀ i, padicNormAbsPrimeDef w (X.z.val (ξ i)) = 1) →
        1 < padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 (D ∘ B) τ)) ∨ ∀ k, padicNormAbsPrimeDef w (X.z.val (τ k)) = 1)

def IsPolynomialRingsEqPred4 (X : ComplexAnalyticNs64) {K₁ : Type} [Field K₁] [CharZero K₁] [Algebra X.K K₁] (𝒯 : TowerConstants X.K K₁ X.s) : Prop :=
  𝒯.κ = X.κ ∧ 𝒯.T = X.T

def IsPolynomialRingsExistsPred144 : Prop := ∀ (X : ComplexAnalyticNs64) (g : ℕ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : TowerConstants X.K K₁ X.s), X.PolynomialRingsNs10 g → IsPolynomialRingsEqPred4 X 𝒯 → ∃ (Φ : Finset X.K) (N : ℕ), 0 < N ∧ N ≤ G g ∧ FewOptimal (G g) X.y Φ ∧
    (∀ f ∈ Φ, f ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K₁ F),
      IsWittSubspaceMemPred14 (G g) (algebraMap X.K K₁ ∘ X.y) z → ∀ x, AlgOfSize g (algebraMap X.K K₁ ∘ X.y) x →
      ArtinGaloisNs134 N (z.val x) (fun a => z.val (𝒯.D a x / x)) (fun f : Φ => z.val (algebraMap X.K K₁ f))
        fun (f : Φ) a => z.val (𝒯.D a (algebraMap X.K K₁ f) / algebraMap X.K K₁ f)

def PolynomialRingsStruct296 : Prop := ∀ (F Ξ : Type) [Field F] [Fintype Ξ] (w : AbsoluteValue F ℝ) (t : ℕ) (x : Ξ → F)
  (j : (Fin t → Ξ) → F), j ≠ 0 → ∃ τ : Fin t → Ξ, j τ ≠ 0 ∧ ∀ a f, w (j (Function.update τ a f)) ≤ w (j τ) ∧
    (w (x f) = 1 → w (x (τ a)) ≠ 1 → w (j (Function.update τ a f)) < w (j τ))

def IsPolynomialRingsEqPred992 : Prop := ∀ G G', Lift G G' → NcardAbsStruct10 G'
def PolynomialRingsNs330 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsPolyCoeffNatDegNeZeroPred4 G'
def IsPolynomialRingsEqPred382 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → ArtinGaloisNs2460 G'
def IsPolynomialRingsEqPred622 : Prop := MatrixLinearNs602 → CoeffValStruct → DerivValStruct → ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs10.CoreArithmeticNs134 G →
  IsPolyCoeffNatDegNeZeroPred4 G → ArtinGaloisNs2460 G → IsAbsMemPred12 G'
def IsPolynomialRingsEqPred638 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsPolyCoeffNatDegNeZeroPred4 G → IsProdExistsPred18 G'
def IsPolynomialRingsEqPred1530 : Prop := MatrixLinearNs2526.PolynomialRingsStruct130 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → IsPolyCoeffNatDegNeZeroPred4 G →
  IsProdExistsPred18 G → ArtinGaloisValuationNs G'
def IsPolynomialRingsEqPred464 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → IsAbsMemPred12 G → ArtinGaloisValuationNs G → IsPolynomialRingsExistsPred484 G'
def IsPolynomialRingsEqPred126 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsPolynomialRingsExistsPred480 G → IsValExistsPred32 G'
def IsPolynomialRingsEqPred1544 : Prop := MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2526.PolynomialRingsStruct226 → ArtinGaloisStruct676 → PolynomialRingsStruct296 →
  ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → IsPolynomialRingsExistsPred484 G → IsValExistsPred32 G → WittSubspaceSizeNs G'
def IsPolynomialRingsEqPred1206 : Prop := MatrixLinearNs2526.PolynomialRingsStruct226 → ArtinGaloisStruct676 → PolynomialRingsStruct296 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G →
  NcardAbsStruct10 G → IsAbsMemPred12 G → IsValExistsPred32 G → IsPolynomialRingsExistsPred144 G'

end Arithmetic2.V.MatrixLinearNs768.HeightTransfer
