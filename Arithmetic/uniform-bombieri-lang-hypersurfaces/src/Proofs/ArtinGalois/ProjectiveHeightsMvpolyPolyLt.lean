import Proofs.AbelianHeights.ProjectiveHeightsZerosAt
import Proofs.ArtinGalois.BrodyClosedSchemeExists
import Proofs.AbelianHeights.AbelianHeightsNs264MatrixDetDeriv
import Proofs.PolynomialRings.SearchHeightsMatrixDetDeriv

noncomputable section

namespace Arithmetic2.ProjectiveHeights

open MvPolynomial NumberField Module Height V.SchemeSetting V.EffectiveForm HeightTransfer Hyperbolic Brody

def IsMvpolyPolyLtPred30 : Prop := ∀ (M r m : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : ConvexMeasureIncNs M) (f : Fin (X.n + 1) → X.K),
  0 < X.n → 0 < m → (∀ i, X.AbelianHeightsNs520 B m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) →
    IsClosedSchemeExistsPred X B ((X.n * m) ^ X.n)

def WittSubspaceNs138 (m₀ : ℕ → ℕ) : Prop := ∀ (M : ℕ) (X : ConvexMeasureIncNs M), 0 < X.n → SearchHeights.General X.K →
  ∃ f : Fin (X.n + 1) → X.K, (∀ i, AbelianHeightsNs264.Regular2 X (m₀ X.n) (f i)) ∧
    AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0

def IsArtinGaloisEqPred1988 : Prop := ∀ (M : ℕ) (X : ConvexMeasureIncNs M), IsGeneralType ℚ X.K X.n → SearchHeights.General X.K

def IsArtinGaloisEqPred96 : Prop := SchemesCurvesStruct88 → PrimeStruct98 → SearchHeights.PolynomialRingsStruct32 → IsArtinGaloisEqPred1988

def IsMvpolyPolyExistsPred206 (G : ℕ → ℕ) : Prop := ∀ g M : ℕ, M ≤ g → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F),
  y 0 = 1 → logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨ ∃ X : ConvexMeasureIncNs M, 0 < X.n ∧
    X.PolynomialRingsNs10 (G g) ∧ Specialises X.x y ∧ (∀ ρ, Bounded2 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ SearchHeights.General X.K

def IsMvpolyPolyNeZeroPred20 : Prop := ∀ (k : IntermediateField ℚ ℂ) [NumberField k] (N : ℕ) (S : Set (Fin N → ℂ))
  (y : Fin N → ℂ) (b : Fin N), NoEntireCurve S → y b = 1 →
  (∀ x : Fin N → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin N) k), f.IsHomogeneous a → aeval y f = 0 → aeval x f = 0) →
    x ∈ S) → SearchHeights.General (IntermediateField.adjoin k (Set.range y))

def IsArtinGaloisEqPred1080 : Prop := AbsStruct28 → SearchHeights.PolynomialRingsStruct32 → IsMvpolyPolyNeZeroPred20

def ArtinGaloisNs2346 : Prop := SearchHeights.PolynomialRingsStruct32 → SearchHeights.IsMvpolyPolyNeZeroPred56 → IsMvpolyPolyNeZeroPred20 →
  ∀ G, IsMvpolyPolyExistsPred206 G → HyperbolicWith fun g => G (g + 1)

end Arithmetic2.ProjectiveHeights
