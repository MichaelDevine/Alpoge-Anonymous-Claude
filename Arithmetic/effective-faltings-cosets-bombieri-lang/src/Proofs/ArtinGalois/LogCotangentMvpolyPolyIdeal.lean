module
public import Proofs.PolynomialRings.LogCotangentMvpolyPoly402
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.AmpleCotangent

def MatrixLinearNs708.IsMvpolyPolyIdealIffPred12 (S : MatrixLinearNs708) {ι : Type} (ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∀ (f : MvPolynomial (Fin (S.r + 1)) S.k) (e : ℕ), f.IsHomogeneous e →
    ((∀ P : S.G.CoreArithmeticNs62 S.E, aeval P.1.rep f = 0) ↔ ∀ j, ∃ N, X j ^ N * f ∈ Ideal.span (Set.range ρ₁))

def IsMvpolyPolyEqZeroPred16 : Prop :=
  ∀ (S : MatrixLinearNs708), (∀ b, S.ω.Λ b = ∅) → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.IsMvpolyPolyEqZeroPred o ζ → ∀ (ι : Type) (ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k),
    Homogeneous2 ρ₁ → S.IsMvpolyPolyIdealIffPred12 ρ₁ → ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b,
      Tangent2 ρ₁ x y → x b = 1 → y b = 0 → ∀ c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k,
      (∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b) (c l) * D (ζ l / ζ b) = 0) →
        ∑ l, aeval x (c l) * y l = 0

variable (G : ℕ → ℕ)

def IsMvpolyPolyTotDegExistsPred36 : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ), IntermediateField.adjoin ℚ {θ} = ⊤ →
    Exceptional g (fun _ : Unit => θ) → r ≤ g → ∃ N : ℕ, N ≠ 0 ∧ ∀ p : MvPolynomial (Fin (r + 1)) k,
      p.totalDegree ≤ g → coeffHeight p ≤ g → Sized2 (G g) θ (C (N : k) * p)

def IsMvpolyPolyLePred48 : Prop :=
  ∀ (S : MatrixLinearNs708), (∀ b, S.ω.Λ b = ∅) → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.IsMvpolyPolyEqZeroPred o ζ → ∀ (g m n : ℕ) (θ : S.k)
    (ρ₁ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k),
    IntermediateField.adjoin ℚ {θ} = ⊤ → Exceptional g (fun _ : Unit => θ) → m + n + S.r ≤ g → Homogeneous2 ρ₁ →
    S.IsMvpolyPolyIdealIffPred12 ρ₁ → (∀ i, Sized2 g θ (ρ₁ i)) → (∀ j l, ∃ q, Bounded2 g q ∧
      aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = law j l) →
    (∀ (P Q : S.G.CoreArithmeticNs62 S.E) x y, P.ConvexMeasureNs74 x → Q.ConvexMeasureNs74 y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).ConvexMeasureNs74 fun l => aeval (Sum.elim x y) (law j l)) →
    ∃ (ω₁ : PolynomialRingsNs1216 ρ₁) (G₁ : ω₁.PolynomialRingsNs1508) (e : S.G.CoreArithmeticNs62 S.E ≃+ G₁.CoreArithmeticNs62 S.E), ω₁.IsMvpolyPolySumExistsPred ∧ ω₁.Closed2 ∧
      (∀ b, ω₁.Λ b = ∅) ∧ PolynomialRingsNs1504 (G g) θ ρ₁ ω₁ ∧ G₁.IsMvpolyPolyPropPred236 g θ ∧ ω₁.IsMvpolyPolyEqZeroPred o ζ ∧
      ∀ P x, (e P).ConvexMeasureNs74 x ↔ P.ConvexMeasureNs74 x

def ArtinGaloisNs3160 : Prop := ArtinGaloisNs1264 → MvpolyPolyStruct256 → IsMvpolyPolyEqZeroPred16
def ArtinGaloisNs2910 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → IsMvpolyPolyTotDegExistsPred36 G'
def PolynomialRingsNs406 : Prop := MvpolyPolyStruct256 → IsMvpolyPolyEqZeroPred16 → ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → AbelianHeightsNs116 G →
  IsMvpolyPolyTotDegExistsPred36 G → IsMvpolyPolyLePred48 G'

end Corollaries.LogCotangent
