import Mathlib

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992

def PolynomialRingsNs1378 {σ R : Type} [CommSemiring R] (w : σ → ℕ) (Q : MvPolynomial σ R) (y : ℕ) : Prop :=
  ∀ a ∈ Q.support, weight w a ≤ y

def IsMvpolyPolyPropPred156 {σ φ K : Type} [Field K] (w : σ → ℕ) (u : φ → ℕ)
    (G : MvPolynomial φ (Polynomial (MvPolynomial σ K))) (y : ℕ) : Prop :=
  ∀ β i, ∀ a ∈ ((G.coeff β).coeff i).support, weight w a + weight u β ≤ y

def WittSubspaceStruct6 (L A : Type) [Field L] [CommRing A] [Algebra L A] (t : ℕ) : Prop :=
  ∀ v : Fin (t + 1) → A, ¬ AlgebraicIndependent L v

def MvpolyPolyCardStruct72 : Prop :=
  ∀ (L σ : Type) [Field L] [Fintype σ], WittSubspaceStruct6 L (Polynomial (MvPolynomial σ L))
      (Fintype.card σ + 1)

def PolynomialRingsNs292 : Prop :=
  ∀ (K L A Y : Type) [Field K] [Infinite K] [Field L] [Algebra K L] [CommRing A] [Nontrivial A]
      [Algebra L A]
    [Algebra K A] [IsScalarTower K L A] [AddCommGroup Y] [Module K Y] (t : ℕ) (V : Submodule K A)
        (π : A →ₗ[K] Y),
    WittSubspaceStruct6 L A t → V.FG → Module.finrank K (V.map π) ≤ t →
    ∃ (V' : Submodule K A) (s : ℕ), V' ≤ V ∧ Module.finrank K V' ≤ t ∧ V'.map π = V.map π ∧
      Submodule.span L (V : Set A) ^ (s + 1) ≤
        Submodule.span L (V' : Set A) * Submodule.span L (V : Set A) ^ s ⊔ ⨆ j ≤ s,
            Submodule.span L (V : Set A) ^ j

def IsSuppMvpolyPolyLtPred {φ B : Type} [CommRing B] (u a : φ → ℕ) (g : ℕ) (G : φ → MvPolynomial φ B) : Prop :=
  0 < g ∧ ∀ v, a v * u v = g ∧ ∀ β ∈ (G v - X v ^ a v).support, weight u β < g

def MvpolyPolyIdealStruct142 : Prop :=
  ∀ (φ B : Type) [Fintype φ] [CommRing B] (u a : φ → ℕ) (g : ℕ) (G : φ → MvPolynomial φ B),
      IsSuppMvpolyPolyLtPred u a g G →
    ∀ F : MvPolynomial φ B, ∃! R : MvPolynomial φ B,
      (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G)

def IsMvpolyPolyIdealExistsPred146 : Prop :=
  ∀ (σ φ K : Type) [Fintype φ] [Field K] (w : σ → ℕ) (u a : φ → ℕ) (g y : ℕ)
    (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))),
    IsSuppMvpolyPolyLtPred u a g G → (∀ v, IsMvpolyPolyPropPred156 w u (G v) g) → IsMvpolyPolyPropPred156 w u F y →
    ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧
        IsMvpolyPolyPropPred156 w u R y

structure IsConvexMeasureLtPred28 {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) : Prop where
  base : ∀ v ∉ Set.range f, τ (X v) = C (X v)
  lead : ∀ v, ∀ β ∈ (τ (X (f v)) - X v).support, weight (w ∘ f) β < w (f v)
  total : ∀ Q y, PolynomialRingsNs1378 w Q y → ∀ β, ∀ a ∈ ((τ Q).coeff β).support,
      weight w a + weight (w ∘ f) β ≤ y

def IsIdealCardAbsExistsPred {σ φ K : Type} [Field K] (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (Q : MvPolynomial σ K) : MvPolynomial φ (Polynomial (MvPolynomial σ K)) :=
  C Polynomial.X * MvPolynomial.map Polynomial.C (τ Q)

structure MvpolyPolyStruct176 {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g : ℕ) : Prop where
  shift : IsConvexMeasureLtPred28 w f τ
  fg : U.FG
  mvpolyPolyDef_600 : ∀ Q ∈ U, PolynomialRingsNs1378 w Q γ
  lt : γ < g
  box : ∀ v, a v * w (f v) = g
  IsAbsExistsPred210 : ∃ R ∈ Ideal.span (U : Set (MvPolynomial σ K)), R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ

def IsMvpolyPolySubmoduleExistsPred4 : Prop :=
  ∀ (σ φ K : Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g : ℕ), MvpolyPolyStruct176 w f τ U a γ g →
    ∃ f₀ ∈ U, ∃ (h : φ → MvPolynomial σ K) (M : Polynomial (MvPolynomial σ K)),
      (∀ v, h v ∈ U) ∧ M.leadingCoeff ≠ 0 ∧ M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      C M ∈ Ideal.span (insert (IsIdealCardAbsExistsPred τ f₀) (Set.range fun v => X v ^ a v + IsIdealCardAbsExistsPred τ (h v)))

def IsMvpolyPolyIdealExistsPred : Prop :=
  ∀ (σ φ K : Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g δ : ℕ) (J : Ideal (MvPolynomial σ K)), MvpolyPolyStruct176 w f τ U a γ g → δ < g →
    (∀ Q ∈ U, ∀ β, weight (w ∘ f) β ≤ δ → (τ Q).coeff β ∈ J) →
    ∃ R, R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ ∧
        R ∈ J ^ {β : φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard ∧
      PolynomialRingsNs1378 w R (γ * ∏ v, a v)

def MatrixLinearNs112 : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Field K] [Infinite K] (J : Ideal (MvPolynomial σ K)),
    ∃ (g : Fin (Fintype.card σ + 1) → MvPolynomial σ K) (s : ℕ), (∀ i, g i ∈ J) ∧
      ∀ j, J ^ (s + j) ≤ Ideal.span (Set.range g) ^ j

def IsMvpolyPolyIdealExistsPred164 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (σ K : Type) [Fintype σ] [Field K] [IsAlgClosed K] [CharP K p]
      (w : σ → ℕ) (S : Set σ)
    (J : Ideal (MvPolynomial σ K)) (R : MvPolynomial σ K) (ρ c : ℕ), 0 < ρ → R ≠ 0 →
        R ∈ supported K S →
    R ∈ J ^ ρ → PolynomialRingsNs1378 w R (c * ρ) →
    ∃ G, G ≠ 0 ∧ G ∈ supported K S ∧ G ∈ J ∧ PolynomialRingsNs1378 w G ((Fintype.card σ + 2) * c)

def MvpolyPolySuppStruct2 : Prop :=
  ∀ (σ K : Type) [Field K] (S : Set σ) (F R : MvPolynomial σ K), R ≠ 0 → R ∈ supported K S → F ∣ R →
      F ∈ supported K S

def MvpolyPolyIdealStruct170 : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Field K] (S : Set σ) (y : σ) (F G : MvPolynomial σ K), Irreducible F →
    F ∈ supported K S → G ∈ supported K S → ¬ F ∣ G →
    ∃ H ∈ Ideal.span {F, G}, H ≠ 0 ∧ H ∈ supported K (S \ {y})

def IsPolynomialRingsEqPred268 : Prop := MvpolyPolyCardStruct72 → PolynomialRingsNs292 → IsMvpolyPolySubmoduleExistsPred4
def IsPolynomialRingsEqPred358 : Prop := MvpolyPolyIdealStruct142 → IsMvpolyPolyIdealExistsPred146 → MvpolyPolySuppStruct2 → IsMvpolyPolySubmoduleExistsPred4 →
    IsMvpolyPolyIdealExistsPred
def ArtinGaloisNs2312 : Prop := MvpolyPolyCardStruct72 → PolynomialRingsNs292 → MatrixLinearNs112
def IsPolynomialRingsEqPred1556 : Prop := MatrixLinearNs112 → IsMvpolyPolyIdealExistsPred164

end Arithmetic2.PolynomialRingsNs1992
