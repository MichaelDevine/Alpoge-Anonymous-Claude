import Mathlib

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444

def AuxNs4017 {σ R : Type} [CommSemiring R] (w : σ → ℕ) (Q : MvPolynomial σ R) (y : ℕ) : Prop :=
  ∀ a ∈ Q.support, weight w a ≤ y

def mvpolyPolyCoeffDef_19 {σ φ K : Type} [Field K] (w : σ → ℕ) (u : φ → ℕ)
    (G : MvPolynomial φ (Polynomial (MvPolynomial σ K))) (y : ℕ) : Prop :=
  ∀ β i, ∀ a ∈ ((G.coeff β).coeff i).support, weight w a + weight u β ≤ y

def auxDef_230 (L A : Type) [Field L] [CommRing A] [Algebra L A] (t : ℕ) : Prop :=
  ∀ v : Fin (t + 1) → A, ¬ AlgebraicIndependent L v

def mvpolyPolyCardDef_7 : Prop :=
  ∀ (L σ : Type) [Field L] [Fintype σ], auxDef_230 L (Polynomial (MvPolynomial σ L))
      (Fintype.card σ + 1)

def AuxNs990 : Prop :=
  ∀ (K L A Y : Type) [Field K] [Infinite K] [Field L] [Algebra K L] [CommRing A] [Nontrivial A]
      [Algebra L A]
    [Algebra K A] [IsScalarTower K L A] [AddCommGroup Y] [Module K Y] (t : ℕ) (V : Submodule K A)
        (π : A →ₗ[K] Y),
    auxDef_230 L A t → V.FG → Module.finrank K (V.map π) ≤ t →
    ∃ (V' : Submodule K A) (s : ℕ), V' ≤ V ∧ Module.finrank K V' ≤ t ∧ V'.map π = V.map π ∧
      Submodule.span L (V : Set A) ^ (s + 1) ≤
        Submodule.span L (V' : Set A) * Submodule.span L (V : Set A) ^ s ⊔ ⨆ j ≤ s,
            Submodule.span L (V : Set A) ^ j

def mvpolyDef_264 {φ B : Type} [CommRing B] (u a : φ → ℕ) (g : ℕ) (G : φ → MvPolynomial φ B) : Prop :=
  0 < g ∧ ∀ v, a v * u v = g ∧ ∀ β ∈ (G v - X v ^ a v).support, weight u β < g

def mvpolyIdealDef_38 : Prop :=
  ∀ (φ B : Type) [Fintype φ] [CommRing B] (u a : φ → ℕ) (g : ℕ) (G : φ → MvPolynomial φ B),
      mvpolyDef_264 u a g G →
    ∀ F : MvPolynomial φ B, ∃! R : MvPolynomial φ B,
      (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G)

def mvpolyPolyIdealDef_19 : Prop :=
  ∀ (σ φ K : Type) [Fintype φ] [Field K] (w : σ → ℕ) (u a : φ → ℕ) (g y : ℕ)
    (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))),
    mvpolyDef_264 u a g G → (∀ v, mvpolyPolyCoeffDef_19 w u (G v) g) → mvpolyPolyCoeffDef_19 w u F y →
    ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧
        mvpolyPolyCoeffDef_19 w u R y

structure aux_decl_715 {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) : Prop where
  base : ∀ v ∉ Set.range f, τ (X v) = C (X v)
  lead : ∀ v, ∀ β ∈ (τ (X (f v)) - X v).support, weight (w ∘ f) β < w (f v)
  total : ∀ Q y, AuxNs4017 w Q y → ∀ β, ∀ a ∈ ((τ Q).coeff β).support,
      weight w a + weight (w ∘ f) β ≤ y

def aux_sym_4232 {σ φ K : Type} [Field K] (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (Q : MvPolynomial σ K) : MvPolynomial φ (Polynomial (MvPolynomial σ K)) :=
  C Polynomial.X * MvPolynomial.map Polynomial.C (τ Q)

structure MvpolySubmoduleIdealStruct {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g : ℕ) : Prop where
  shift : aux_decl_715 w f τ
  fg : U.FG
  aux_sym_4555 : ∀ Q ∈ U, AuxNs4017 w Q γ
  lt : γ < g
  box : ∀ v, a v * w (f v) = g
  aux_sym_6206 : ∃ R ∈ Ideal.span (U : Set (MvPolynomial σ K)), R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ

def mvpolyPolySubmoduleDef_2 : Prop :=
  ∀ (σ φ K : Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g : ℕ), MvpolySubmoduleIdealStruct w f τ U a γ g →
    ∃ f₀ ∈ U, ∃ (h : φ → MvPolynomial σ K) (M : Polynomial (MvPolynomial σ K)),
      (∀ v, h v ∈ U) ∧ M.leadingCoeff ≠ 0 ∧ M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      C M ∈ Ideal.span (insert (aux_sym_4232 τ f₀) (Set.range fun v => X v ^ a v + aux_sym_4232 τ (h v)))

def mvpolyProdDef : Prop :=
  ∀ (σ φ K : Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g δ : ℕ) (J : Ideal (MvPolynomial σ K)), MvpolySubmoduleIdealStruct w f τ U a γ g → δ < g →
    (∀ Q ∈ U, ∀ β, weight (w ∘ f) β ≤ δ → (τ Q).coeff β ∈ J) →
    ∃ R, R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ ∧
        R ∈ J ^ {β : φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard ∧
      AuxNs4017 w R (γ * ∏ v, a v)

def AuxNs353 : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Field K] [Infinite K] (J : Ideal (MvPolynomial σ K)),
    ∃ (g : Fin (Fintype.card σ + 1) → MvPolynomial σ K) (s : ℕ), (∀ i, g i ∈ J) ∧
      ∀ j, J ^ (s + j) ≤ Ideal.span (Set.range g) ^ j

def mvpolyIdealPrimeDef_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (σ K : Type) [Fintype σ] [Field K] [IsAlgClosed K] [CharP K p]
      (w : σ → ℕ) (S : Set σ)
    (J : Ideal (MvPolynomial σ K)) (R : MvPolynomial σ K) (ρ c : ℕ), 0 < ρ → R ≠ 0 →
        R ∈ supported K S →
    R ∈ J ^ ρ → AuxNs4017 w R (c * ρ) →
    ∃ G, G ≠ 0 ∧ G ∈ supported K S ∧ G ∈ J ∧ AuxNs4017 w G ((Fintype.card σ + 2) * c)

def mvpolyDef_85 : Prop :=
  ∀ (σ K : Type) [Field K] (S : Set σ) (F R : MvPolynomial σ K), R ≠ 0 → R ∈ supported K S → F ∣ R →
      F ∈ supported K S

def mvpolyIdealDef_41 : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Field K] (S : Set σ) (y : σ) (F G : MvPolynomial σ K), Irreducible F →
    F ∈ supported K S → G ∈ supported K S → ¬ F ∣ G →
    ∃ H ∈ Ideal.span {F, G}, H ≠ 0 ∧ H ∈ supported K (S \ {y})

def auxDef_2874 : Prop := mvpolyPolyCardDef_7 → AuxNs990 → mvpolyPolySubmoduleDef_2
def auxDef_3495 : Prop := mvpolyIdealDef_38 → mvpolyPolyIdealDef_19 → mvpolyDef_85 → mvpolyPolySubmoduleDef_2 →
    mvpolyProdDef
def AuxNs5061 : Prop := mvpolyPolyCardDef_7 → AuxNs990 → AuxNs353
def auxDef_13150 : Prop := AuxNs353 → mvpolyIdealPrimeDef_11

end aux_sym_5167.aux_sym_9444
