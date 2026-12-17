module
public import Proofs.MvPolynomial.MvpolyMatrixIdeal10

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix MvPolynomial

def matrixComplexDef_196 (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → AuxNs1421 τ' → matrixComplexDef_166 M τ τ' →
    ∃ γ, matrixDef_304 M γ ∧ τ' = matrixComplexDef_3 γ τ

def matrixComplexDef_160 (g M : ℕ) : Prop :=
  ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    matrixDef_304 M γ → AuxNs1421 τ → matrixComplexDef_3 γ τ = τ → γ = 1 ∨ γ = -1

def idealLocalizationComplexDef (g M : ℕ) [NeZero M] : Prop :=
  (∃ s, auxDef_12464 s ∧ mvpolyComplexProdDef (g := g) M s ∉ idealDef_48 g M) ∧
    ∀ s, auxDef_12464 s →
      Algebra.Smooth ℂ
        (Localization.Away (Ideal.Quotient.mk (idealDef_48 g M) (mvpolyComplexProdDef M s)))

def auxDef_4913 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ 4 ∣ M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    matrixComplexDef_196 g M ∧ matrixComplexDef_160 g M ∧
      (haveI : NeZero M := ⟨hM.ne'⟩; idealLocalizationComplexDef g M)

def matrixDetComplexDef_27 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → AuxNs1421 τ →
      (matrixComplexDef_27 γ τ).det ≠ 0 ∧ AuxNs1421 (matrixComplexDef_3 γ τ)

def matrixComplexDef_81 : Prop :=
  ∀ (g : ℕ) (γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → δ ∈ symplecticGroup (Fin g) ℤ → AuxNs1421 τ →
      matrixComplexDef_3 (γ * δ) τ = matrixComplexDef_3 γ (matrixComplexDef_3 δ τ) ∧
        matrixComplexDef_3 (-γ) τ = matrixComplexDef_3 γ τ

def matrixComplexDef_91 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → AuxNs1421 τ → matrixComplexDef_3 γ τ = τ →
      ∃ k : ℕ, 0 < k ∧ γ ^ k = 1

def matrixDef_62 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (γ : Matrix ι ι ℤ) (n k : ℕ), 3 ≤ n → 0 < k →
    γ ^ k = 1 → AuxNs5772 n γ → γ = 1

def matrixDef_43 (g M : ℕ) : Prop :=
  ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, matrixDef_304 M γ →
    AuxNs5772 3 γ ∨ AuxNs5772 3 (-γ)

def matrixComplexDerivDef_29 : Prop :=
  ∀ (g M : ℕ) (c : aux_sym_10374 g M) (τ Δ : Matrix (Fin g) (Fin g) ℂ), Δ.IsSymm →
    DifferentiableOn ℂ (fun t : ℂ => matrixComplexDef_138 M (τ + t • Δ) c) {t | AuxNs1421 (τ + t • Δ)}

def auxDef_8400 : Prop :=
  ∀ g M : ℕ, (idealDef_48 g M).IsPrime

def auxDef_2150 : Prop :=
  matrixComplexDerivDef_29 → auxDef_8400

def algHomDef_168 : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra A B] (w : B) (u : A) (k : ℕ),
    Function.Injective (algebraMap A B) → IsUnit (k : A) → IsUnit u →
      algebraMap A B u = w ^ k → Algebra.adjoin A {w} = ⊤ → Algebra.Etale A B

def idealAlgHomDef_3 : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra A B] (ι : Type) [Finite ι] (w : ι → B) (u : ι → A) (k : ℕ),
    Function.Injective (algebraMap A B) → IsUnit (k : A) →
      (∀ i, algebraMap A B (u i) = w i ^ k) → Ideal.span (Set.range u) = ⊤ →
      (∀ i j, ∃ (a : A) (n : ℕ), algebraMap A B (u i ^ n) * w j = algebraMap A B a * w i) →
      Algebra.adjoin A (Set.range w) = ⊤ → Algebra.Etale A B

def auxDef_4261 : Prop :=
  algHomDef_168 → idealAlgHomDef_3

end aux_sym_5167.aux_sym_6953

