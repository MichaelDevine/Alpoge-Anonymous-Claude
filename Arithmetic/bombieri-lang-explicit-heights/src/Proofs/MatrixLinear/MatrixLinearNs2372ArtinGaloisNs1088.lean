import Mathlib

noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev ArtinGaloisNs1088 (g : ℕ) := Matrix (Fin g) (Fin g) ℂ
abbrev AbelianHeightsNs14 (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R
abbrev IsMultiplicativeSpectrumPoint (g : ℕ) := symplecticGroup (Fin g) ℤ

variable {g : ℕ}

def absDef_314 (g : ℕ) : Set (ArtinGaloisNs1088 g) := {τ | τ.IsSymm ∧ (τ.map im).PosDef}

def den (γ : AbelianHeightsNs14 g ℤ) (τ : ArtinGaloisNs1088 g) : ArtinGaloisNs1088 g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def arithmeticAction (γ : AbelianHeightsNs14 g ℤ) (τ : ArtinGaloisNs1088 g) : ArtinGaloisNs1088 g :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (den γ τ)⁻¹

structure IsForm (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (k : ℕ) (f : ArtinGaloisNs1088 g → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ absDef_314 g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ absDef_314 g, f (arithmeticAction γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∀ (γ : IsMultiplicativeSpectrumPoint g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ absDef_314 g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
      ‖f (arithmeticAction γ.1 τ)‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k

def forms (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) : Set (ArtinGaloisNs1088 g → ℂ) := {f | ∃ k, IsForm Γ k f}

section
variable (𝓕 : Set (ArtinGaloisNs1088 g → ℂ)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g))

def Closed2 (W : Set (ArtinGaloisNs1088 g)) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ absDef_314 g | ∀ f ∈ T, f τ = 0}

def Subvariety (W : Set (ArtinGaloisNs1088 g)) : Prop :=
  Closed2 𝓕 W ∧ W.Nonempty ∧ ∀ A B, Closed2 𝓕 A → Closed2 𝓕 B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def chains_2 (W : Set (ArtinGaloisNs1088 g)) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set (ArtinGaloisNs1088 g), StrictMono c ∧ ∀ i, Subvariety 𝓕 (c i) ∧ c i ⊆ W}

def dim (W : Set (ArtinGaloisNs1088 g)) : ℕ := sSup (chains_2 𝓕 W)

def IsSubmoduleEqPred8 (τ : ArtinGaloisNs1088 g) (J : AbelianHeightsNs14 g ℝ) : Prop :=
  J.map ofReal * fromRows τ (1 : ArtinGaloisNs1088 g) = I • fromRows τ (1 : ArtinGaloisNs1088 g)

def submoduleDef_216 (U : Set (AbelianHeightsNs14 g ℚ)) : Submodule ℝ (AbelianHeightsNs14 g ℝ) :=
  Submodule.span ℝ ((fun A : AbelianHeightsNs14 g ℚ => A.map (Rat.cast : ℚ → ℝ)) '' U)

def IsAbsExistsPred6 (𝔥 : LieSubalgebra ℚ (AbelianHeightsNs14 g ℚ)) : Set (ArtinGaloisNs1088 g) :=
  {τ ∈ absDef_314 g | ∃ J ∈ submoduleDef_216 (𝔥 : Set (AbelianHeightsNs14 g ℚ)), IsSubmoduleEqPred8 τ J}

def WittSubspaceNs904 (S : Set (ArtinGaloisNs1088 g)) : Prop :=
  ∃ 𝔥, (IsAbsExistsPred6 𝔥).Nonempty ∧ S = {τ | ∃ γ ∈ Γ, ∃ τ' ∈ IsAbsExistsPred6 𝔥, τ = arithmeticAction γ.1 τ'}

def defect (W : Set (ArtinGaloisNs1088 g)) : ℤ :=
  (sInf {n | ∃ S, WittSubspaceNs904 Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : ℕ) - (dim 𝓕 W : ℤ)

def Optimal (V W : Set (ArtinGaloisNs1088 g)) : Prop :=
  Subvariety 𝓕 W ∧ W ⊆ V ∧
    ∀ W', Subvariety 𝓕 W' → W ⊂ W' → W' ⊆ V → defect 𝓕 Γ W < defect 𝓕 Γ W'

def Atypical (S V W : Set (ArtinGaloisNs1088 g)) : Prop :=
  ∃ T, WittSubspaceNs904 Γ T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim 𝓕 V + dim 𝓕 T < dim 𝓕 W + dim 𝓕 S

def IsAbsEqPred30 : Prop := ∀ V, Subvariety 𝓕 V → {W | Optimal 𝓕 Γ V W}.Finite

def AtypFinite : Prop :=
  ∀ S V, WittSubspaceNs904 Γ S → Subvariety 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set (ArtinGaloisNs1088 g)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical 𝓕 Γ S V Q) ∧ ∀ W, Atypical 𝓕 Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def WellDefined : Prop :=
  (∀ τ ∈ absDef_314 g, Subvariety 𝓕 {τ' | ∃ γ ∈ Γ, τ' = arithmeticAction γ.1 τ}) ∧
  (∀ S, WittSubspaceNs904 Γ S → Subvariety 𝓕 S) ∧
  IsGreatest (chains_2 𝓕 (absDef_314 g)) (g * (g + 1) / 2) ∧
  ∀ W, Subvariety 𝓕 W → ∃ S, IsLeast {S | WittSubspaceNs904 Γ S ∧ W ⊆ S} S

end

def CoreArithmeticNs122 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ γ : IsMultiplicativeSpectrumPoint g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def ZilberPink : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), CoreArithmeticNs122 Γ →
    WellDefined (forms Γ) Γ ∧ IsAbsEqPred30 (forms Γ) Γ ∧ AtypFinite (forms Γ) Γ

def IsAbsEqPred24 : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), CoreArithmeticNs122 Γ → WellDefined (forms Γ) Γ ∧
    ∀ V, Subvariety (forms Γ) V → dim (forms Γ) V = 1 → {W | Optimal (forms Γ) Γ V W}.Finite

end MatrixLinearNs2372
