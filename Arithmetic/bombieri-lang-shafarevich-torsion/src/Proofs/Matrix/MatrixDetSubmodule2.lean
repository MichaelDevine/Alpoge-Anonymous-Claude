import Mathlib

noncomputable section
namespace aux_sym_9078
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev aux_sym_3628 (g : ℕ) := Matrix (Fin g) (Fin g) ℂ
abbrev AuxNs196 (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R
abbrev aux_sym_5458 (g : ℕ) := symplecticGroup (Fin g) ℤ

variable {g : ℕ}

def aux_sym_5808 (g : ℕ) : Set (aux_sym_3628 g) := {τ | τ.IsSymm ∧ (τ.map im).PosDef}

def den (γ : AuxNs196 g ℤ) (τ : aux_sym_3628 g) : aux_sym_3628 g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def aux_sym_47 (γ : AuxNs196 g ℤ) (τ : aux_sym_3628 g) : aux_sym_3628 g :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (den γ τ)⁻¹

structure AuxNs2025 (Γ : Subgroup (aux_sym_5458 g)) (k : ℕ) (f : aux_sym_3628 g → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ aux_sym_5808 g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ aux_sym_5808 g, f (aux_sym_47 γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∀ (γ : aux_sym_5458 g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ aux_sym_5808 g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
      ‖f (aux_sym_47 γ.1 τ)‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k

def aux_sym_4531 (Γ : Subgroup (aux_sym_5458 g)) : Set (aux_sym_3628 g → ℂ) := {f | ∃ k, AuxNs2025 Γ k f}

section
variable (𝓕 : Set (aux_sym_3628 g → ℂ)) (Γ : Subgroup (aux_sym_5458 g))

def aux_sym_223 (W : Set (aux_sym_3628 g)) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ aux_sym_5808 g | ∀ f ∈ T, f τ = 0}

def auxDef_14139 (W : Set (aux_sym_3628 g)) : Prop :=
  aux_sym_223 𝓕 W ∧ W.Nonempty ∧ ∀ A B, aux_sym_223 𝓕 A → aux_sym_223 𝓕 B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def aux_decl_20 (W : Set (aux_sym_3628 g)) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set (aux_sym_3628 g), StrictMono c ∧ ∀ i, auxDef_14139 𝓕 (c i) ∧ c i ⊆ W}

def dim (W : Set (aux_sym_3628 g)) : ℕ := sSup (aux_decl_20 𝓕 W)

def auxDef_6068 (τ : aux_sym_3628 g) (J : AuxNs196 g ℝ) : Prop :=
  J.map ofReal * fromRows τ (1 : aux_sym_3628 g) = I • fromRows τ (1 : aux_sym_3628 g)

def submoduleDef_92 (U : Set (AuxNs196 g ℚ)) : Submodule ℝ (AuxNs196 g ℝ) :=
  Submodule.span ℝ ((fun A : AuxNs196 g ℚ => A.map (Rat.cast : ℚ → ℝ)) '' U)

def aux_sym_108 (𝔥 : LieSubalgebra ℚ (AuxNs196 g ℚ)) : Set (aux_sym_3628 g) :=
  {τ ∈ aux_sym_5808 g | ∃ J ∈ submoduleDef_92 (𝔥 : Set (AuxNs196 g ℚ)), auxDef_6068 τ J}

def AuxNs5216 (S : Set (aux_sym_3628 g)) : Prop :=
  ∃ 𝔥, (aux_sym_108 𝔥).Nonempty ∧ S = {τ | ∃ γ ∈ Γ, ∃ τ' ∈ aux_sym_108 𝔥, τ = aux_sym_47 γ.1 τ'}

def aux_sym_3781 (W : Set (aux_sym_3628 g)) : ℤ :=
  (sInf {n | ∃ S, AuxNs5216 Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : ℕ) - (dim 𝓕 W : ℤ)

def auxDef_1201 (V W : Set (aux_sym_3628 g)) : Prop :=
  auxDef_14139 𝓕 W ∧ W ⊆ V ∧
    ∀ W', auxDef_14139 𝓕 W' → W ⊂ W' → W' ⊆ V → aux_sym_3781 𝓕 Γ W < aux_sym_3781 𝓕 Γ W'

def auxDef_552 (S V W : Set (aux_sym_3628 g)) : Prop :=
  ∃ T, AuxNs5216 Γ T ∧ T ⊆ S ∧ Maximal (fun Y => auxDef_14139 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim 𝓕 V + dim 𝓕 T < dim 𝓕 W + dim 𝓕 S

def auxDef_7149 : Prop := ∀ V, auxDef_14139 𝓕 V → {W | auxDef_1201 𝓕 Γ V W}.Finite

def auxDef_13087 : Prop :=
  ∀ S V, AuxNs5216 Γ S → auxDef_14139 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set (aux_sym_3628 g)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, auxDef_552 𝓕 Γ S V Q) ∧ ∀ W, auxDef_552 𝓕 Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def auxDef_3 : Prop :=
  (∀ τ ∈ aux_sym_5808 g, auxDef_14139 𝓕 {τ' | ∃ γ ∈ Γ, τ' = aux_sym_47 γ.1 τ}) ∧
  (∀ S, AuxNs5216 Γ S → auxDef_14139 𝓕 S) ∧
  IsGreatest (aux_decl_20 𝓕 (aux_sym_5808 g)) (g * (g + 1) / 2) ∧
  ∀ W, auxDef_14139 𝓕 W → ∃ S, IsLeast {S | AuxNs5216 Γ S ∧ W ⊆ S} S

end

def AuxNs248 (Γ : Subgroup (aux_sym_5458 g)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ γ : aux_sym_5458 g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def auxDef_11364 : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (aux_sym_5458 g)), AuxNs248 Γ →
    auxDef_3 (aux_sym_4531 Γ) Γ ∧ auxDef_7149 (aux_sym_4531 Γ) Γ ∧ auxDef_13087 (aux_sym_4531 Γ) Γ

def subgroupDef_33 : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (aux_sym_5458 g)), AuxNs248 Γ → auxDef_3 (aux_sym_4531 Γ) Γ ∧
    ∀ V, auxDef_14139 (aux_sym_4531 Γ) V → dim (aux_sym_4531 Γ) V = 1 → {W | auxDef_1201 (aux_sym_4531 Γ) Γ V W}.Finite

end aux_sym_9078
