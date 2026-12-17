import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix26

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729
open aux_sym_6671 Matrix

variable {n : ℕ} (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → aux_sym_2504 L J₀ → ℂ)

def aux_sym_6948 (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  IsLeast {U | (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ J ∈ aux_sym_108 L J₀ U} U

def Over (K : IntermediateField ℚ ℂ) (J : Fin n → ℝ) : Prop :=
  J ∈ aux_sym_94 L J₀ ∧ ∀ x ∈ aux_decl_194 L J₀ θ {J}, ∀ i j, x i / x j ∈ K

def auxDef_10500 (M : ℕ) (ζ : ℂ) (κ : ℕ) : Prop :=
  ∀ D K, AuxNs317 D K → ζ ∈ K → ∀ J, Over L J₀ θ K J →
    (∃ γ ∈ aux_sym_5807 L J₀ M, ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, |a i| ≤ (κ * D) ^ κ) ∧
      aux_sym_6948 L J₀ (Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)) (aux_sym_47 γ J)) ∧
    ∀ U (φ : Matrix (Fin n) (Fin n) ℚ), aux_sym_6948 L J₀ U J → (∀ x ∈ U, ∀ y ∈ U, φ *ᵥ (ad L ℚ x *ᵥ y) = ad L ℚ (φ *ᵥ x) *ᵥ (φ *ᵥ y)) →
      Over L J₀ θ K (φ.map (Rat.cast : ℚ → ℝ) *ᵥ J) → ∃ N : ℕ, 0 < N ∧ N ≤ (κ * D) ^ κ ∧ ∀ a : Fin n → ℤ,
        (fun i => (a i : ℚ)) ∈ U → ∃ b : Fin n → ℤ, ((N : ℚ) • φ *ᵥ fun i => (a i : ℚ)) = fun i => (b i : ℚ)

def AuxNs92 : Prop := AuxNs366 fun L J₀ M s => ∃ (r : ℕ) (θ : Fin r → aux_sym_2504 L J₀ → ℂ), ∃ ζ,
  AuxNs400 L J₀ θ M (aux_sym_10288 s) ζ ∧ auxDef_10500 L J₀ θ M ζ (aux_sym_10288 s)

end aux_sym_4729
