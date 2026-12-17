import Proofs.MvPolynomial.MvpolySubgroupComplex3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729
open aux_sym_6671

variable {n : ℕ} (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → aux_sym_2504 L J₀ → ℂ)

structure aux_sym_280 (Γ : Subgroup (GL (Fin n) ℤ)) {r' : ℕ} (Θ : Fin r' → aux_sym_2504 L J₀ → ℂ) (K : Set ℂ) (s : ℕ) : Prop where
  form : ∃ k ≤ s, ∀ i, AuxNs2025 L J₀ Γ k (Θ i)
  sep : ∀ J ∈ aux_sym_94 L J₀, ∀ J' ∈ aux_sym_94 L J₀, aux_decl_194 L J₀ Θ {J} = aux_decl_194 L J₀ Θ {J'} → ∃ γ ∈ Γ, J' = aux_sym_47 γ J
  rat : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ J ∈ aux_sym_94 L J₀, ∃ J' ∈ aux_sym_94 L J₀,
    (σ ∘ ·) '' aux_decl_194 L J₀ θ {J} = aux_decl_194 L J₀ θ {J'} ∧ (σ ∘ ·) '' aux_decl_194 L J₀ Θ {J} = aux_decl_194 L J₀ Θ {J'}

def auxDef_3491 (M s : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ, AuxNs73 L J₀ Γ s → ∀ V, aux_sym_223 L J₀ Γ V → ∀ (r' : ℕ) (Θ : Fin r' → aux_sym_2504 L J₀ → ℂ) (δ D e : ℕ) (K : IntermediateField ℚ ℂ),
    0 < e → AuxNs317 D K → ζ ∈ K → aux_sym_280 L J₀ θ (Γ ⊓ aux_sym_5807 L J₀ M) Θ K s → mvpolyComplexCoeffDef_13 L J₀ Θ K δ V →
      AuxNs1384 L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def auxDef_1373 (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ, AuxNs326 L J₀ Γ → ∀ S, let Z := {J | ∃ γ ∈ aux_sym_5807 L J₀ M, ∃ J' ∈ S, J = aux_sym_47 γ J'}
    (∀ ω : ℕ, submoduleDef_86 L J₀ Γ ω S → mvpolyComplexOptionDef_6 L J₀ θ (c ω) Z) ∧
      ∀ V W, auxDef_1201 L J₀ Γ V W → IsLeast {S | AuxNs5216 L J₀ Γ S ∧ W ⊆ S} S → AuxNs5 L J₀ Γ W (V ∩ Z)

def AuxNs896 : Prop := AuxNs366 fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → aux_sym_2504 L J₀ → ℂ) ζ, AuxNs400 L J₀ θ M s ζ →
  auxDef_3491 L J₀ θ M s ζ (aux_sym_1797 n (aux_sym_10288 s)) (aux_sym_10288 s) ∧ auxDef_1373 L J₀ θ M fun ω => aux_sym_10288 (ω + s)

def AuxNs295 : Prop := AuxNs366 fun L J₀ M s => ∀ (r : ℕ) (θ : Fin r → aux_sym_2504 L J₀ → ℂ) ζ, AuxNs400 L J₀ θ M s ζ →
  ∀ Γ, AuxNs326 L J₀ Γ → ∀ V, aux_sym_223 L J₀ Γ V → ∃ (s' r' : ℕ) (Θ : Fin r' → aux_sym_2504 L J₀ → ℂ) (δ D : ℕ) (K : IntermediateField ℚ ℂ),
    AuxNs317 D K ∧ ζ ∈ K ∧ aux_sym_280 L J₀ θ (Γ ⊓ aux_sym_5807 L J₀ M) Θ K s' ∧ mvpolyComplexCoeffDef_13 L J₀ Θ K δ V

end aux_sym_4729
