import Proofs.Matrix.MatrixSubmoduleSubgroup6

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.Q
open Matrix aux_sym_6671 AuxNs1671 MvPolynomial

def aux_sym_1601 {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R
def aux_sym_9507 (R : ℕ) (η : ℂ) : Prop := ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ aux_sym_1601 R P ∧ aeval (fun _ => η) P = 0

variable {n : ℕ} (D : aux_sym_2482 n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

def aux_decl_194 (W : Set (Fin n → ℂ)) : Set (κ → ℂ) := {x | ∃ μ ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • θ μ}

structure AuxNs400 (R : ℕ) : Prop where
  card : Fintype.card κ ≤ R
  form : ∀ μ₁ ∈ AuxNs1671.aux_sym_94 D μ₀, ∃ k ≤ R, ∃ (χ : κ → Fin n → ℚ) (f : κ → AuxNs1671.aux_sym_2504 D μ₀ → ℂ),
    (∀ i, aux_sym_4554 R (χ i) ∧ AuxNs1671.AuxNs2025 D μ₀ Λ k (χ i) (f i)) ∧
      ∀ μ B, AuxNs1671.AuxNs564 D μ₀ μ B → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i B = s * θ μ i
  ne : 0 ∉ aux_decl_194 θ (AuxNs1671.aux_sym_94 D μ₀)
  sep : ∀ μ ∈ AuxNs1671.aux_sym_94 D μ₀, ∀ μ' ∈ AuxNs1671.aux_sym_94 D μ₀, aux_decl_194 θ {μ} = aux_decl_194 θ {μ'} → ∃ γ ∈ Λ, μ' = γ.1.map Int.cast *ᵥ μ
  cl : ∀ V, aux_sym_2832.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Λ) V → ∃ 𝒢 : Set (MvPolynomial κ ℂ),
    V = {μ ∈ AuxNs1671.aux_sym_94 D μ₀ | ∀ P ∈ 𝒢, ∀ x ∈ aux_decl_194 θ {μ}, eval x P = 0}
  eqn : ∃ ζ, aux_sym_9507 R ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, aux_sym_1601 R P) ∧ aux_decl_194 θ (AuxNs1671.aux_sym_94 D μ₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def mvpolyComplexOptionDef_6 (b : ℕ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ η, aux_sym_9507 b η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, aux_sym_1601 b P) ∧
    S = {μ ∈ AuxNs1671.aux_sym_94 D μ₀ | ∀ P ∈ 𝓔, ∀ x ∈ aux_decl_194 θ {μ}, aeval (fun o => o.elim η x) P = 0}

def auxDef_147 (c : ℕ → ℕ) : Prop := ∀ (ω : ℕ) (U : Submodule ℚ (Fin n → ℚ)), (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) →
  U ≤ Submodule.span ℚ {x ∈ U | aux_sym_4554 ω x} →
    mvpolyComplexOptionDef_6 D μ₀ θ (c ω) {μ | ∃ γ ∈ Λ, ∃ μ' ∈ AuxNs1671.aux_sym_108 D μ₀ U, μ = γ.1.map Int.cast *ᵥ μ'}

def auxDef_7968 (c : ℕ → ℕ) : Prop := ∀ Γ, Λ ≤ Γ → AuxNs1671.AuxNs326 D μ₀ Γ → ∀ V b, aux_sym_2832.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Γ) V →
  mvpolyComplexOptionDef_6 D μ₀ θ b V → {W | aux_sym_4123 D μ₀ Γ V W}.Finite ∧ {W | aux_sym_4123 D μ₀ Γ V W}.ncard ≤ c b ∧ ∀ W, aux_sym_4123 D μ₀ Γ V W → mvpolyComplexOptionDef_6 D μ₀ θ (c b) W

def aux_sym_10288 (s : ℕ) : ℕ := ack 26 (s + 1)

def AuxNs1028 : Prop := ∀ (n : ℕ) (D : aux_sym_2482 n) (μ₀ : Fin n → ℂ) (N s : ℕ), μ₀ ∈ AuxNs1671.aux_sym_8060 D → aux_sym_270 D s → 0 < N → N ≤ s →
  ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ), AuxNs73 D μ₀ Λ (aux_sym_10288 s) ∧
    (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧ AuxNs400 D μ₀ Λ θ (aux_sym_10288 s) ∧
      auxDef_147 D μ₀ Λ θ (fun ω => aux_sym_10288 (ω + s)) ∧ auxDef_7968 D μ₀ Λ θ fun b => aux_sym_10288 (b + s)

end AuxNs5875.Q
