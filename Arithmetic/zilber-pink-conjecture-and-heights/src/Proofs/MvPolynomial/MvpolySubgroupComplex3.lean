import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix26

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729
open aux_sym_6671 MvPolynomial

variable {n : ℕ} (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → aux_sym_2504 L J₀ → ℂ)

def mvpolyComplexOptionDef_6 (b : ℕ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ η : ℂ, (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ aux_sym_1601 b P ∧ aeval (fun _ => η) P = 0) ∧
    ∃ 𝓔 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔, aux_sym_1601 b P) ∧
      S = {J ∈ aux_sym_94 L J₀ | ∀ P ∈ 𝓔, ∀ x ∈ aux_decl_194 L J₀ θ {J}, aeval (fun o => o.elim η x) P = 0}

def auxDef_147 (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), aux_sym_5807 L J₀ M ≤ Γ → Γ ≤ aux_sym_5807 L J₀ 1 → ∀ S, (∀ ω : ℕ, submoduleDef_86 L J₀ Γ ω S → mvpolyComplexOptionDef_6 L J₀ θ (c ω) S) ∧
    ∀ V W, auxDef_1201 L J₀ Γ V W → IsLeast {S | AuxNs5216 L J₀ Γ S ∧ W ⊆ S} S → AuxNs5 L J₀ Γ W (V ∩ S)

def AuxNs237 : Prop := AuxNs366 fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → aux_sym_2504 L J₀ → ℂ), ∃ ζ, AuxNs400 L J₀ θ M (aux_sym_10288 s) ζ ∧
  AuxNs203 L J₀ θ M ζ (aux_sym_1797 n (aux_sym_10288 (aux_sym_10288 s))) (aux_sym_10288 (aux_sym_10288 s)) ∧ auxDef_147 L J₀ θ M fun ω => aux_sym_10288 (ω + s)

end aux_sym_4729
