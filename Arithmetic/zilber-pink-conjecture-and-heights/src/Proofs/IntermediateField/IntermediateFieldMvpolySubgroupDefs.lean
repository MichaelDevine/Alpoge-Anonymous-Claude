import Proofs.IntermediateField.IntermediateFieldRingHomSubgroupDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729
open aux_sym_6671 MvPolynomial

variable {n : ℕ} (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → aux_sym_2504 L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

structure MvpolyComplexCardStruct2 (R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, AuxNs2025 L J₀ Γ k (θ i)) ∧
    ∀ j f, AuxNs2025 L J₀ Γ (k * j) f → ∀ x ∈ aux_decl_194 L J₀ θ (aux_sym_94 L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, AuxNs564 L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ aux_decl_194 L J₀ θ (aux_sym_94 L J₀)
  sep : ∀ J ∈ aux_sym_94 L J₀, ∀ J' ∈ aux_sym_94 L J₀, aux_decl_194 L J₀ θ {J} = aux_decl_194 L J₀ θ {J'} → ∃ γ ∈ Γ, J' = aux_sym_47 γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ aux_sym_1601 R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, aux_sym_1601 R P) ∧ aux_decl_194 L J₀ θ (aux_sym_94 L J₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def intermediateFieldComplexDef_2 (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ V, aux_sym_223 L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), AuxNs317 D K ∧ ζ ∈ K ∧ mvpolyComplexCoeffDef_13 L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → AuxNs317 D K → ζ ∈ K → mvpolyComplexCoeffDef_13 L J₀ θ K δ V →
      AuxNs1384 L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def complexDef_270 : Prop := AuxNs366 fun {n} L J₀ M s => ∀ Γ, AuxNs73 L J₀ Γ s → ∃ (r : ℕ) (θ : Fin r → aux_sym_2504 L J₀ → ℂ), ∃ ζ,
  MvpolyComplexCardStruct2 L J₀ θ (Γ ⊓ aux_sym_5807 L J₀ M) (aux_sym_10288 s) ζ ∧ intermediateFieldComplexDef_2 L J₀ θ Γ ζ (aux_sym_1797 n (aux_sym_10288 (aux_sym_10288 s))) (aux_sym_10288 (aux_sym_10288 s)) ∧
    auxDef_1373 L J₀ θ M fun ω => aux_sym_10288 (ω + aux_sym_10288 s)

end aux_sym_4729
