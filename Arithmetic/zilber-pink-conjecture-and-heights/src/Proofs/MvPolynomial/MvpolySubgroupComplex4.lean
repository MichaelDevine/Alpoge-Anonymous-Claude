import Proofs.IntermediateField.IntermediateFieldMvpolySubgroupDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729
open aux_sym_6671 MvPolynomial

variable {n : ℕ} (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → aux_sym_2504 L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def mvpolyAevalDef_99 (c : ℕ → ℕ) : Prop :=
  ∀ V, aux_sym_223 L J₀ Γ V → ∀ b, mvpolyComplexOptionDef_6 L J₀ θ b V →
    {W | auxDef_1201 L J₀ Γ V W}.Finite ∧ {W | auxDef_1201 L J₀ Γ V W}.ncard ≤ c b ∧ ∀ W, auxDef_1201 L J₀ Γ V W → mvpolyComplexOptionDef_6 L J₀ θ (c b) W ∧
      (dim L J₀ Γ W = 0 → ∀ x ∈ aux_decl_194 L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ aux_sym_1601 (c b) P ∧ aeval (fun _ => x i / x j) P = 0)

def complexDef_507 : Prop := AuxNs366 fun {n} L J₀ M s => ∀ Γ, AuxNs73 L J₀ Γ s → ∃ (r : ℕ) (θ : Fin r → aux_sym_2504 L J₀ → ℂ), ∃ ζ,
  MvpolyComplexCardStruct2 L J₀ θ (Γ ⊓ aux_sym_5807 L J₀ M) (aux_sym_10288 s) ζ ∧ intermediateFieldComplexDef_2 L J₀ θ Γ ζ (aux_sym_1797 n (aux_sym_10288 (aux_sym_10288 s))) (aux_sym_10288 (aux_sym_10288 s)) ∧
    auxDef_1373 L J₀ θ M (fun ω => aux_sym_10288 (ω + aux_sym_10288 s)) ∧ mvpolyAevalDef_99 L J₀ θ Γ fun b => aux_sym_10288^[12] (b + s)

end aux_sym_4729
