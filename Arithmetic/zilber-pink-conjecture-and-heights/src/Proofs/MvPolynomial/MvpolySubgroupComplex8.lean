import Proofs.MvPolynomial.MvpolySubgroupComplex3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729
open aux_sym_6671 MvPolynomial

variable {n : ℕ} (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → aux_sym_2504 L J₀ → ℂ)

def auxDef_7968 (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), aux_sym_5807 L J₀ M ≤ Γ → Γ ≤ aux_sym_5807 L J₀ 1 → ∀ V, aux_sym_223 L J₀ Γ V → ∀ b, mvpolyComplexOptionDef_6 L J₀ θ b V →
    {W | auxDef_1201 L J₀ Γ V W}.Finite ∧ {W | auxDef_1201 L J₀ Γ V W}.ncard ≤ c b ∧ ∀ W, auxDef_1201 L J₀ Γ V W → mvpolyComplexOptionDef_6 L J₀ θ (c b) W ∧
      (dim L J₀ Γ W = 0 → ∀ x ∈ aux_decl_194 L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ aux_sym_1601 (c b) P ∧ aeval (fun _ => x i / x j) P = 0)

def AuxNs1028 : Prop := AuxNs366 fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → aux_sym_2504 L J₀ → ℂ), ∃ ζ, AuxNs400 L J₀ θ M (aux_sym_10288 s) ζ ∧
  AuxNs203 L J₀ θ M ζ (aux_sym_1797 n (aux_sym_10288 (aux_sym_10288 s))) (aux_sym_10288 (aux_sym_10288 s)) ∧ auxDef_147 L J₀ θ M (fun ω => aux_sym_10288 (ω + s)) ∧
    auxDef_7968 L J₀ θ M fun b => aux_sym_10288^[12] (b + s)

end aux_sym_4729
