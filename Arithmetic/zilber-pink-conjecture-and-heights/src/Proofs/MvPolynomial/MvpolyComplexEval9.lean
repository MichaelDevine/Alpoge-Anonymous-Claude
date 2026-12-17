import Proofs.MvPolynomial.MvpolyMatrixDet193

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_10278.U
open W (auxDef_194 aux_sym_8415)
def auxDef_6616 : Prop := ∀ g, aux_sym_9078.AuxNs1460 fun M => ∀ D₀ n q p b c₁, auxDef_194 D₀ → aux_sym_6058 D₀ → 0 < b → 0 < p → aux_sym_8984 g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι B B → aux_sym_8690 (g := g) D 1 r τ B q → aux_sym_4578 D 1 τ p b 𝒥 → AuxNs5727 D Γ B → d ≤ B →
    AuxNs163 D 1 τ (fun _ => Γ) D.X d → AuxNs223 D τ M p b 𝒥 Γ B c₁ → AuxNs2654 D τ M p b 𝒥 Γ B c 1 k
open MvPolynomial (eval) in
def mvpolyComplexEvalDef_40 : Prop := ∀ g, aux_sym_9078.AuxNs1460 fun M => ∀ (D : AuxStruct54) r τ B q p b 𝒥 Γ Y d, 0 < b → 0 < p → auxDef_194 D → aux_sym_8690 (g := g) D 1 r τ B q →
  aux_sym_4578 D 1 τ p b 𝒥 → aux_sym_8984 g M b → AuxNs5727 D Γ Y → AuxNs163 D 1 τ (fun _ => Γ) D.X d → let z := fun y => aux_sym_9078.aux_sym_9136 (M * (3 * d)) (τ y)
  mvpolyComplexNhdsDef D.X z (W.aux_decl_190 D) ∧ ∀ k f, aux_sym_4509 D Γ 1 (p * k) f → W.Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧
    ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
end aux_sym_6671.aux_sym_10278.U
