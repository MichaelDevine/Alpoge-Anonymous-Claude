import Proofs.Matrix.MatrixDetSubmodule10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.AuxNs317
open Filter Topology

def complexTendstoEventuallyDef_2 : Prop := ∀ (D : AuxStruct54) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : aux_sym_5046 D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
  ‖D.aux_sym_9256 g y₁‖ = aux_decl_156 D y₁ ∧ ∀ f ∈ D.aux_sym_4913, ∃ E : ℕ → aux_sym_3583 D.n ℝ → ℂ, (∀ᶠ k in atTop, D.AuxStruct153 M k (E k) ∧ aux_sym_5701 D k (E k)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.aux_sym_9256 g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.aux_sym_5807 M, aux_sym_47 γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (aux_decl_156 D y * aux_decl_156 D y₁) ^ k) atTop (𝓝 0)
def auxDef_7998 : Prop := ∀ (D : AuxStruct54) (M : ℕ), 0 < M → 3 ∣ M → ∃ 𝒞 : Set D.AuxNs3719, 𝒞.Finite ∧
  (∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 M, ∃ a ∈ 𝒞, aux_sym_47 γ y ∈ a.set) ∧ ∀ a ∈ 𝒞, ∃ k f, 0 < k ∧ D.AuxStruct153 M k f ∧ AuxNs1402 a k f


end aux_sym_6671.aux_sym_10665.AuxNs317
