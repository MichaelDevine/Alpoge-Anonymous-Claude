import Proofs.Derivation.DerivationPolyMatrix5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix
variable {p : ℕ} [Fact p.Prime] (v : AuxNs6498.aux_sym_360 p) {D : AuxStruct54} (C : D.AuxNs171) (s : AuxNs6498.AuxNs38) {l : ℕ} (H : aux_sym_7836.AuxNs4060 s.N l)
  (𝒜 : ∀ M, Set (AuxNs6498.AuxStruct121 v C s M)) (Φ : ∀ {M} (a : AuxNs6498.AuxStruct121 v C s M), (a.R →+* a.R) → aux_sym_5046 s.N a.R)
def ringHomDef_52 : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ φ (x : a.R →+* v.V), AuxNs6498.Lift a φ →
  ∃ g ∈ aux_sym_5566.G H ⊤ (⊤ : Subring ℂ), (Φ a φ).map (fun f => (x f : ℂ)) = (p : ℂ) • g
def aux_sym_4990 : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V), v.auxDef_8896 σ ∨ v.AuxNs3849 σ → (∀ x, (σ' x : ℂ) = σ x) → ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3,
  ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : aux_sym_5046 s.N ℂ), AuxNs6498.aux_sym_10430 D D d α → a.aux_sym_7508 x y E → b.aux_sym_7508 x₁ (AuxNs6498.aux_sym_79 α y) E₁ → C.AuxNs1714 σ y y' u →
    C.AuxNs1714 σ (AuxNs6498.aux_sym_79 α y) (AuxNs6498.aux_sym_79 β y') u₁ → aux_sym_5838 u u₁ α β → a.aux_sym_7508 (σ'.comp x) y' E' → b.aux_sym_7508 (σ'.comp x₁) (AuxNs6498.aux_sym_79 β y') E₁' →
    E₁ * AuxNs6498.aux_decl_38 α = k * E → E₁' * AuxNs6498.aux_decl_38 β = k.map σ * E'
def coprimeDef_7 (D : AuxStruct54) (p : ℕ) : Prop := ∀ d α, AuxNs6498.aux_sym_10430 D D d α → ∃ d' α' j β, Nat.Coprime d' p ∧ AuxNs6498.aux_sym_10430 D D d' α' ∧
  AuxNs6498.aux_sym_10430 D D (p ^ j) β ∧ AuxNs6498.Eqv p 3 β 1 ∧ α = α' * β
end aux_sym_6671.aux_sym_4504
