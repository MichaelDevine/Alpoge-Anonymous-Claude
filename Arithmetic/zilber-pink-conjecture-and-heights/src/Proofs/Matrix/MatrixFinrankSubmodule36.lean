import Proofs.Matrix.MatrixDetFinrank28

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open Matrix aux_sym_6671

variable {n : ℕ} (D : aux_sym_2482 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def AuxNs5921 (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), ∃ μ₁ ∈ aux_sym_94 D μ₀, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (∀ x ∈ U, ad D.L ℂ μ₁ *ᵥ aux_decl_221 ℂ x ∈ aux_sym_2832.submoduleDef_84 ℂ (U : Set (Fin n → ℚ))) ∧
    S = aux_sym_2832.aux_decl_443 (Eqv D Γ) {μ ∈ aux_sym_94 D μ₀ | μ - μ₁ ∈ aux_sym_2832.submoduleDef_84 ℂ (U : Set (Fin n → ℚ))}

def aux_sym_6318 (μ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {μ' ∈ aux_sym_94 D μ₀ | ∃ (U : Submodule ℚ (Fin n → ℚ)) (φ : Matrix (Fin n) (Fin n) ℚ), D.u ≤ U ∧ μ ∈ aux_sym_108 D μ₀ U ∧
    (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U ∧ φ *ᵥ ad D.L ℚ x *ᵥ y - ad D.L ℚ (φ *ᵥ x) *ᵥ φ *ᵥ y ∈ D.u) ∧
    (∀ s ∈ D.u, φ *ᵥ s ∈ D.u) ∧ μ' - φ.map (Rat.cast : ℚ → ℂ) *ᵥ μ ∈ aux_sym_2832.submoduleDef_84 ℂ (D.u : Set (Fin n → ℚ))}

def submoduleComplexDef_32 (a : Fin n → ℂ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ G : Submodule ℚ (Fin n ⊕ Fin n → ℚ),
    (∀ x ∈ G, ∀ y ∈ G, Sum.elim (ad D.L ℚ (x ∘ .inl) *ᵥ y ∘ .inl) (ad D.L ℚ (x ∘ .inr) *ᵥ y ∘ .inr) ∈ G) ∧
    (∀ s ∈ D.u, Sum.elim s (fun _ => 0) ∈ G ∧ Sum.elim (fun _ => 0) s ∈ G) ∧ S.Nonempty ∧
    S = aux_sym_2832.aux_decl_443 (Eqv D Γ) {μ ∈ aux_sym_94 D μ₀ | Sum.elim a μ ∈ aux_sym_2832.submoduleDef_84 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))}

def finrankSubgroupComplexDef_2 : Prop :=
  ∀ (n : ℕ) (D : aux_sym_2482 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ aux_sym_8060 D → AuxNs326 D μ₀ Γ → ∀ a ∈ aux_sym_94 D μ₀,
    aux_sym_2832.AuxNs6434 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) (submoduleComplexDef_32 D μ₀ Γ a) (Eqv D Γ) (aux_sym_3558 D μ₀ - Module.finrank ℚ D.u)

def auxDef_5437 : Prop :=
  ∀ (n : ℕ) (D : aux_sym_2482 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ aux_sym_8060 D → AuxNs326 D μ₀ Γ →
    ∀ V, aux_sym_2832.auxDef_14139 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) V → {Q | Maximal (fun S => AuxNs5216 D μ₀ Γ S ∧ S ⊆ V) Q}.Finite ∧
      ∀ S, AuxNs5216 D μ₀ Γ S → S ⊆ V → ∃ Q, Maximal (fun S => AuxNs5216 D μ₀ Γ S ∧ S ⊆ V) Q ∧ S ⊆ Q

def subgroupComplexDef_14 : Prop :=
  ∀ (n : ℕ) (D : aux_sym_2482 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ aux_sym_8060 D → AuxNs326 D μ₀ Γ →
    ∀ V μ, aux_sym_2832.auxDef_14139 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) V →
      (∀ F ∈ aux_sym_4531 D μ₀ Γ, (∀ p ∈ V ∩ aux_sym_6318 D μ₀ μ, F p = 0) → ∀ p ∈ V, F p = 0) → AuxNs5921 D μ₀ Γ V

end AuxNs1671
