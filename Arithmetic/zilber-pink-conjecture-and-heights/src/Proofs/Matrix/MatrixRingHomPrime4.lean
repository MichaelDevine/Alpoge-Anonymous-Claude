import Proofs.Derivation.DerivationPolyMatrix4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs6498
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : aux_sym_360 p} {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38}
def AuxNs5559 (D : AuxStruct54) (r m : ℕ) (U : aux_sym_5898 D.n) (α : aux_sym_5046 D.n ℚ) : Prop := (∃ j, aux_sym_10430 D D (r ^ j) α) ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
  ∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a
def coprimeSumDef (𝒜 : ∀ M, Set (AuxStruct121 v C s M)) (r m : ℕ) (c : aux_sym_3583 D.n ℝ) (𝔱 : aux_sym_5898 D.n) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M),
  ∀ U, U = ⊤ ∨ finrankDef_2 c 𝔱 U → ∀ x, ∀ y ∈ D.aux_sym_179 U c, ∀ E (n : ℕ) (b : Fin n → v.V) (h : Fin n → a.R), a.aux_sym_7508 x y E →
    IsUnit (∑ l, b l * x (h l)) → ∃ α x' E', AuxNs5559 D r m U α ∧ a.aux_sym_7508 x' (aux_sym_79 α c) E' ∧ IsUnit (∑ l, b l * x' (h l))
def ringHomDef_70 (𝒜 : ∀ M, Set (AuxStruct121 v C s M)) : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ c ∈ 𝒜 M, ∀ η g x y E, Over c a η g 1 →
  a.aux_sym_7508 (RingHom.comp x η) y E → ∃ E', c.aux_sym_7508 x y E'

end aux_sym_6671.AuxNs6498
