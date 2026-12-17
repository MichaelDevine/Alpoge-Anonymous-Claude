import Proofs.Matrix.MatrixRingHomPrime4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs6498

variable {p : ℕ} [Fact p.Prime] {v : aux_sym_360 p} {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38}
def AuxStruct134 (𝒜 : ∀ M, Set (AuxStruct121 v C s M)) : Prop := ∀ L M, L ∣ 3 * M → M.Coprime p → ∀ b ∈ 𝒜 L, ∀ x' y E', b.aux_sym_7508 x' y E' →
  ∃ a ∈ 𝒜 (3 * M), ∃ x η c, (∃ E, a.aux_sym_7508 x y E) ∧ RingHom.comp x η = x' ∧ Over a b η c 1

end aux_sym_6671.AuxNs6498
