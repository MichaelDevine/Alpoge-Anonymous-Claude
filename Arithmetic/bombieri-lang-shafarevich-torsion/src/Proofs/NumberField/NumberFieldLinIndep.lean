import Proofs.NumberField.NumberFieldFinrankLinIndep
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank4
set_option autoImplicit false

namespace aux_sym_3085.Poly
open aux_sym_5167.aux_sym_6953

def Over {K : aux_decl_563} [NumberField K] (A : AuxNs6036 K) (H : ℝ) : Prop :=
  1 ≤ H ∧ ∀ ω : AuxNs1953 K A.auxDef_212 A.dim, ω.AuxNs315 → AuxNs108.AuxNs5120 K A ω H

def auxDef_9782 : Prop := AuxNs366 fun {_ _ A _} c B => A.dim ≠ 0 → (∀ P, AuxNs48 {P} → Over A (B * c.aux_decl_273 P)) ∧
  (∀ t, AuxNs48 {P | c.aux_decl_273 P ≤ t} → Over A (B * t)) ∧ ∀ (r : ℕ) (P : Fin r → AuxNs243 A), LinearIndependent ℤ P →
    AuxNs48 (Set.range P) → Over A ((B * r) ^ r * c.aux_decl_305 P)

end aux_sym_3085.Poly
