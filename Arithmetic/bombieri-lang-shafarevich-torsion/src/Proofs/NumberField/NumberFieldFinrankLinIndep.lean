import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix4
set_option autoImplicit false

namespace aux_sym_3085.Poly
open Module aux_sym_5167.aux_sym_6953

def AuxNs366 (T : ∀ {K : aux_decl_563} [NumberField K] {A : AuxNs6036 K} {m : ℕ}, AuxNs43 A m → ℕ → Prop) : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) (m : ℕ) (c : AuxNs43 A m), T c ((2 * finrank ℚ K) ^ ack 32 A.dim)

def auxDef_9592 : Prop := AuxNs366 fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, AuxNs48 {P} → AuxNs1162 A (B * c.aux_decl_273 P)

def auxDef_5817 : Prop := AuxNs366 fun {_ _ A _} c B => A.dim ≠ 0 → ∀ t, AuxNs48 {P | c.aux_decl_273 P ≤ t} → AuxNs1162 A (B * t)

def AuxNs4035 : Prop := AuxNs366 fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.aux_decl_273 P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (AuxNs243 A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.aux_decl_273 P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

def linIndepDef : Prop := AuxNs366 fun {_ _ A _} c B => ∀ (r : ℕ) (P : Fin r → AuxNs243 A), LinearIndependent ℤ P →
  1 ≤ (B * r) ^ r * c.aux_decl_305 P ∧ (A.dim ≠ 0 → AuxNs48 (Set.range P) → AuxNs1162 A ((B * r) ^ r * c.aux_decl_305 P))

end aux_sym_3085.Poly
