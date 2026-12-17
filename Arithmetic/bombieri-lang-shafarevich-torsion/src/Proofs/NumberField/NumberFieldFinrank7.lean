import Proofs.NumberField.NumberFieldMvpolyFinrankDefs3
set_option autoImplicit false

namespace AuxNs6005

def auxDef_122 : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs6818.AuxNs1847 K N δ),
  {x : Projectivization K (Fin (N + 1) → K) | f.AuxStruct28 x.rep}.encard ≤ (ack 7 (N + δ + Module.finrank ℚ K) : ℕ)
def aux_sym_270 : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs6818.AuxNs1847 K N δ),
  {x : Projectivization K (Fin (N + 1) → K) | (ack 7 (N + δ + Module.finrank ℚ K) : ℕ) * f.aux_decl_273 x.rep ≤ 1}.encard ≤
    (ack 7 (N + δ + Module.finrank ℚ K) : ℕ)
def AuxNs4035 : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs6818.AuxNs1847 K N δ) (x : Fin (N + 1) → K), x ≠ 0 → ¬ f.AuxStruct28 x →
  1 < (ack 7 (N + δ + Module.finrank ℚ K) * δ ^ ack 7 (N + δ + Module.finrank ℚ K) : ℕ) * f.aux_decl_273 x

end AuxNs6005
