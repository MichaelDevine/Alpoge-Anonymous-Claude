import Proofs.NumberField.NumberFieldMvpolyFinrankDefs3
set_option autoImplicit false

namespace AuxNs5267

def auxDef_122 : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs6818.AuxNs1847 K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | f.AuxStruct28 x.rep}.encard ≤ B

end AuxNs5267
