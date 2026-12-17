import Proofs.NumberField.NumberFieldMvpolyFinrankDefs3
set_option autoImplicit false

namespace AuxNs4500

def aux_sym_270 : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs6818.AuxNs1847 K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | B * f.aux_decl_273 x.rep ≤ 1}.encard ≤ B

end AuxNs4500
