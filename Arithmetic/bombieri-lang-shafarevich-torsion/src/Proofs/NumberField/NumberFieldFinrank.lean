import Proofs.NumberField.NumberFieldMvpolyFinrankDefs3
set_option autoImplicit false

namespace AuxNs6818

def numberFieldFinrankDef_25 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs1847 K 2 δ) (x : Fin 3 → K),
  x ≠ 0 → ¬ f.AuxStruct28 x → 1 ≤ (δ : ℝ) ^ (c * Module.finrank ℚ K ^ κ) * f.aux_decl_273 x

end AuxNs6818
