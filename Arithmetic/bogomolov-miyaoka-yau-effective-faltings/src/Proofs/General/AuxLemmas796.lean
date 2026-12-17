import Proofs.NumberField.NumberFieldPlaceLaurent4

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

def AuxNs5686 : Prop := ∀ n : ℕ, 0 < n → ∀ a < (1 : ℝ), ∀ b B, ¬ numberFieldPlaceLaurentDef_3 (2 * n + 1 - n.gcd 4) 1 a b B

def AuxNs6905 : Prop := ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ∀ b < (1 : ℝ), ∀ a B, ¬ numberFieldPlaceLaurentDef_3 g r a b B

end aux_sym_5167.aux_sym_7962.AuxNs1254
