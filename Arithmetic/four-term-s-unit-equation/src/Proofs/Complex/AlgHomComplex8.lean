import Proofs.Scheme.SchemeDerivationAlgHom

namespace aux_sym_5167.AuxNs1900
open aux_sym_5167.AuxNs899

def auxDef_10016 : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] (a : Fin 4 → L), AuxNs699 ℂ L → aux_sym_2928 ℂ L ≤ 1 →
  a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 → (¬ ∃ (g : L) (c : Fin 4 → ℂ), ∀ i, a i = algebraMap ℂ L (c i) * g) →
  a 0 ^ 8 = a 1 ^ 8 ∨ a 0 ^ 8 = a 2 ^ 8 ∨ a 0 ^ 8 + a 3 ^ 8 = 0 ∨ auxDef_8992 (aux_sym_10853 a)

def auxDef_6699 : Prop := auxDef_860 → auxDef_10922 → aux_sym_4461.AuxNs1902 → aux_sym_4461.valuationDerivationDef_3 → AuxNs2639 → auxDef_10016

end aux_sym_5167.AuxNs1900
