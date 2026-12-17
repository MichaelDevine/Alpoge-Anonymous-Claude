import Proofs.NumberField.NumberFieldFinrankIdeal24
import Proofs.General.AuxLemmas1307

namespace aux_sym_5167.aux_sym_10058.aux_sym_388
open NumberField Module aux_sym_4157

def numberFieldFinrankLogDef_40 : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ht x ≤ (1 + 1 / ((t : ℝ) + 1)) * finrankIdealLogDef_6 x + (aux_sym_8097 3 (2 ^ 13 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ aux_sym_8097 2 (2 ^ 11 * (t + 2)))

end aux_sym_5167.aux_sym_10058.aux_sym_388
