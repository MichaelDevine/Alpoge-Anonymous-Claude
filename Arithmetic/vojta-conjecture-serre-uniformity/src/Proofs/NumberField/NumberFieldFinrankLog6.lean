import Proofs.NumberField.NumberFieldFinrankIdeal6
import Proofs.General.AuxLemmas160

namespace aux_sym_5167.AuxNs108
open NumberField Module aux_sym_4157

def AuxNs3189 (r n C E : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
  finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (finrankIdealLogDef_6 x + Real.log |(discr F : ℝ)| / finrank ℚ F) +
      C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)

def auxDef_1802 : Prop := ∀ r n : ℕ, AuxNs3189 r n (aux_sym_8097 3 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))
  (aux_sym_8097 2 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))

end aux_sym_5167.AuxNs108
