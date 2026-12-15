import Proofs.CoreArithmetic.CoreArithmeticNs3240CoreArithmetic1488
import Proofs.CoreArithmetic.AbelianHeightsNs304WittSubspace534
import Proofs.AbelianHeights.AbelianHeightsNs304Mono

namespace AbelianHeightsNs304

theorem core_arithmetic_prop_lem_1362 {a e b : ℕ} (h : GaloisImages.ExplicitBounds (AbcStatement.tower 2 a) (2 ^ e)) (h₁ : 9 ≤ e) (h₂ : e ≤ a)
    (h₃ : a + e + 36 ≤ b) : GaloisImages.Uniform2 (2 ^ 2 ^ b) := mono (coreArithmeticDef_16 _ _ h) (abelian_heights_le_lem_6 h₁ h₂ h₃)

theorem ncard_eq_lem : GaloisImages.Uniform2 (2 ^ 2 ^ 2 ^ 20) :=
  core_arithmetic_prop_lem_1362 (log_height_discr_finrank_le_lem_6 (Arithmetic2.AllDegreesForm.Bounded2.CoreArithmeticNs3240.core_arithmetic_eq_lem_19242 10)) (by norm_num) (by norm_num) (by norm_num)

end AbelianHeightsNs304
