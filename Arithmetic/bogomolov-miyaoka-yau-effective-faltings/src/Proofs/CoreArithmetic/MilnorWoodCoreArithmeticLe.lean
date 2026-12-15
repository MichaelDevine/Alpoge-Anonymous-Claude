import Proofs.CoreArithmetic.FieldCoreArithmetic2590
import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart3
import Proofs.CoreArithmetic.MilnorWoodLinearRecurrence120
import Proofs.CoreArithmetic.PolynomialRingsNs482CoreArithmetic2590

namespace Arithmetic2.MilnorWood
open Genus.PolynomialRingsNs50 (card_le_lem_4)

theorem Field.core_arithmetic_le_lem_5394 : Field.SchemeSetting :=
  Field.core_arithmetic_eq_lem_18486 (Field.core_arithmetic_prop_lem_2590.top card_le_lem_4 MatrixLinearNs110.artin_galois_eq_lem_5076).1 (PolynomialRingsNs482.core_arithmetic_prop_lem_2590.val_fld_1270 card_le_lem_4)
    (PolynomialRingsNs482.core_arithmetic_prop_lem_2590.schemes_curves_eq_lem_654 card_le_lem_4 (PolynomialRingsNs482.core_arithmetic_prop_lem_2590.val_fld_1270 card_le_lem_4))

theorem core_arithmetic_prop_lem_2076 (s g : ℕ) (pos : 0 < g) (le : g ≤ s) :
    FinPlaceDiscrFinrankStruct10 g s (1 / (s + 1)) (nestedBound 22 s + 4 * s + 2 * s * ((4 * g + 2) ^ 4).factorial) :=
  (Field.core_arithmetic_prop_lem_2590.top card_le_lem_4 MatrixLinearNs110.artin_galois_eq_lem_5076).2 Field.core_arithmetic_le_lem_5394 g s _ _ pos (by positivity)
    (div_le_one_of_le₀ (by linarith [s.cast_nonneg (α := ℝ)]) (by positivity)) (linearRecurrenceDef_120 s g pos le)

end Arithmetic2.MilnorWood
