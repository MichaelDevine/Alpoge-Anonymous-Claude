import Proofs.CoreArithmetic.ArtinGaloisNs386CoreArithmetic2590
import Proofs.CoreArithmetic.FieldCoreArithmetic2590
import Proofs.CoreArithmetic.PolynomialRingsNs50CoreArithmetic2590
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEqPart3
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

namespace Arithmetic2.SmoothCurve
open MilnorWood

theorem core_arithmetic_eq_lem_15968 : CoreArithmeticStruct160 :=
  have s := Field.core_arithmetic_prop_lem_2590
  have c := Genus.PolynomialRingsNs50.card_le_lem_4
  have p := s.prime_abs_eq_lem s.closure
  ⟨core_arithmetic_eq_lem_11594, c, p, s.val_fld_2594 s.closure p, s.card_le_of_prime_lem_16 c s.closure p (s.val_fld_2594 s.closure p),
    s.dimension s.closure s.regular,
    s.expansion c s.closure p s.regular core_arithmetic_eq_lem_11594.combinatorics_graph_eq_lem_462 (s.parameter s.closure s.regular core_arithmetic_eq_lem_11594.combinatorics_graph_eq_lem_462),
    Field.ArtinGaloisNs386.core_arithmetic_prop_lem_2590.top c s.closure p⟩

end Arithmetic2.SmoothCurve
