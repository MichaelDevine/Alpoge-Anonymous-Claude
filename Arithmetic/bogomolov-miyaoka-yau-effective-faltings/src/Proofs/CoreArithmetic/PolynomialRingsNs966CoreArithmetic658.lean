import Proofs.CoreArithmetic.PolynomialRingsNs966WittSubspaceWitt
import Proofs.CoreArithmetic.PolynomialRingsNs966CoreArithmeticLePart3
import Proofs.CoreArithmetic.CurvesCoreArithmetic2590
import Proofs.CoreArithmetic.MatrixLinearNs110Sum50

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966
open MatrixLinearNs110

theorem core_arithmetic_prop_lem_658 (p : WittSubspaceNs1034) (s : CoreArithmeticNs908) (forms : InjValStruct) :
    (PolynomialRingsNs1842.IsArtinGaloisEqPred1706 → CoreArithmeticNs120) ∧ (PolynomialRingsNs1842.IsCoreArithmeticExistsPred522 → IsArtinGaloisIffPred8) :=
  have c := Curves.core_arithmetic_prop_lem_2590
  have h := polynomial_rings_eq_lem_6386 p s artin_galois_eq_lem_5076 c.val_fld_2934 (c.val_fld_5142 CoreArithmeticNs1772 artin_galois_eq_lem_5076
    (witt_subspace_eq_lem_2218 CoreArithmeticNs1772 artin_galois_eq_lem_5076) c.val_fld_2934 (c.val_fld_3878 CoreArithmeticNs1772)
    (c.val_fld_2154 CoreArithmeticNs1772) c.val_fld_744) forms core_arithmetic_eq_lem_2276 core_arithmetic_le_lem_4886
  ⟨fun v => h.1 v (fun g => ack 16 (g + 5)) core_arithmetic_le_lem_3912,
    fun v => h.2 v (fun g => ack 16 (g + 5)) core_arithmetic_le_lem_3912⟩

end Arithmetic2.MilnorWood.PolynomialRingsNs966
