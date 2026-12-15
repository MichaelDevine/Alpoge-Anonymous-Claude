import Proofs.PolynomialRings.LPolynomialRingsEqPart3
import Proofs.PolynomialRings.LComputableEq370
import Proofs.PolynomialRings.LPolynomialRingsEqPart2
import Proofs.PolynomialRings.LCount2
import Proofs.PolynomialRings.LPolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticEqPart13
import Proofs.CoreArithmetic.ComputableEq788
import Proofs.ArtinGalois.LArtinGaloisEq
import Proofs.PolynomialRings.LPolynomialRings54
import Proofs.CoreArithmetic.KCoreArithmetic944

namespace ProjectiveVarieties.L

theorem core_arithmetic_prop_lem_1854 : ArtinGaloisStruct250 where
  val_fld_4798 := polynomial_rings_eq_lem_1982
  val_fld_736 := computable_eq_lem_370
  val_fld_4284 := polynomial_rings_eq_lem_4444
  val_fld_4780 := polynomial_rings_eq_lem_1444
  val_fld_1150 := polynomial_rings_eq_lem_5578
  val_fld_2252 := core_arithmetic_eq_lem_4062
  val_fld_4710 := computable_eq_lem_788
  countP := artin_galois_eq_lem_9970
  core_arithmetic_eq_lem_6186 := polynomial_rings_prop_lem_54

end ProjectiveVarieties.L

theorem ProjectiveVarieties.GeneralCase.core_arithmetic_eq_lem_6186 : ProjectiveVarieties.GeneralCase.General :=
  have o := ProjectiveVarieties.K.core_arithmetic_eq_lem_16656
  have q := ProjectiveVarieties.K.core_arithmetic_prop_lem_2882
  have l := q.val_fld_304 o
  have c := q.chartAt o l
  ProjectiveVarieties.L.core_arithmetic_prop_lem_1172 ProjectiveVarieties.K.core_arithmetic_eq_lem_21212 ProjectiveVarieties.K.core_arithmetic_eq_lem_6682 ProjectiveVarieties.K.core_arithmetic_prop_lem_944 ProjectiveVarieties.L.core_arithmetic_prop_lem_1854 (ProjectiveVarieties.E.core_arithmetic_prop_lem_1740.search ProjectiveVarieties.E.core_arithmetic_eq_lem_4562) ProjectiveVarieties.B.core_arithmetic_eq_lem_936 ProjectiveVarieties.K.core_arithmetic_eq_lem_172
    ProjectiveVarieties.K.core_arithmetic_eq_lem_8606 ProjectiveVarieties.K.core_arithmetic_eq_lem_2338 ProjectiveVarieties.F.core_arithmetic_eq_lem_168 (q.val_fld_2326 o l c (q.val_fld_4218 o l c))
    (q.val_fld_5298 o l c (q.val_fld_4218 o l c) (q.val_fld_1488 o) (q.val_fld_2774 o)) (q.val_fld_2568 o l) (q.pick o)
