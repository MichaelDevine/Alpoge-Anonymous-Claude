import Proofs.ArtinGalois.CoreArithmeticNs1384ArtinGalois944
import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmeticExists

namespace CoreArithmeticNs1384

open CoreArithmeticNs2522.CoreArithmeticNs1526

theorem core_arithmetic_eq_lem_5134 {e C} (h : WittSubspaceNs424.PolynomialRingsNs780 e C) : IsMatrixIffPred fun T δ b => .some (coreArithmeticDef_1092 T e C δ b) :=
  artin_galois_prop_lem_546 fun K _ n β T t δ b o i => ⟨_, Part.mem_some _, core_arithmetic_eq_lem_5704 e C h K n β T t δ b o i⟩

end CoreArithmeticNs1384
