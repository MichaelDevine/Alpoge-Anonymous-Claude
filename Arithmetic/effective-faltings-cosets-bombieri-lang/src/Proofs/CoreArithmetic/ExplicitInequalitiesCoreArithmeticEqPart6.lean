import Proofs.CoreArithmetic.PolynomialRingsNs518CoreArithmeticEqPart3
import Proofs.ArtinGalois.ExplicitInequalitiesArtinGaloisLePart2
import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart20
import Proofs.AbelianHeights.ExplicitInequalitiesLogLe542
import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart14
import Proofs.CoreArithmetic.ExplicitInequalitiesSumMem1480
import Proofs.CoreArithmetic.ExplicitInequalitiesComputableSumMem

namespace Arithmetic2.PolynomialRingsNs518.ExplicitInequalities

open Arithmetic2.PolynomialRingsNs518

theorem core_arithmetic_eq_lem_19344 : IsFinrankLePred36 :=
  artin_galois_eq_lem_8824 core_arithmetic_eq_lem_8820 core_arithmetic_eq_lem_1252 core_arithmetic_eq_lem_16354 coeff_eq_lem_650 core_arithmetic_eq_lem_21740 core_arithmetic_eq_lem_230

theorem core_arithmetic_eq_lem_10188 : ArtinGaloisStruct282 := core_arithmetic_eq_lem_504 core_arithmetic_eq_lem_8820 core_arithmetic_eq_lem_1252

theorem core_arithmetic_eq_lem_23436 : LogHeightDiscrFinrankStruct4 coreArithmeticDef_1570 :=
  abelian_heights_eq_lem_1876 finrank_eq_lem_316 combinatorics_graph_eq_lem_3960 artin_galois_eq_lem_8028 witt_subspace_eq_lem_518

theorem core_arithmetic_eq_lem_16894 : Primrec coreArithmeticDef_1570 := core_arithmetic_eq_lem_2614

theorem computable_eq_lem_1348 {B : ℕ → ℕ → ℕ} (hB : Primrec₂ B) : Primrec₂ (sumDef_624 B) :=
  core_arithmetic_eq_lem_11464 B hB

theorem computable_eq_lem_1206 {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) : Computable₂ (sumDef_624 B) :=
  core_arithmetic_eq_lem_23468 B hB

end Arithmetic2.PolynomialRingsNs518.ExplicitInequalities
