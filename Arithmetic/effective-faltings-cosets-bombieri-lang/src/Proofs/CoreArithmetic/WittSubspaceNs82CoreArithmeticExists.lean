import Proofs.CoreArithmetic.WittSubspaceNs82CoreArithmetic1710
import Proofs.CoreArithmetic.WittSubspaceNs82CoreArithmeticEq
import Proofs.CoreArithmetic.WittSubspaceNs1056CoreArithmeticEqPart3
import Proofs.WittSubspace.WittSubspaceNs82WittWittSubspaceEq
import Proofs.PolynomialRings.WittSubspaceNs82PolynomialRingsLe
import Proofs.CoreArithmetic.WittSubspaceNs82CoreArithmeticLe
import Proofs.CoreArithmetic.WittSubspaceNs82SumLe1502
import Proofs.CoreArithmetic.WittSubspaceNs82CoreArithmeticLePart2
import Proofs.PolynomialRings.WittSubspaceNs82PolynomialRingsEqPart3
import Proofs.PolynomialRings.WittSubspaceNs82LogHeightNe
import Proofs.PolynomialRings.WittSubspaceNs82PolynomialRingsEqPart7
import Proofs.WittSubspace.WittSubspaceNs82ZmodNeZero
import Proofs.WittSubspace.WittSubspaceNs82CoeffEq564

namespace Arithmetic2.WittSubspaceNs82

theorem core_arithmetic_exists_of_log_surj_lem : ArtinGaloisNs760 :=
  polynomial_rings_eq_lem_6272 core_arithmetic_lt_lem_654 core_arithmetic_exists_lem_362 core_arithmetic_le_lem_840 abelianHeightsDef_650 polynomial_rings_le_lem_998 mvpoly_poly_eq_lem_2228 prime_eq_lem_32 witt_subspace_eq_lem_1564

theorem core_arithmetic_prop_lem_3658 {B blockSize supp_coeff_eq_lem_2 kf : ℕ → ℕ} {s q : ℕ} (hB : IsCardLePred14 B) (hO : IsCardLePred122 blockSize)
    (hc : IsPrimeEqPred40 q s supp_coeff_eq_lem_2 kf) (hq : 3 ≤ q) (d t : ℕ) :
    MvpolyPolyFinrankStruct38 d q (1 / (t + 1)) (coreArithmeticDef_1474 wittSubspaceDef_410 B blockSize s supp_coeff_eq_lem_2 kf d q t) :=
  core_arithmetic_prop_lem_174 core_arithmetic_exists_of_log_surj_lem core_arithmetic_eq_lem_20340 WittSubspaceNs1056.core_arithmetic_eq_lem_21770 witt_subspace_eq_lem_310 core_arithmetic_le_lem_840 hB hO hc hq d t

end Arithmetic2.WittSubspaceNs82
