import Proofs.MatrixLinear.ArtinGaloisNs122ArtinGaloisEq
import Proofs.PolynomialRings.ECoeffEq540

namespace ProjectiveVarieties.E

theorem core_arithmetic_eq_lem_896 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsComputableMonoExistsPred → IsArtinGaloisIffPred82 → IsDiscrFinrankCoeffExistsPred → IsFinrankLePred10 → AbelianHeightsStruct52 → IsLogHeightDiscrFinrankExistsPred28 → PolynomialRingsNs1106 IsAbelianHeightsExistsPred236 → IsDiscrFinrankComputableExistsPred10 :=
  fun o e => ArtinGaloisNs122.computable_eq_lem_80 o e (coeff_eq_lem_540 o e)

end ProjectiveVarieties.E
