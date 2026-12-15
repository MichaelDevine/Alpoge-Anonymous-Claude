import Proofs.PolynomialRings.ZAbsSumEq
import Proofs.ComplexAnalytic.ComplexAnalyticNs78NormSumLe

set_option autoImplicit false
namespace PureShimuraBounds.Z.ComplexAnalyticNs78
theorem pow : ArtinGaloisStruct596 := sum_exists_of_norm_lem_2
theorem core_arithmetic_eq_lem_2194 : IsDetCardExistsPred2 := fun s i => (cont_eq_lem_72 s i).imp fun _ h => ⟨h.1.trans (tensorPower (by omega) (by omega)), h.2⟩
theorem core_arithmetic_eq_lem_20522 : IsMvpolyPolyDerivFrequentlyPred := coreArithmeticDef_12
end PureShimuraBounds.Z.ComplexAnalyticNs78
