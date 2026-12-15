module
public import Proofs.CoreArithmetic.AnalyticZeroFreePolynomialRingsEq
public import Proofs.CoreArithmetic.QuantitativeDegEq32
public import Proofs.CoreArithmetic.MatrixLinearNs510CoreArithmetic352

@[expose] public section

noncomputable section
namespace AnalyticZeroFree

theorem core_arithmetic_eq_lem_23994 : MatrixLinearNs510.GaloisStruct8 := fun L _ _ _ δ prop_fld_1244 hδ =>
  convex_measure_prop_lem_1788 (discr_prime_lt_lem L) prop_fld_1244 hδ.le
    (Field.Quantitative.artin_galois_lt_of_galois_lem L (Field.Quantitative.artin_galois_eq_of_galois_lem_36 Field.Quantitative.deg_eq_lem_32 L) δ prop_fld_1244 hδ)

theorem core_arithmetic_eq_lem_8932 : IsZetaLseriesNeZeroPred :=
  MatrixLinearNs510.core_arithmetic_prop_lem_3344 core_arithmetic_eq_lem_23994 polynomial_rings_eq_lem_56

theorem core_arithmetic_eq_lem_16914 : IsZetaLseriesEqZeroPred :=
  MatrixLinearNs510.core_arithmetic_prop_lem_352 core_arithmetic_eq_lem_23994 polynomial_rings_eq_lem_56

end AnalyticZeroFree
