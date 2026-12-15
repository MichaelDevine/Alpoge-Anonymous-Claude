module
public import Proofs.PolynomialRings.CoreArithmeticNs2430MvpolyPolyNat

@[expose] public section

namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430

theorem core_arithmetic_prop_lem_3732 (V : ℕ → ℕ) (bound : PolynomialRingsNs1882 V) (core_arithmetic_eq_lem_10088 : IsPolynomialRingsEqPred402)
    (core_arithmetic_le_lem_2438 : IsPolynomialRingsEqPred686) (h_step_hyp_6152 : CoreArithmeticNs478) (artin_galois_eq_lem_6676 : ArtinGaloisNs358)
    (polynomial_rings_eq_lem_3262 : PolynomialRingsNs766) (mvpoly_poly_supp_eq_lem_8 : PolynomialRingsNs682) (matrix_linear_exists_of_mvpoly_poly_lem_62 : PolynomialRingsNs880)
    (h_step_hyp_412 : ArtinGaloisEmbeddingNs) (h_step_hyp_37674 : PolynomialRingsNs2124) : IsNcardExistsPred36 V :=
  h_step_hyp_37674 V bound core_arithmetic_eq_lem_10088 core_arithmetic_le_lem_2438 h_step_hyp_6152 artin_galois_eq_lem_6676 polynomial_rings_eq_lem_3262 mvpoly_poly_supp_eq_lem_8 matrix_linear_exists_of_mvpoly_poly_lem_62 h_step_hyp_412

theorem core_arithmetic_prop_lem_3892 (V : ℕ → ℕ) (bound : PolynomialRingsNs1882 V) (core_arithmetic_eq_lem_10088 : IsPolynomialRingsEqPred402)
    (core_arithmetic_le_lem_2438 : IsPolynomialRingsEqPred686) (h_step_hyp_6152 : CoreArithmeticNs478) (artin_galois_eq_lem_6676 : ArtinGaloisNs358)
    (polynomial_rings_eq_lem_3262 : PolynomialRingsNs766) (mvpoly_poly_supp_eq_lem_8 : PolynomialRingsNs682) (matrix_linear_exists_of_mvpoly_poly_lem_62 : PolynomialRingsNs880)
    (h_step_hyp_412 : ArtinGaloisEmbeddingNs) (h_step_hyp_37674 : PolynomialRingsNs2124) (core_arithmetic_eq_lem_22130 : IsPolynomialRingsEqPred786) :
    IsNcardExistsPred16 :=
  core_arithmetic_eq_lem_22130 V (core_arithmetic_prop_lem_3732 V bound core_arithmetic_eq_lem_10088 core_arithmetic_le_lem_2438 h_step_hyp_6152 artin_galois_eq_lem_6676 polynomial_rings_eq_lem_3262
    mvpoly_poly_supp_eq_lem_8 matrix_linear_exists_of_mvpoly_poly_lem_62 h_step_hyp_412 h_step_hyp_37674)

theorem core_arithmetic_prop_lem_2870 (V : ℕ → ℕ) (bound : PolynomialRingsNs1882 V) (polynomial_rings_eq_lem_3262 : PolynomialRingsNs766)
    (mvpoly_poly_supp_eq_lem_8 : PolynomialRingsNs682) (matrix_linear_exists_of_mvpoly_poly_lem_62 : PolynomialRingsNs880) (h_step_hyp_412 : IsNatDegEqZeroPred2)
    (h_step_hyp_42594 : IsPolynomialRingsEqPred368) : IsNcardNeZeroPred V :=
  h_step_hyp_42594 V bound polynomial_rings_eq_lem_3262 mvpoly_poly_supp_eq_lem_8 matrix_linear_exists_of_mvpoly_poly_lem_62 h_step_hyp_412

theorem core_arithmetic_prop_lem_1336 (V : ℕ → ℕ) (bound : PolynomialRingsNs1882 V) (polynomial_rings_eq_lem_3262 : PolynomialRingsNs766)
    (mvpoly_poly_supp_eq_lem_8 : PolynomialRingsNs682) (matrix_linear_exists_of_mvpoly_poly_lem_62 : PolynomialRingsNs880) (h_step_hyp_412 : IsNatDegEqZeroPred2)
    (h_step_hyp_42594 : IsPolynomialRingsEqPred368) (core_arithmetic_eq_lem_22130 : IsPolynomialRingsEqPred196) : CoreArithmeticContinuityNs :=
  core_arithmetic_eq_lem_22130 V (core_arithmetic_prop_lem_2870 V bound polynomial_rings_eq_lem_3262 mvpoly_poly_supp_eq_lem_8 matrix_linear_exists_of_mvpoly_poly_lem_62 h_step_hyp_412 h_step_hyp_42594)

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
