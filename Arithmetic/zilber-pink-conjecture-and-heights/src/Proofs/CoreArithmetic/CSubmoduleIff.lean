import Proofs.LinearRecurrence.MatrixLinearNs1090LinearRecurrenceNs94
import Proofs.MatrixLinear.CPolynomialRingsNs38

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs1090.C

theorem IsSubmoduleIffPred (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.MatrixLinearNs2454) (witt_subspace_le_lem_560 : MatrixLinearNs2372.MatrixLinearNs1934) : IsFinrankPrimeValExistsPred := artinGaloisDef_318 matrix_linear_exists_lem_470 sqrtNormIntegralDef witt_subspace_eq_lem_2272 witt_subspace_le_lem_560

theorem artin_galois_exists_lem_670 : CoreArithmeticNs1770 := fun ℓ _ D g a => by
  obtain ⟨L', J, h, e, A, A', α, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := det_norm_exists_of_prime_lem ℓ D.mem g a.1 a.2
  exact ⟨L', J, h, e, A, A', α, h1, h2, h3, h4, fun i k => (h5 i k).trans_eq (by simp), fun i k => (core_arithmetic_eq_lem_23628 i k).trans_eq (by simp)⟩

end PureShimura.MatrixLinearNs1090.C
