import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.MatrixLinearNs412MatrixLinearFinite

namespace Arithmetic2.CoreArithmeticNs3662.Pair

theorem core_arithmetic_eq_lem_18258 : IsArtinGaloisEqPred1278 := by
  intro hA
  unfold CutOutInWeight
  intro L Ω _ _ _ t hB V _ _ ν W hν
  have := MatrixLinearNs412.matrix_linear_finite_of_submodule_lem_8 hν
  exact ⟨fun a ε hε ha hW => MatrixLinearNs412.deriv_exists_of_mvpoly_poly_lem_14 hε ha hW,
    fun ν' a hν' hle hN => MatrixLinearNs412.matrix_linear_prop_of_submodule_lem_98 hA hB hν hν' hle hN,
    fun a h => MatrixLinearNs412.convex_measure_le_lem_3602 hA hB hν h, MatrixLinearNs412.artin_galois_prop_lem_1338 hA hB ν⟩

end Arithmetic2.CoreArithmeticNs3662.Pair
