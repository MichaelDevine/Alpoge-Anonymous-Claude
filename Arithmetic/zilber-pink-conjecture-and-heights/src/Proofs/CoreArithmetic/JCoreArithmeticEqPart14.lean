import Proofs.CoreArithmetic.JCoreArithmeticEqPart15
import Proofs.CoreArithmetic.MatrixLinearNs192MvpolyPoly862
import Proofs.PolynomialRings.PolynomialRingsNs58PolynomialRingsEqPart2
import Proofs.ArtinGalois.AbelianHeightsNs112ArtinGaloisEq
import Proofs.ArtinGalois.MatrixLinearNs192CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs192MatrixLinearMatrix
import Proofs.MatrixLinear.MatrixLinearNs192MatrixLinearMem
import Proofs.MatrixLinear.MatrixLinearNs192FinrankSubmoduleLe

set_option autoImplicit false

namespace ArtinGaloisNs298.J
open MatrixLinearNs2372 CoreArithmeticNs1846

theorem core_arithmetic_eq_lem_17920 : OptimalSubvarieties.MatrixLinearNs192.MatrixLinearStruct158 := OptimalSubvarieties.MatrixLinearNs192.abs_eq_zero_lem_336 (core_arithmetic_eq_lem_10512 ⟨⟩)
theorem artin_galois_eq_lem_9344 : OptimalSubvarieties.MatrixLinearNs192.IsPolynomialRingsLePred130 := OptimalSubvarieties.MatrixLinearNs192.AbelianHeightsNs112.artin_galois_eq_lem_9344 (core_arithmetic_eq_lem_5050 ⟨⟩) (core_arithmetic_eq_lem_9982 ⟨⟩) (core_arithmetic_eq_lem_12406 ⟨⟩) core_arithmetic_eq_lem_17920
theorem low : OptimalSubvarieties.MatrixLinearNs192.IsMatrixLinearLePred112 :=
  OptimalSubvarieties.MatrixLinearNs192.AbelianHeightsNs112.low (core_arithmetic_eq_lem_5050 ⟨⟩) (core_arithmetic_eq_lem_7944 ⟨⟩) (core_arithmetic_eq_lem_9982 ⟨⟩) (core_arithmetic_eq_lem_12406 ⟨⟩) core_arithmetic_eq_lem_17920 (OptimalSubvarieties.MatrixLinearNs192.matrix_linear_eq_lem_12450 (core_arithmetic_eq_lem_7944 ⟨⟩)) artin_galois_eq_lem_9344

theorem core_arithmetic_eq_lem_14870 (o : CoreArithmeticNs706) (k : OptimalSubvarieties.MatrixLinearNs192.PolynomialRingsNs954) : OptimalSubvarieties.MatrixLinearNs192.IsPolynomialRingsEqPred342 :=
  OptimalSubvarieties.MatrixLinearNs192.core_arithmetic_eq_lem_14870 (core_arithmetic_eq_lem_7944 ⟨⟩) (core_arithmetic_eq_lem_12406 ⟨⟩) (G.polynomial_rings_eq_lem_6584 core_arithmetic_eq_lem_20046.alg o.size)
    (OptimalSubvarieties.MatrixLinearNs192.AbelianHeightsNs112.artinGaloisDef_58 (core_arithmetic_eq_lem_5050 ⟨⟩) (core_arithmetic_eq_lem_7944 ⟨⟩) (core_arithmetic_eq_lem_9982 ⟨⟩) (core_arithmetic_eq_lem_12406 ⟨⟩) core_arithmetic_le_lem_4776 linear_recurrence_iff_lem_14.alg matrix_linear_eq_zero_lem_944.pair) o.core_arithmetic_eq_lem_14142 (core_arithmetic_prop_lem_672 o.card_le_of_mvpoly_poly_lem_20)
    (core_arithmetic_eq_lem_25424 o) (OptimalSubvarieties.MatrixLinearNs192.abelianHeightsDef_16 (core_arithmetic_eq_lem_7944 ⟨⟩) (core_arithmetic_eq_lem_12406 ⟨⟩) CurveReduction.ArtinGaloisNs678.core_arithmetic_eq_lem_192) k
    (OptimalSubvarieties.MatrixLinearNs192.artin_galois_eq_lem_7748 CoreArithmeticNs1418.abs_exists_lem (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_7944 ⟨⟩) (core_arithmetic_eq_lem_15920 ⟨⟩))

theorem core_arithmetic_prop_lem_1362 (o : CoreArithmeticNs706) (k : OptimalSubvarieties.MatrixLinearNs192.PolynomialRingsNs954) : IsMvpolyPolyAbsExistsPred22 ∧ IsMvpolyPolyAbsIffPred2 :=
  OptimalSubvarieties.PolynomialRingsNs58.pass (core_arithmetic_eq_lem_5050 ⟨⟩) (core_arithmetic_eq_lem_7944 ⟨⟩) (core_arithmetic_eq_lem_9982 ⟨⟩) (core_arithmetic_eq_lem_12406 ⟨⟩) (core_arithmetic_eq_lem_12708 ⟨⟩) core_arithmetic_le_lem_4776 linear_recurrence_iff_lem_14.alg linear_recurrence_iff_lem_14.matrix_linear_eq_zero_lem_420
    (core_arithmetic_eq_lem_14870 o k)

end ArtinGaloisNs298.J
