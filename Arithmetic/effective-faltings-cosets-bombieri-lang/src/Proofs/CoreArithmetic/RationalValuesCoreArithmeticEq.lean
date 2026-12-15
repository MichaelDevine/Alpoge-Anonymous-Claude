import Proofs.ArtinGalois.RationalValuesMvpolyPolyMvpoly
import Proofs.CoreArithmetic.RationalValuesCoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs1572CoreArithmeticEq
import Proofs.ArtinGalois.CoreArithmeticNs144ArtinGalois418
import Proofs.CoreArithmetic.CoreArithmeticNs144DerivEqMvpoly
import Proofs.CombinatoricsGraph.CoreArithmeticNs144CoeffLe42
import Proofs.CombinatoricsGraph.CoreArithmeticNs144LemmasCoeffLt4
import Proofs.MatrixLinear.RationalValuesPolynomialRings1866
import Proofs.CoreArithmetic.RationalValuesProdLe240
import Proofs.ArtinGalois.CurvesArtinGaloisSubmodule
import Proofs.ArtinGalois.CurvesArtinGalois2004
import Proofs.ArtinGalois.CurvesPolynomialRingsEq
import Proofs.MatrixLinear.CurvesLinIndep78
import Proofs.CombinatoricsGraph.Subspace2Kappa41

namespace Arithmetic2.Deduction.RationalValues

theorem core_arithmetic_eq_lem_25658 : MvpolyPolyAbsStruct44 :=
  artin_galois_eq_lem_558 _ (Arithmetic2.CoreArithmeticNs1572.core_arithmetic_eq_lem_25014.2 Arithmetic2.CoreArithmeticNs1572.core_arithmetic_eq_lem_25014.1).2.2

theorem core_arithmetic_eq_lem_24938 : PolynomialRingsStruct156 :=
  core_arithmetic_eq_lem_13832 (Arithmetic2.V.CoreArithmeticNs144.nat_deg_abs_exists_lem_4 Arithmetic2.V.CoreArithmeticNs144.core_arithmetic_eq_lem_23980 Arithmetic2.V.CoreArithmeticNs144.val_eq_lem_372
    Arithmetic2.V.CoreArithmeticNs144.IsNormExistsPred96)

theorem schemes_curves_prop_lem_330 : IsMatrixMatrixEqPred :=
  matrix_linear_eq_lem_9270 core_arithmetic_eq_lem_24938
    (Corollaries.Curves.artin_galois_eq_lem_8852 Corollaries.Curves.artin_galois_eq_lem_1848
      Corollaries.Curves.matrix_linear_eq_lem_88)
    Corollaries.Curves.matrix_linear_eq_lem_88 (Corollaries.Curves.matrix_linear_eq_lem_11852 Corollaries.Curves.matrix_linear_eq_lem_88)

open Arithmetic2.Roth.Subspace2 in
def subspaceConstant : ℕ → ℕ → ℕ → ℕ :=
  kappa40 (kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36)

def sumOfTwoBounds (A : ℕ → ℕ → ℕ → ℕ) : ℕ := A 2 1 0 + A 3 1 0

theorem core_arithmetic_eq_lem_9338 (A : ℕ → ℕ → ℕ → ℕ) : sumOfTwoBounds A = A 2 1 0 + A 3 1 0 := rfl

def termsConst : ℕ := sumOfTwoBounds subspaceConstant

theorem sum_eq_lem_2612 : CoreArithmeticNs2126 termsConst :=
  Eq.mpr (congrArg CoreArithmeticNs2126 (core_arithmetic_eq_lem_9338 subspaceConstant)) (witt_subspace_le_lem_896 subspaceConstant Arithmetic2.Roth.Subspace2.combinatorics_graph_eq_lem_5262)

end Arithmetic2.Deduction.RationalValues
