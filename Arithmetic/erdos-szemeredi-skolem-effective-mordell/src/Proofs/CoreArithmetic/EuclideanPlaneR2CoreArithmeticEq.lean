import Proofs.ArtinGalois.EuclideanPlaneR2ArtinGaloisEq
import Proofs.CoreArithmetic.SchemesCurvesNs36MatrixLinearExists

namespace SchemesCurvesNs36.EuclideanPlaneR2

open NumberField ArtinGaloisNs790
variable {K : AlgClosureLoc10} [NumberField K] {w : ArtinGaloisNs2550 K}

theorem core_arithmetic_eq_lem_6888 (E : CoreArithmeticNs40 w) {N : ℕ} (hw : ¬ CoreArithmeticNs1746 w N) {g : CoreArithmeticNs92 K} (hg : E.ArtinGaloisNs1728 g) {z : AlgebraicNumbers}
    (hz : z ^ N = 1) : g.1 z = z := by
  simpa using artin_galois_eq_lem_2200 E hw hg hz

end SchemesCurvesNs36.EuclideanPlaneR2
