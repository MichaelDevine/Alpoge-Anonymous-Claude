import Mathlib

universe u

open AlgebraicGeometry

namespace SchemesCurvesNs936

theorem schemes_curves_prop_lem_1214 (k : Type u) [Field k] (n : Type u) [Finite n] :
    JacobsonSpace (AffineSpace n (Spec (CommRingCat.of k))) :=
  JacobsonSpace.of_isClosedEmbedding
    (Scheme.homeoOfIso (AffineSpace.SpecIso n (CommRingCat.of k))).isClosedEmbedding

instance h_step_hyp_55552 (k : Type u) [Field k] (n : Type u) [Finite n] :
    JacobsonSpace (AffineSpace n (Spec (CommRingCat.of k))) :=
  schemes_curves_prop_lem_1214 k n

end SchemesCurvesNs936
