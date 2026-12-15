import Proofs.SchemesCurves.CoreArithmeticNs2522LocalRing

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField CategoryTheory AlgebraicGeometry

def IsSchemesCurvesExistsPred4 {K : AlgClosureLoc10} [NumberField K] (A : SchemesCurvesNs602 K) (w : ArtinGaloisNs2550 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (localRing w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧ GeometricallyConnected G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specMap (localRing w).subtype)).mapGrp.obj G)

def IsSchemesCurvesIffPred26 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (w : ArtinGaloisNs2550 K), ArtinGaloisNs3078 A w ↔ IsSchemesCurvesExistsPred4 A w

end CoreArithmeticNs2522
