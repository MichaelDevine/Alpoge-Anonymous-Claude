import Proofs.Scheme.SchemeNumberFieldValuation

namespace AuxNs4304

open SchemeGaloisNs NumberField CategoryTheory AlgebraicGeometry

def schemeDef_3 {K : AuxStruct297} [NumberField K] (A : AuxNs4256 K) (w : AuxNs5604 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (aux_sym_5398 w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧ GeometricallyConnected G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (schemeRingHomDef_27 (aux_sym_5398 w).subtype)).mapGrp.obj G)

def numberFieldDef_135 : Prop := ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K) (w : AuxNs5604 K), AuxNs6688 A w ↔ schemeDef_3 A w

end AuxNs4304
