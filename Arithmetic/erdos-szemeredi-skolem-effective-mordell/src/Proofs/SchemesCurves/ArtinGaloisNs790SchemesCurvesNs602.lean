import Proofs.ArtinGalois.ArtinGaloisNs790JacobianConvexMeasureCone

namespace ArtinGaloisNs790

open CategoryTheory AlgebraicGeometry MonObj

structure SchemesCurvesNs602 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] SchemesCurvesNs602.grp SchemesCurvesNs602.proper SchemesCurvesNs602.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : SchemesCurvesNs602 F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev SchemesCurvesNs602.PolynomialRingsNs1702 (A : SchemesCurvesNs602 F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

def ConvexMeasureNs1152 {A : SchemesCurvesNs602 F} {i : F →+* Ω} (ψ : RingAut Ω) (P Q : A.PolynomialRingsNs1702 i) : Prop :=
  Spec.map (CommRingCat.ofHom (ψ : Ω →+* Ω)) ≫ P.left = Q.left

end

noncomputable def tensor_liouville_le_lem_2 {k M : AlgClosureLoc10} (h : k ≤ M) : CoreArithmeticNs92 M →* CoreArithmeticNs92 k :=
  Subgroup.inclusion fun _ hg z hz => hg z (h hz)

end ArtinGaloisNs790
