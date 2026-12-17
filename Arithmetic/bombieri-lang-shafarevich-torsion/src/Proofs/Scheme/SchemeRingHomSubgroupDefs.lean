import Proofs.IntermediateField.IntermediateFieldRingHomSubgroup

namespace AuxNs1944

open CategoryTheory AlgebraicGeometry MonObj

structure AuxNs4256 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] AuxNs4256.grp AuxNs4256.proper AuxNs4256.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : AuxNs4256 F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev AuxNs4256.aux_sym_7939 (A : AuxNs4256 F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

def AuxNs3684 {A : AuxNs4256 F} {i : F →+* Ω} (ψ : RingAut Ω) (P Q : A.aux_sym_7939 i) : Prop :=
  Spec.map (CommRingCat.ofHom (ψ : Ω →+* Ω)) ≫ P.left = Q.left

end

noncomputable def aux_sym_81 {k M : AuxStruct297} (h : k ≤ M) : AuxNs181 M →* AuxNs181 k :=
  Subgroup.inclusion fun _ hg z hz => hg z (h hz)

end AuxNs1944
