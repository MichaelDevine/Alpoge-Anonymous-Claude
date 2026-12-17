import Proofs.General.AuxModule4
import Proofs.Scheme.SchemeNumberFieldRingHom2
import Proofs.Scheme.SchemeRingHomSubgroupDefs

namespace AuxNs372

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain AuxNs1944
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

end Points

variable {K F : AuxStruct297}

def AuxNs6412 {A : AuxNs4256 K} {B : AuxNs4256 F} (φ : AuxStruct92 A →+ AuxStruct92 B) : Prop :=
  ∃ f : pullback A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_4014)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ schemeRingHomDef_27 (algebraMap F aux_sym_4014) ∧
    ∀ (P : AuxStruct92 A) (s : Spec (.of aux_sym_4014) ⟶ pullback A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_4014))),
      s ≫ pullback.fst _ _ = P.aux_decl_92 → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).aux_decl_92 = s ≫ f

structure AuxStruct189 {A B : AuxNs4256 K} (φ : AuxStruct92 A →+ AuxStruct92 B) : Prop where
  alg : AuxNs6412 φ
  smul : ∀ (g : AuxNs181 K) P, φ (g • P) = g • φ P

attribute [instance] AuxNs79.prime

variable [NumberField K]
end AuxNs372
