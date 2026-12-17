import Proofs.MvPolynomial.MvpolyRingHomAlgHomDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom12
import Proofs.MvPolynomial.MvpolyPolyFinrank11
import Proofs.Scheme.SchemeRingHomEq

namespace AuxNs372.aux_sym_6736

open AuxNs1944 CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : AuxStruct297} {A : AuxNs4256 K} {B : AuxNs4256 F}

noncomputable abbrev aux_sym_2528 (A : AuxNs4256 K) : Scheme.{0} :=
  pullback A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_4014))

instance : IsIntegral (aux_sym_2528 A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def auxDef_44 (x : spec a ⟶ A.X) : aux_sym_3628 A a := Additive.ofMul x

theorem aux_sym_5118 (K : AuxStruct297) : (RingHom.id aux_sym_4014).comp (algebraMap K aux_sym_4014) = algebraMap K aux_sym_4014 := rfl

noncomputable def aux_decl_349 (e : aux_sym_4014 →+* Ω) (ha : e.comp (algebraMap K aux_sym_4014) = a) (P : aux_sym_3628 A a) :
    Spec (.of Ω) ⟶ aux_sym_2528 A :=
  pullback.lift P.aux_decl_92 (schemeRingHomDef_27 e) (by rw [AuxNs335.eq_of_ring_hom_lem_393, AuxNs335.aux_eq_lem_7905, ha])

@[reassoc] theorem eq_of_ring_hom_alg_hom_lem_6 (e : aux_sym_4014 →+* Ω) (ha : e.comp (algebraMap K aux_sym_4014) = a) (P : aux_sym_3628 A a) :
    aux_decl_349 e ha P ≫ pullback.fst _ _ = P.aux_decl_92 := pullback.lift_fst _ _ _

@[reassoc] theorem eq_of_ring_hom_alg_hom_lem_17 (e : aux_sym_4014 →+* Ω) (ha : e.comp (algebraMap K aux_sym_4014) = a) (P : aux_sym_3628 A a) :
    aux_decl_349 e ha P ≫ pullback.snd _ _ = schemeRingHomDef_27 e := pullback.lift_snd _ _ _

theorem aux_eq_lem_3547 (R : Type) [CommRing R] : schemeRingHomDef_27 (RingHom.id R) = 𝟙 _ := by simp [schemeRingHomDef_27]

variable {φ φ' : AuxStruct92 A →+ AuxStruct92 B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of aux_sym_4014))

noncomputable def aux_sym_7916 {e : aux_sym_4014 →+* Ω} (ha : e.comp (algebraMap K aux_sym_4014) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = schemeRingHomDef_27 e) :
    spec a ⟶ Over.mk (t ≫ schemeRingHomDef_27 (algebraMap K aux_sym_4014)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = schemeRingHomDef_27 a
    rw [reassoc_of% hs, AuxNs335.aux_eq_lem_7905, ha])

end Add

end AuxNs372.aux_sym_6736
