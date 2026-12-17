import Proofs.Scheme.MeasureIntegralScheme3

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace AuxNs1413

lemma of_ring_hom_lem_189 {E S : Type} [Field E] [CommRing S] [Nontrivial S] (f : E →+* S) :
    IsLocalHom f := by
  refine ⟨fun a ha => ?_⟩
  by_cases h : a = 0
  · subst h
    simp at ha
  · exact (Ne.isUnit h)

end AuxNs1413

theorem AuxNs1413 : schemeRingHomDef_14 := by
  intro X _ E _ i P hP
  have hi : IsLocalHom i := AuxNs1413.of_ring_hom_lem_189 i
  set φ := Scheme.stalkClosedPointTo P
  have hloc : IsLocalHom (φ ≫ CommRingCat.ofHom i).hom := by
    rw [CommRingCat.hom_comp]
    exact RingHom.isLocalHom_comp _ _
  have e1 : Spec.map (CommRingCat.ofHom i) ≫ P =
      (SpecToEquivOfLocalRing X (CommRingCat.of X.functionField)).symm
        ⟨P (IsLocalRing.closedPoint _), φ ≫ CommRingCat.ofHom i, hloc⟩ := by
    rw [SpecToEquivOfLocalRing_symm_apply, Spec.map_comp, Category.assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have e2 : X.fromSpecStalk (genericPoint X) =
      (SpecToEquivOfLocalRing X (CommRingCat.of X.functionField)).symm
        ⟨genericPoint X, 𝟙 _, by change IsLocalHom (RingHom.id _); infer_instance⟩ := by
    rw [SpecToEquivOfLocalRing_symm_apply]
    simp only [Spec.map_id]
    exact (Category.id_comp _).symm
  rw [e1, e2] at hP
  obtain ⟨h, hφ⟩ := SpecToEquivOfLocalRing_eq_iff.mp
    ((SpecToEquivOfLocalRing X (CommRingCat.of X.functionField)).symm.injective hP)
  have key : (X.presheaf.stalkCongr (.of_eq h)).inv ≫ φ ≫ CommRingCat.ofHom i = 𝟙 _ := by
    rw [Iso.inv_comp_eq]
    exact hφ
  intro z
  refine ⟨φ ((X.presheaf.stalkCongr (.of_eq h)).inv z), ?_⟩
  have := congrArg (fun f => f.hom z) key
  simpa using this

end aux_sym_5167.aux_sym_6953.aux_sym_8254
