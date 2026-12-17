module
public import Proofs.Scheme.SchemeKaehlerMvpoly

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def mvpolyLocalizationRingHomDef_3 :
    HomogeneousLocalization.Away aux_sym_8591 (X 0 : MvPolynomial (Fin 2) ℚ) →+* ℚ :=
  (IsLocalization.Away.lift (X 0 : MvPolynomial (Fin 2) ℚ)
      (g := MvPolynomial.eval (Pi.single 0 1)) (by simp)).comp
    (algebraMap _ (Localization.Away (X 0 : MvPolynomial (Fin 2) ℚ)))

private noncomputable def schemeDef_86 : Spec (CommRingCat.of ℚ) ⟶ aux_sym_3157 :=
  Spec.map (CommRingCat.ofHom mvpolyLocalizationRingHomDef_3) ≫
    Proj.awayι aux_sym_8591 (X 0) (aux_sym_3373 0) one_pos

theorem aux_lem_6895 : schemeRingHomDef_5 := by
  set p := Scheme.SpecToEquivOfField ℚ aux_sym_3157 schemeDef_86
  let s : ℚ →+* aux_sym_3157.residueField p.1 :=
    (aux_sym_3157.residue p.1).hom.comp ((aux_sym_3157.presheaf.germ ⊤ p.1 trivial).hom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ schemeAlgHomDef_15.appTop).hom)
  have hs : ∀ c, p.2.hom (s c) = c := fun c => by
    rw [← RingHom.comp_apply, Subsingleton.elim (p.2.hom.comp s) (RingHom.id ℚ)]
    rfl
  exact ⟨p.1, RingEquiv.ofBijective p.2.hom ⟨p.2.hom.injective, fun c => ⟨s c, hs c⟩⟩, hs⟩

end aux_sym_5167.V.aux_sym_956
