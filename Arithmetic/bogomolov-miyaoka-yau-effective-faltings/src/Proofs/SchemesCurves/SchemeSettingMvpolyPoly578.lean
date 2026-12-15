module
public import Proofs.SchemesCurves.SchemeSettingMvpolyPolySubmodule

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def mvpolyPolyDef_578 :
    HomogeneousLocalization.Away mvpolyPolySubmoduleDef_20 (X 0 : MvPolynomial (Fin 2) ℚ) →+* ℚ :=
  (IsLocalization.Away.lift (X 0 : MvPolynomial (Fin 2) ℚ)
      (g := MvPolynomial.eval (Pi.single 0 1)) (by simp)).comp
    (algebraMap _ (Localization.Away (X 0 : MvPolynomial (Fin 2) ℚ)))

private noncomputable def schemesCurvesDef_294 : Spec (CommRingCat.of ℚ) ⟶ mvpolyPolySchemeDef_2 :=
  Spec.map (CommRingCat.ofHom mvpolyPolyDef_578) ≫
    Proj.awayι mvpolyPolySubmoduleDef_20 (X 0) (mvpoly_poly_mem_lem_104 0) one_pos

theorem schemes_curves_eq_lem_832 : IsSchemeExistsPred := by
  set p := Scheme.SpecToEquivOfField ℚ mvpolyPolySchemeDef_2 schemesCurvesDef_294
  let s : ℚ →+* mvpolyPolySchemeDef_2.residueField p.1 :=
    (mvpolyPolySchemeDef_2.residue p.1).hom.comp ((mvpolyPolySchemeDef_2.presheaf.germ ⊤ p.1 trivial).hom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ schemesCurvesDef_668.appTop).hom)
  have hs : ∀ c, p.2.hom (s c) = c := fun c => by
    rw [← RingHom.comp_apply, Subsingleton.elim (p.2.hom.comp s) (RingHom.id ℚ)]
    rfl
  exact ⟨p.1, RingEquiv.ofBijective p.2.hom ⟨p.2.hom.injective, fun c => ⟨s c, hs c⟩⟩, hs⟩

end Arithmetic2.V.SchemeSetting
