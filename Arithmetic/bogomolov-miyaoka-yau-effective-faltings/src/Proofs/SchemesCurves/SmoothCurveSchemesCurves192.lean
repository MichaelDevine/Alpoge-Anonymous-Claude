import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace SchemesCurvesNs944
open CategoryTheory AlgebraicGeometry

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] [IsIntegral X] [IsIntegral Y]

def schemesCurvesDef_192 : Y.functionField ≅ X.functionField :=
  (Y.presheaf.stalkCongr (.of_eq (genericPoint_eq_of_isOpenImmersion f))).symm ≪≫
    asIso (f.stalkMap (genericPoint X))

theorem schemes_curves_eq_lem_596 (y : X) :
    Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes trivial) ≫ (schemesCurvesDef_192 f).hom =
      f.stalkMap y ≫ X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) := by
  rw [← Scheme.Hom.stalkSpecializes_stalkMap]
  simp only [schemesCurvesDef_192, Iso.trans_hom, Iso.symm_hom, TopCat.Presheaf.stalkCongr_inv, asIso_hom]
  exact TopCat.Presheaf.stalkSpecializes_comp_assoc ..

theorem schemes_curves_eq_lem_2292 (y : X) (s : Y.presheaf.stalk (f y)) :
    (schemesCurvesDef_192 f).hom (algebraMap (Y.presheaf.stalk (f y)) Y.functionField s) =
      algebraMap (X.presheaf.stalk y) X.functionField (f.stalkMap y s) :=
  DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp (schemes_curves_eq_lem_596 f y)) s

theorem schemes_curves_eq_lem_2832 :
    Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫ (schemesCurvesDef_192 f).hom =
      f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial := by
  simp only [schemesCurvesDef_192, Iso.trans_hom, Iso.symm_hom, TopCat.Presheaf.stalkCongr_inv, asIso_hom]
  erw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
  rfl

end SchemesCurvesNs944

theorem SchemesCurvesNs944 : IsCoreArithmeticEqPred1844 := by
  intro hb F _ C O _ 𝒳 t i hs hp
  obtain ⟨hi, hX, -⟩ := hb.val_fld_3126 F C O 𝒳 t i hs hp
  have := hX
  have := hi
  refine ⟨hX, (SchemesCurvesNs944.schemesCurvesDef_192 i).commRingCatIsoToRingEquiv, ?_, ?_⟩
  · intro a
    have h1 := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp (SchemesCurvesNs944.schemes_curves_eq_lem_2832 i))
      (t.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of O)).inv a))
    have e1 := DFunLike.congr_fun
      (CommRingCat.hom_ext_iff.mp (congrArg AlgebraicGeometry.Scheme.Hom.appTop hp.w))
      ((AlgebraicGeometry.Scheme.ΓSpecIso (.of O)).inv a)
    have e2 := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
      (AlgebraicGeometry.Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom O.subtype))) a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.hom_ofHom] at h1 e1 e2
    have h2 : i.appTop (t.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of O)).inv a)) =
        C.hom.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv (a : F)) := by
      exact e1.trans
        (congrArg (fun z => (AlgebraicGeometry.Scheme.Hom.appTop C.hom).hom z) e2.symm)
    show (SchemesCurvesNs944.schemesCurvesDef_192 i).hom (constants_2 t a) = constants_2 C.hom (a : F)
    simp only [constants_2, CommRingCat.hom_comp, RingHom.comp_apply]
    rw [h1, h2]
  · intro y
    ext g
    simp only [localRing, Set.mem_image, SetLike.mem_coe, RingHom.mem_range]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨i.stalkMap y s, (SchemesCurvesNs944.schemes_curves_eq_lem_2292 i y s).symm⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨s', rfl⟩ :=
        (CategoryTheory.asIso (i.stalkMap y)).commRingCatIsoToRingEquiv.surjective s
      exact ⟨_, ⟨s', rfl⟩, SchemesCurvesNs944.schemes_curves_eq_lem_2292 i y s'⟩

end Arithmetic2.SmoothCurve
