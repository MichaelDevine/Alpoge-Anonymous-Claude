import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs5674

open CategoryTheory AlgebraicGeometry

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

lemma gen (e : X ≅ Y) : e.hom (genericPoint X) = genericPoint Y :=
  genericPoint_eq_of_isOpenImmersion e.hom

def auxDef_2257 (e : X ≅ Y) : Y.functionField ⟶ X.functionField :=
  Y.presheaf.stalkSpecializes (specializes_of_eq (gen e)) ≫ e.hom.stalkMap (genericPoint X)

instance (e : X ≅ Y) : IsIso (auxDef_2257 e) := by
  have : IsIso (Y.presheaf.stalkSpecializes (specializes_of_eq (gen e))) :=
    (Y.presheaf.stalkCongr (Inseparable.of_eq (gen e)).symm).isIso_hom
  unfold auxDef_2257
  infer_instance

lemma aux_mem_lem_459 (e : X ≅ Y) (U : Y.Opens) (hU : genericPoint Y ∈ U) :
    Y.presheaf.germ U _ hU ≫ auxDef_2257 e =
      e.hom.app U ≫ X.presheaf.germ (e.hom ⁻¹ᵁ U) (genericPoint X)
        (by show e.hom (genericPoint X) ∈ U; rw [gen e]; exact hU) := by
  rw [auxDef_2257, TopCat.Presheaf.germ_stalkSpecializes_assoc]
  exact Scheme.Hom.germ_stalkMap e.hom U (genericPoint X) _

instance aux_sym_4199 : IsDominant (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨Dense.mono ?_ (dense_iff_closure_eq.mpr (isGenericPoint_def.1 (genericPoint_spec X)))⟩
  rintro _ rfl
  rw [Scheme.range_fromSpecStalk]
  exact specializes_rfl

end AuxNs5674

theorem AuxNs5674 : auxDef_3131 := by
  open CategoryTheory AlgebraicGeometry in
  intro aux_sym_9549 F _ C C'
  constructor
  · rintro ⟨e, he⟩
    let i := CategoryTheory.asIso (AuxNs5674.auxDef_2257 e)
    have hc : ∀ r : F, i.hom (algebraMap F C'.field r) = algebraMap F C.field r := by
      intro r
      show (i.hom).hom ((aux_sym_391 C'.hom) r) = aux_sym_391 C.hom r
      have key := AuxNs5674.aux_mem_lem_459 e ⊤ trivial
      have h2 : (Scheme.ΓSpecIso (.of F)).inv ≫ C'.hom.appTop ≫
          C'.X.presheaf.germ ⊤ (genericPoint C'.X) trivial ≫ AuxNs5674.auxDef_2257 e =
          (Scheme.ΓSpecIso (.of F)).inv ≫ (e.hom ≫ C'.hom).appTop ≫
            C.X.presheaf.germ ⊤ (genericPoint C.X) trivial := by
        rw [key, Scheme.Hom.comp_appTop, Category.assoc]
        rfl
      rw [← he]
      exact congrArg (fun φ => CommRingCat.Hom.hom φ r) h2
    exact ⟨(AlgEquiv.ofRingEquiv (f := i.commRingCatIsoToRingEquiv) hc).symm⟩
  · rintro ⟨σ⟩
    obtain ⟨f, hf, hf'⟩ := aux_sym_9549 F C C' σ.symm.toAlgHom
    obtain ⟨g, hg, hg'⟩ := aux_sym_9549 F C' C σ.toAlgHom
    have hfg : f ≫ g = 𝟙 _ := by
      refine AlgebraicGeometry.ext_of_isDominant_of_isSeparated C.hom
        (by rw [Category.assoc, hg, hf, Category.id_comp]) (C.X.fromSpecStalk (genericPoint C.X)) ?_
      rw [reassoc_of% hf', hg', ← AlgebraicGeometry.Spec.map_comp_assoc, Category.comp_id]
      convert Category.id_comp _
      rw [← AlgebraicGeometry.Spec.map_id]
      congr 1
      ext x
      exact σ.symm_apply_apply x
    have hgf : g ≫ f = 𝟙 _ := by
      refine AlgebraicGeometry.ext_of_isDominant_of_isSeparated C'.hom
        (by rw [Category.assoc, hf, hg, Category.id_comp])
        (C'.X.fromSpecStalk (genericPoint C'.X)) ?_
      rw [reassoc_of% hg', hf', ← AlgebraicGeometry.Spec.map_comp_assoc, Category.comp_id]
      convert Category.id_comp _
      rw [← AlgebraicGeometry.Spec.map_id]
      congr 1
      ext x
      exact σ.apply_symm_apply x
    exact ⟨⟨f, g, hfg, hgf⟩, hf⟩

end aux_sym_5167.AuxNs2369
