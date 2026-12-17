module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory

def schemeDef_19 (L : Type) [Field L] : AuxNs6036 L where
  toOver := 𝟙_ _
  grp := inferInstance
  proper := inferInstanceAs (IsProper (𝟙 (Spec (.of L))))
  integral := ⟨fun K _ y Z fst snd h =>
    have : IsIso snd := h.isIso_snd_of_isIso (inferInstanceAs (IsIso (𝟙 (Spec (.of L)))))
    IsIntegral.of_isIso (inv snd)⟩

def schemeAlgHomDef_7 (L R : Type) [Field L] [CommRing R] [Algebra R L] : AuxNs4412 (schemeDef_19 L) R where
  left := Spec (.of R)
  hom := 𝟙 _
  smooth := inferInstance
  separated := inferInstance
  fld_16 := inferInstance
  aux_sym_7162 := Spec.map (CommRingCat.ofHom (algebraMap R L))
  isPullback := IsPullback.id_vert _

theorem aux_sym_7810 : AuxNs112 := fun L R _ _ _ => by
  refine ⟨_, schemeAlgHomDef_7 L R, fun Y Y' y y' j _ h φ hφ => ⟨y, ⟨Category.comp_id _, ?_⟩, fun f hf => ?_⟩,
    inferInstanceAs (IsProper (𝟙 (Spec (.of R))))⟩
  · obtain rfl : φ = y' := (Category.comp_id _).symm.trans hφ
    exact h.w
  · exact (Category.comp_id _).symm.trans hf.1

end aux_sym_5167.aux_sym_6953.AuxNs4886
