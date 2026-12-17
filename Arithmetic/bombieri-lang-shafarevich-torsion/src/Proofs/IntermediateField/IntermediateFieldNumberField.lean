import Proofs.Computability.ComputableList4
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank2
import Proofs.IntermediateField.IntermediateFieldNumberField2

namespace AuxNs3857

open CategoryTheory NumberField IntermediateField SchemeGaloisNs AuxNs4304

theorem aux_lem_1395 {K : aux_decl_563} {A B : AuxNs6036 K} (f : A.toGrp ≅ B.toGrp) :
    AuxNs6453 A.auxDef_13534 B.auxDef_13534 :=
  ⟨(Grp.forget _).mapIso f, AddMonoidHom.mk' (fun P => Additive.ofMul (P.hom ≫ f.hom.hom.hom))
    (fun P Q => MonObj.mul_comp P.hom Q.hom f.hom.hom.hom), fun _ => rfl⟩

theorem aux_lem_31901 {L b} (h : numberFieldFinrankListDef_5 L b) : finrankListDef L b := by
  refine ⟨aux_lem_25769 h.1, fun α _ δ d o => ?_⟩
  have e {x} {A : AuxNs6036 ℚ⟮α⟯} : AuxNs5676 x A ↔ AuxNs4304.AuxNs5676 x A.auxDef_13534 :=
    and_congr_right' (and_congr_right' aux_iff_lem_1882)
  exact (h.2 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)).imp fun k A B p q =>
      ⟨fun f => k _ _ (e.1 p) (e.1 q) (aux_lem_1395 f)⟩

theorem aux_lem_19989 (h : AuxNs4304.computableDef_166) : computableDef_166 := fun c => (h c).imp
  (fun k G b => (k G b).imp fun _ h => ⟨h.1, aux_lem_31901 h.2⟩)
  fun k G => (k G).imp fun _ h => ⟨h.1, fun b => aux_lem_31901 (h.2 b)⟩

end AuxNs3857
