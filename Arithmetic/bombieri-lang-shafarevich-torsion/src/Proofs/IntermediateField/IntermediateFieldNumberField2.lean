import Proofs.IntermediateField.IntermediateFieldNumberFieldIff
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank6
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankIff

namespace AuxNs3857

open NumberField IntermediateField SchemeGaloisNs AuxNs4304

theorem aux_lem_25769 {L b} (h : numberFieldFinrankListDef_4 L b) : numberFieldFinrankListDef_2 L b := by
  intro α _ δ d o
  have e {x} {A : AuxNs6036 ℚ⟮α⟯} : AuxNs5676 x A ↔ AuxNs4304.AuxNs5676 x A.auxDef_13534 :=
    and_congr_right' (and_congr_right' aux_iff_lem_1882)
  obtain ⟨p, q⟩ := h α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨auxDef_12814 A, aux_iff_lem_1946.2 k.1, e.2 k.2⟩,
    fun _ good => (q _ (aux_iff_lem_1946.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem aux_lem_5899 : computableDef_76 := ⟨AuxNs4304.aux_lem_5899.1, fun c =>
  (AuxNs4304.aux_lem_5899.2 c).imp (fun k G b => (k G b).imp fun _ h => ⟨h.1, aux_lem_25769 h.2⟩)
    fun k G => (k G).imp fun _ h => ⟨h.1, fun b => aux_lem_25769 (h.2 b)⟩⟩

end AuxNs3857
