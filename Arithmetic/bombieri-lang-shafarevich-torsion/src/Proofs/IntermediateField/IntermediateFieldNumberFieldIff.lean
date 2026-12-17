import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank8
import Proofs.NumberField.NumberFieldMatrixFinrank19
import Proofs.IntermediateField.IntermediateFieldNumberFieldRingHomIff

namespace AuxNs3857

open NumberField IntermediateField SchemeGaloisNs AuxNs4304

theorem aux_iff_lem_1946 {K : aux_decl_563} [NumberField K] {A : AuxNs6036 K} {b : ℕ} {δ : 𝓞 K} :
    A.aux_decl_507 b δ ↔ AuxNs4304.aux_decl_507 b (δ : K) A.auxDef_13534 :=
  and_congr_right' (forall_congr' fun w => ⟨fun h E u => aux_iff_lem_128.1 (h ((norm_iff_lem_2 E δ).1 u)), fun h u =>
    (AuxNs372.aux_nonempty_lem_14 w).elim fun E => aux_iff_lem_128.2 (h ⟨E.p, E.e, E.above⟩ ((norm_iff_lem_2 _ δ).2 u))⟩)

theorem aux_lem_8982 {L b} (h : numberFieldFinrankListDef_3 L b) : numberFieldFinrankListDef L b := by
  intro α _ δ d o
  have e {x} {A : AuxNs6036 ℚ⟮α⟯} : AuxNs5676 x A ↔ AuxNs4304.AuxNs5676 x A.auxDef_13534 :=
    and_congr_right' (and_congr_right' aux_iff_lem_1882)
  have c : (((2 * δ : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : aux_sym_335) = 2 * ((δ : ℚ⟮α⟯) : aux_sym_335) := rfl
  obtain ⟨p, q⟩ := h α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)
  rw [← c] at p q
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨auxDef_12814 A, aux_iff_lem_1946.2 k.1, e.2 k.2⟩,
    fun _ good => (q _ (aux_iff_lem_1946.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem aux_lem_7879 : computableDef_128 := fun c => (AuxNs4304.aux_lem_7879 c).imp
  (fun k G b => (k G b).imp fun _ h => ⟨h.1, aux_lem_8982 h.2⟩)
  fun k G => (k G).imp fun _ h => ⟨h.1, fun b => aux_lem_8982 (h.2 b)⟩

end AuxNs3857
