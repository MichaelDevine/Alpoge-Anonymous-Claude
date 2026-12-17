import Proofs.General.AuxLemmas705
import Proofs.NumberField.NumberFieldFinrank10
import Proofs.General.AuxLemmas689
import Proofs.General.AuxLemmas949

namespace aux_sym_5167.AuxNs2369

theorem discsOfWeil : auxDef_5629 := AuxNs99.aux_lem_1609 AuxNs99.aux_lem_27097

theorem aux_lem_3872 : auxDef_4946 := aux_lem_21136 weilOfDiscs discsOfWeil

theorem discHeight_isGLB (F : Type) [Field F] [NumberField F] (P : Pair F) (hyp : 2 < 2 * P.C.aux_sym_2928 + P.aux_sym_327) :
    IsGLB {h | P.numberFieldPolyFinrankDef_55 h} (auxDef_2278 F P) := by
  obtain ⟨N, Φ, hΦ⟩ := aux_lem_277 _ _ hyp
  obtain ⟨i, w, hw⟩ := hΦ F P rfl rfl
  obtain ⟨c, hc⟩ := weilOfDiscs _ _ hyp (Φ i).toAuxStruct323 _ _ _ _ _ (Φ i).aux_sym_7363 (Φ i).pos (Φ i).presentation
  obtain ⟨c', hc'⟩ := discsOfWeil _ _ hyp (Φ i).toAuxStruct323 _ _ _ _ _ (Φ i).aux_sym_7363 (Φ i).pos (Φ i).presentation
  exact isGLB_csInf ⟨_, hc' F P w rfl hw⟩ ⟨w - c, fun h hh => sub_le_iff_le_add.2 (hc F P w rfl hw h hh)⟩

end aux_sym_5167.AuxNs2369
