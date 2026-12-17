import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleLe
import Proofs.IntermediateField.IntermediateFieldLogNnrealEq

noncomputable section

namespace aux_sym_5167.AuxNs727.AuxNs266

open AuxNs6291 IntermediateField Module Set
open scoped NNReal Classical

theorem aux_lem_14745 : auxDef_2088 := by
  rintro ad F M _ _ _ _ ⟨L, Ω, _, _, _, t, i, hb, hi, rfl⟩
  have hM := ad.mean L Ω t hb
  have hs := fun A : Finset M => (AuxNs5216.IntermediateFieldLogNs.aux_decl_326 hM i A).1
  refine ⟨fun A B S h => ?_, fun A B ⟨f, aux_sym_1305, hf⟩ => ?_⟩
  · refine Eq.trans (congrArg aux_sym_181 (funext fun b => ?_)) (hM.fld_1035.add _ _ (hs A) (hs B))
    exact congrFun h (b.1.comap i)
  · have h0 := (map_ne_zero i).2 aux_sym_1305
    obtain ⟨h1, h2⟩ := hM.product _ h0
    refine (hM.fld_1035.mono hM.both (hs A) (hM.map₂ (· + ·) _ _ (by simp) (hs B) h1) fun b => ?_).trans
      ((hM.fld_1035.add _ _ (hs B) h1).trans (by rw [h2, add_zero, ht])).le
    have h3 := hf (b.1.comap i) fun c hc => by
      obtain ⟨l, hl⟩ := hi c
      rw [Valuation.comap_apply, hl]
      exact b.2.1 l fun e => hc (by simpa [e] using hl)
    have h4 : Real.log (b.1 (i f)) ≤ aux_decl_224 id B (b.1.comap i) - aux_decl_224 id A (b.1.comap i) :=
      (Real.log_le_iff_le_exp (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 h0)))).2 h3
    change aux_decl_224 id A (b.1.comap i) ≤ aux_decl_224 id B (b.1.comap i) + -Real.log (b.1 (i f))
    linarith

end aux_sym_5167.AuxNs727.AuxNs266
