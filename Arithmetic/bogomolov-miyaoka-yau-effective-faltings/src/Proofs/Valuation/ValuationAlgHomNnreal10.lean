import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem aux_lem_806 : auxDef_10534 := by
  intro G L Ω F _ _ _ _ _ _ t hB X b
  refine ⟨fun w z h => ?_, fun S V hV i => ?_⟩
  · have hz : X.D z ≠ 0 := by
      obtain ⟨D, hD⟩ := G.aux_sym_5632.aux_sym_4124 Ω F z fun e he => by
        have := (h e).2
        rw [he, sub_self, map_zero] at this
        exact absurd (this ▸ le_max_left _ _) (by simp)
      intro h0
      rw [G.aux_sym_5632.fld_949 Ω F X.D D X.x X.hD] at hD
      simp [h0] at hD
    refine ⟨hz, fun f => ?_⟩
    rw [div_eq_inv_mul]
    exact (G.aux_sym_3533 L Ω F t hB b w z h).2.1 (((X.D z)⁻¹ • X.D).restrictScalars ℤ) (fun c => by simp) (by simp [hz]) f
  · have aux_sym_4326 : ∀ f, V.v i f ≤ 1 → (∀ c, V.red i f ≠ algebraMap L (S.K i) c) → AuxNs4021 b.1 (V.v i) f := by
      intro f hf hn c
      refine ⟨hV.ext i c, ?_⟩
      rcases le_or_gt (b.1 c) 1 with hc | hc
      · obtain ⟨l, hl⟩ := (G.fld_761.mean L Ω t hB).residue b c hc
        have hc' : V.v i (algebraMap Ω F c) ≤ 1 := by rwa [hV.ext]
        rw [max_eq_left hc, hV.aux_iff_lem_2068 (hV.aux_le_lem_7799 hf hc'), hV.aux_eq_lem_5028 hf hc',
          hV.alg_hom_eq_lem_282 (b.alg_hom_le_lem l) hl]
        exact sub_ne_zero.2 (hn l)
      · rw [max_eq_right hc.le, Valuation.map_sub_eq_of_lt_right, hV.ext]
        rw [hV.ext]
        exact hf.trans_lt hc
    have first := aux_sym_4326 _ (hV.frame i).1 fun c h => by
      have := (S.X i).hD
      rw [← (hV.frame i).2, h] at this
      simp at this
    exact ⟨first, (G.aux_sym_3533 L Ω F t hB b _ _ first).1, aux_sym_4326⟩

end aux_sym_5167.AuxNs6291.aux_sym_141
