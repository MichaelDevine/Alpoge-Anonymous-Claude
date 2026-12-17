import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem aux_lem_27264 : auxDef_11362 := by
  intro G hG
  constructor
  · intro L Ω F _ _ _ _ _ _ t hB X b S M hM i
    have hV := hM.toAuxStruct159
    obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
    obtain ⟨hz, le⟩ := h1 _ _ (h2 S _ hV i).1
    choose up aux_sym_10764 h_step_23599 using hV.fld_1338 i
    have key : ∀ f, M.v i f ≤ 1 → M.red i (X.D (up (M.red i f)) / X.D (M.z i)) = M.red i (X.D f / X.D (M.z i)) :=
      fun f hf => by
        rw [hV.aux_iff_lem_1135 ((le _).trans (aux_sym_10764 _)) ((le _).trans hf), ← sub_div, ← map_sub]
        exact (le _).trans_lt ((hV.aux_iff_lem_1135 (aux_sym_10764 _) hf).1 (h_step_23599 _))
    have int : ∀ y, M.v i (X.D (up y) / X.D (M.z i)) ≤ 1 := fun y => (le _).trans (aux_sym_10764 y)
    let δ : Derivation L (S.K i) (S.K i) := Derivation.mk'
      { toFun := fun y => M.red i (X.D (up y) / X.D (M.z i))
        map_add' := fun y y' => by
          have := key _ (hV.aux_le_lem_9934 (aux_sym_10764 y) (aux_sym_10764 y'))
          rwa [hV.aux_sym_3771 _ _ _ (aux_sym_10764 y) (aux_sym_10764 y'), h_step_23599, h_step_23599, map_add, add_div,
            hV.aux_sym_3771 _ _ _ (int y) (int y')] at this
        map_smul' := fun c y => by
          have := key (algebraMap L Ω c • up y) (by rw [hV.aux_eq_lem_1998]; exact mul_le_one' (b.alg_hom_le_lem c) (aux_sym_10764 y))
          rwa [hV.alg_hom_eq_lem_362 (b.alg_hom_le_lem c) (aux_sym_10764 y), h_step_23599, Derivation.map_smul, smul_div_assoc,
            hV.alg_hom_eq_lem_362 (b.alg_hom_le_lem c) (int y), ← Algebra.smul_def, ← Algebra.smul_def] at this }
      fun y y' => by
        have := key _ (hV.aux_le_lem_6363 (aux_sym_10764 y) (aux_sym_10764 y'))
        rwa [hV.aux_sym_6601 _ _ _ (aux_sym_10764 y) (aux_sym_10764 y'), h_step_23599, h_step_23599, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div,
          mul_div_assoc, mul_div_assoc, hV.aux_sym_3771 _ _ _ (hV.aux_le_lem_6363 (aux_sym_10764 y) (int y')) (hV.aux_le_lem_6363 (aux_sym_10764 y') (int y)),
          hV.aux_sym_6601 _ _ _ (aux_sym_10764 y) (int y'), hV.aux_sym_6601 _ _ _ (aux_sym_10764 y') (int y), h_step_23599, h_step_23599] at this
    have hx : δ (S.X i).x = 1 := by
      have := key _ (hV.frame i).1
      rwa [(hV.frame i).2, div_self hz, hV.aux_lem_22769] at this
    have e := G.aux_sym_5632.fld_949 L _ (S.X i).D δ _ (S.X i).hD
    rw [hx, one_smul] at e
    intro f hf
    rw [← e, AuxStruct121.aux_sym_8801, zpow_one]
    exact (key f hf).symm
  · intro L Ω F _ _ _ _ _ _ t hB X b S M hM i
    obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
    obtain ⟨g, -, aux_sym_4326⟩ := h2 S _ hM.toAuxStruct159 i
    refine ⟨fun f hf hn => ⟨aux_sym_4326 f hf hn, ?_⟩, g, (h1 _ _ g).1⟩
    have le : ∀ z f, AuxNs4021 b.1 (M.v i) z → M.v i f ≤ 1 → M.v i (X.D f) ≤ M.v i (X.D z) := fun z f hz hf => by
      have := ((h1 _ _ hz).2 f).trans hf
      rwa [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using (h1 _ _ hz).1)] at this
    exact le_antisymm (le _ _ g hf) (le _ _ (aux_sym_4326 f hf hn) g.aux_eq_lem_16600.le)

end aux_sym_5167.AuxNs6291.aux_sym_141
