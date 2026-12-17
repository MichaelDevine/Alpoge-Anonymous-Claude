import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem aux_lem_7233 : auxDef_7710 := by
  intro G h_step_2677 h_step_46992 h_step_8071 hU L Ω F _ _ _ _ _ _ t hB X b S M hM β a ha
  have hC := G.aux_sym_5632
  have hR := G.fld_761.mean L Ω t hB
  have hV := hM.toAuxStruct159
  have g1 := fun i => ((h_step_2677 L Ω F t hB X b).2 S M.toAuxStruct285 hV i).2.1
  have h_step_27447 := (h_step_46992 L Ω F t hB X b S M hM β).2.2.1
  obtain ⟨aux_sym_7200, aux_sym_5657, h_step_5733⟩ := h_step_8071 L Ω F t hB X b S M hM β
  obtain ⟨m, m1, aux_sym_1112⟩ := h_step_5733 a ha
  have p0 : m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ξ hξ => zpow_ne_zero _ fun h => by simpa [h] using (aux_sym_7200 ξ (m1 ξ hξ)).1
  generalize hp : m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = p at aux_sym_1112 p0
  have x0 : M.par β ≠ 0 := fun h => by simp [h] at h_step_27447
  have aux_sym_1305 := div_ne_zero ha p0
  have f1 : ∀ x, M.Over x β → x.aux_sym_61 (a / p) = 0 := fun x hx => by rw [x.aux_eq_lem_10546 hC.aux_sym_7194 ha p0, (aux_sym_1112 x hx).2, sub_self]
  obtain ⟨c, c0, hc⟩ := hV.aux_lem_4866 (g1 β.1) aux_sym_1305
  have aux_sym_5270 : β ∉ S.aux_decl_114 → β.2.aux_sym_61 (M.red β.1 (c • (a / p))) = 0 := fun hβ => by
    have := hM.aux_lem_31969 hC hR g1 β aux_sym_1305
    rw [if_neg hβ, add_zero, hV.aux_sym_1826 hC hR _ hc] at this
    exact this.symm.trans (aux_eq_zero_lem_1620 f1)
  generalize hk : β.2.aux_sym_61 (M.red β.1 (c • (a / p))) = k at aux_sym_5270
  have aux_sym_9900 : M.v β.1 (M.par β ^ k) = 1 := by rw [map_zpow₀, h_step_27447, one_zpow]
  have u1 : M.v β.1 (c • (a / p) / M.par β ^ k) = 1 := by rw [map_div₀, hc, aux_sym_9900, div_one]
  have aux_sym_10939 : β.2.aux_sym_61 (M.red β.1 (c • (a / p) / M.par β ^ k)) = 0 := by
    rw [hV.aux_eq_lem_15086 hc.le aux_sym_9900, β.2.aux_eq_lem_10546 hC.aux_sym_7194 ((hV.aux_iff_lem_2068 hc.le).mp hc) ((hV.aux_iff_lem_2068 aux_sym_9900.le).mp aux_sym_9900),
      hV.aux_eq_lem_1979 h_step_27447, β.2.aux_eq_lem_11419 hC.aux_sym_7194 ((hV.aux_iff_lem_2068 h_step_27447.le).mp h_step_27447), (hM.par β).2.1, hk, mul_one, sub_self]
  have aux_sym_7933 := (β.2.aux_iff_lem_31 hC ((hV.aux_iff_lem_2068 u1.le).mp u1) (.inr aux_sym_10939.ge)).mpr aux_sym_10939
  have l1 := β.2.alg_hom_lem_99 hC (a := M.red β.1 (c • (a / p) / M.par β ^ k)) (.inr aux_sym_10939.ge)
  generalize β.2.val (M.red β.1 (c • (a / p) / M.par β ^ k)) = l at aux_sym_7933 l1
  have lb := b.aux_eq_lem_84 (inv_ne_zero aux_sym_7933)
  have aux_sym_7392 : algebraMap L Ω l⁻¹ ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero aux_sym_7933)
  refine ⟨(algebraMap L Ω l⁻¹ * c)⁻¹, k, m, _, inv_ne_zero (mul_ne_zero aux_sym_7392 c0), aux_sym_5270, m1,
    hU L Ω F t hB X b S M hM β (algebraMap L Ω l⁻¹ • (c • (a / p) / M.par β ^ k)) (fun x hx => ?_)
      (by rw [hV.aux_eq_lem_1998, lb, u1, one_mul]) ?_, ?_, fun x hx => (aux_sym_1112 x hx).1⟩
  · rw [Algebra.smul_def, x.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 aux_sym_7392,
      x.aux_eq_lem_10546 hC.aux_sym_7194 (smul_ne_zero c0 aux_sym_1305) (zpow_ne_zero _ x0), Algebra.smul_def,
      x.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 c0, f1 x hx, x.aux_eq_lem_11419 hC.aux_sym_7194 x0]
    by_cases hβ : β ∈ S.aux_decl_114
    · simp [aux_sym_5657 hβ x hx]
    · simp [aux_sym_5270 hβ]
  · have := β.2.aux_sym_1014 hC.aux_sym_7194 (β.2.aux_sym_1816 hC.fld_124 l⁻¹) l1
    rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ aux_sym_7933, map_one, ← hV.alg_hom_eq_lem_362 lb.le u1.le] at this
  · have := zpow_ne_zero k x0
    rw [hp, smul_div_assoc, smul_smul, mul_smul_comm, inv_smul_smul₀ (mul_ne_zero aux_sym_7392 c0)]
    field_simp

end aux_sym_5167.AuxNs6291.aux_sym_141
