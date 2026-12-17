import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

open scoped Classical

theorem aux_lem_30523 (hFE : auxDef_7911) {k F : Type} [Field k] [Field F] [Algebra k F] [hK : AuxNs699 k F] :
    Nonempty (Frame k F) := by
  obtain ⟨x, hx, -⟩ := hK.aux_sym_1031
  have hnc : ∀ c : k, x ≠ algebraMap k F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hFE k F x hnc
  exact ⟨⟨x, D, hD⟩⟩

theorem AuxNs84.finsupp_eq_lem_38 {k F : Type} [Field k] [Field F] [Algebra k F] (P : aux_sym_9762 k F) (n : ℤ) :
    AuxNs84.aux_sym_377 (Finsupp.single P n : AuxNs84 k F) = n := by
  unfold AuxNs84.aux_sym_377
  exact Finsupp.sum_single_index rfl

theorem aux_lem_26705 : auxDef_7330 := by
  intro h_step_10213 h_step_41128 hDN h_step_51169 h_step_8232 hI h_step_3639 aux_sym_5944 hM hFE hIP
  have h_step_1583 : finrankDef_48 := by
    intro k F _ _ _ _ E hE
    obtain ⟨Φ⟩ := aux_lem_30523 hFE (k := k) (F := F)
    have h := h_step_10213 k F Φ E
    have h_step_4225 : (Φ.K - E).aux_sym_377 < 0 := by
      rw [AuxNs84.aux_lem_22815, h_step_41128 k F Φ]; omega
    rw [hDN k F _ h_step_4225, finrank_bot] at h
    push_cast at h
    omega
  refine ⟨h_step_1583, ?_, ?_⟩
  · intro k F _ _ _ _ E P hE
    have h1 := h_step_1583 k F E (by omega)
    have h2 := h_step_1583 k F (E - Finsupp.single P 1) (by rw [AuxNs84.aux_lem_22815, AuxNs84.finsupp_eq_lem_38]; omega)
    rw [AuxNs84.aux_lem_22815, AuxNs84.finsupp_eq_lem_38] at h2
    omega
  · intro k F _ _ _ _ E hE
    have := hIP k F
    obtain ⟨P⟩ : Nonempty (aux_sym_9762 k F) := inferInstance
    set A : AuxNs84 k F := E - (E.aux_sym_377 + 1) • Finsupp.single P 1 with hA
    have h_step_29732 : A.aux_sym_377 = -1 := by
      rw [hA, AuxNs84.aux_lem_22815, AuxNs84.aux_lem_9692, AuxNs84.finsupp_eq_lem_38]; ring
    have h_step_6701 : A ≤ E := by
      intro Q
      rw [hA, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      have : 0 ≤ (Finsupp.single P (1 : ℤ)) Q := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      nlinarith
    have h := h_step_8232 k F A E h_step_6701
    rw [hDN k F A (by omega), finrank_bot, AuxNs84.aux_lem_22815, h_step_29732] at h
    push_cast at h
    omega

end aux_sym_5167.AuxNs6291
