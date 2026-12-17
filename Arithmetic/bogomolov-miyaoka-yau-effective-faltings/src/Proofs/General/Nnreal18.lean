import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_decl_849 : auxDef_2147 := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := T.aux_sym_6199.aux_sym_5632
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have R := M.ring hC β
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have aux_sym_2778 : M.par (S.aux_sym_2786 β) ∈ M.ring hC β := by
    have := (hM.par (S.aux_sym_2786 β)).1
    rwa [M.aux_lem_29337] at this
  have ev : ∀ a ∈ M.AuxStruct4 β, ∀ a' ∈ M.AuxStruct4 β, M.ev β (a + a') = M.ev β a + M.ev β a' ∧
      M.ev β (a * a') = M.ev β a * M.ev β a' := fun a h a' h' => by
    simp only [AuxStruct285.ev]
    rw [hM.aux_sym_3771 _ _ _ h.2.1 h'.2.1, hM.aux_sym_6601 _ _ _ h.2.1 h'.2.1]
    exact ⟨aux_sym_9762.aux_lem_530 _ hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (hm.value β a h).1 (hm.value β a' h').1,
      aux_sym_9762.aux_lem_585 _ hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (hm.value β a h).1 (hm.value β a' h').1⟩
  have e0 : ∀ γ, M.ev γ (M.par γ) = 0 := fun γ =>
    (aux_sym_9762.aux_iff_lem_8 _ hC (hm.value γ _ (hM.par γ).1).1).mpr (.inr (hM.par γ).2.1.ge)
  refine ⟨fun a => ?_, ⟨0, (M.ring hC β).zero_mem, 0, (M.ring hC β).zero_mem, by simp⟩, ?_, ?_, ?_, fun c hc a ha => ?_,
    ev, fun hn a h a' h' => ?_⟩
  · simp only [auxDef_5431, M.aux_lem_29337, S.aux_sym_5386]
    constructor <;> rintro ⟨u, hu, v, aux_sym_6589, rfl⟩ <;> exact ⟨v, aux_sym_6589, u, hu, add_comm _ _⟩
  · rintro _ _ ⟨u, hu, v, aux_sym_6589, rfl⟩ ⟨u', hu', v', hv', rfl⟩
    exact ⟨u + u', (M.ring hC β).add_mem hu hu', v + v', (M.ring hC β).add_mem aux_sym_6589 hv', by ring⟩
  · rintro a ha _ ⟨u, hu, v, aux_sym_6589, rfl⟩
    exact ⟨a * u, (M.ring hC β).mul_mem ha hu, a * v, (M.ring hC β).mul_mem ha aux_sym_6589, by ring⟩
  · rintro _ ⟨u, hu, v, aux_sym_6589, rfl⟩
    have a1 := (M.ring hC β).mul_mem x1 hu
    have a2 := (M.ring hC β).mul_mem aux_sym_2778 aux_sym_6589
    refine ⟨(M.ring hC β).add_mem a1 a2, ?_⟩
    have : M.ev β (M.par (S.aux_sym_2786 β)) = 0 := (hm.eq_of_valuation_alg_hom_lem_11 (fun c hc => b.aux_eq_lem_84 hc) aux_sym_2778).trans (e0 _)
    rw [(ev _ a1 _ a2).1, (ev _ x1 _ hu).2, (ev _ aux_sym_2778 _ aux_sym_6589).2, e0, this]
    simp
  · rw [Algebra.smul_def]
    exact (M.ring hC β).mul_mem (M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hM.toAuxStruct159 β hc) ha
  · obtain ⟨c, -, c1, c2⟩ := (hM.par β).2.2 hn
    have a1 := (M.ring hC β).mul_mem x1 h
    have a2 := (M.ring hC β).mul_mem aux_sym_2778 h'
    have : M.v β.1 (M.par (S.aux_sym_2786 β)) < 1 := by
      have := congrArg (M.v β.1) c2
      rw [map_mul, (T.loc.coord L Ω F t hB X b S M hM β).2.2.1, one_mul, hM.ext] at this
      rwa [this]
    rw [hM.aux_sym_3771 _ _ _ a1.2.1 a2.2.1, hM.aux_sym_6601 _ _ _ x1.2.1 h.2.1, hM.aux_sym_6601 _ _ _ aux_sym_2778.2.1 h'.2.1,
      (hM.aux_sym_2057 _ _ this.le).mpr this, zero_mul, add_zero]

end aux_sym_5167.AuxNs6225.Loc
