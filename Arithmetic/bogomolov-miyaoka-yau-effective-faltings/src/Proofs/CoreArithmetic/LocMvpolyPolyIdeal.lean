import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem mvpolyPolyIdealDef_162 : IsMatrixLinearEqPred256 := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have R := M.ring hC β
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have core_arithmetic_le_lem_1694 : M.par (S.matrix_linear_eq_lem_3368 β) ∈ M.ring hC β := by
    have := (hM.par (S.matrix_linear_eq_lem_3368 β)).1
    rwa [M.artin_galois_iff_lem_772] at this
  have ev : ∀ a ∈ M.CoreArithmeticNs16 β, ∀ a' ∈ M.CoreArithmeticNs16 β, M.ev β (a + a') = M.ev β a + M.ev β a' ∧
      M.ev β (a * a') = M.ev β a * M.ev β a' := fun a h a' h' => by
    simp only [CoreArithmeticNs3360.ev]
    rw [hM.zmod_le_lem_42 _ _ _ h.2.1 h'.2.1, hM.zmod_le_lem_74 _ _ _ h.2.1 h'.2.1]
    exact ⟨Place.artin_galois_mem_lem_22 _ hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (hm.value β a h).1 (hm.value β a' h').1,
      Place.artin_galois_mem_lem_24 _ hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (hm.value β a h).1 (hm.value β a' h').1⟩
  have e0 : ∀ γ, M.ev γ (M.par γ) = 0 := fun γ =>
    (Place.matrix_linear_iff_lem_4 _ hC (hm.value γ _ (hM.par γ).1).1).mpr (.inr (hM.par γ).2.1.ge)
  refine ⟨fun a => ?_, ⟨0, (M.ring hC β).zero_mem, 0, (M.ring hC β).zero_mem, by simp⟩, ?_, ?_, ?_, fun c hc a ha => ?_,
    ev, fun hn a h a' h' => ?_⟩
  · simp only [IsMatrixLinearExistsPred226, M.artin_galois_iff_lem_772, S.prop_fld_1118]
    constructor <;> rintro ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ <;> exact ⟨v, core_arithmetic_eq_lem_15176, u, hu, add_comm _ _⟩
  · rintro _ _ ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ ⟨u', hu', v', hv', rfl⟩
    exact ⟨u + u', (M.ring hC β).add_mem hu hu', v + v', (M.ring hC β).add_mem core_arithmetic_eq_lem_15176 hv', by ring⟩
  · rintro a ha _ ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩
    exact ⟨a * u, (M.ring hC β).mul_mem ha hu, a * v, (M.ring hC β).mul_mem ha core_arithmetic_eq_lem_15176, by ring⟩
  · rintro _ ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩
    have a1 := (M.ring hC β).mul_mem x1 hu
    have a2 := (M.ring hC β).mul_mem core_arithmetic_le_lem_1694 core_arithmetic_eq_lem_15176
    refine ⟨(M.ring hC β).add_mem a1 a2, ?_⟩
    have : M.ev β (M.par (S.matrix_linear_eq_lem_3368 β)) = 0 := (hm.combinatorics_graph_eq_lem_5750 (fun c hc => b.core_arithmetic_le_lem_50 hc) core_arithmetic_le_lem_1694).trans (e0 _)
    rw [(ev _ a1 _ a2).1, (ev _ x1 _ hu).2, (ev _ core_arithmetic_le_lem_1694 _ core_arithmetic_eq_lem_15176).2, e0, this]
    simp
  · rw [Algebra.smul_def]
    exact (M.ring hC β).mul_mem (M.core_arithmetic_mem_lem_1034 hC hM.toCoreArithmeticNs1792 β hc) ha
  · obtain ⟨c, -, c1, c2⟩ := (hM.par β).2.2 hn
    have a1 := (M.ring hC β).mul_mem x1 h
    have a2 := (M.ring hC β).mul_mem core_arithmetic_le_lem_1694 h'
    have : M.v β.1 (M.par (S.matrix_linear_eq_lem_3368 β)) < 1 := by
      have := congrArg (M.v β.1) c2
      rw [map_mul, (T.loc.coord L Ω F t hB X b S M hM β).2.2.1, one_mul, hM.ext] at this
      rwa [this]
    rw [hM.zmod_le_lem_42 _ _ _ a1.2.1 a2.2.1, hM.zmod_le_lem_74 _ _ _ x1.2.1 h.2.1, hM.zmod_le_lem_74 _ _ _ core_arithmetic_le_lem_1694.2.1 h'.2.1,
      (hM.core_arithmetic_eq_zero_lem_196 _ _ this.le).mpr this, zero_mul, add_zero]

end Arithmetic2.Parshin.Loc
