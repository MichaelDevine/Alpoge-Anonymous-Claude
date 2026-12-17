import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_31277 : auxDef_8127 := by
  intro T hb hI h1 h2 h3 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM E μ hE f hf aux_sym_5952
  obtain ⟨s, hs, t, ht, hP⟩ := h1 L Ω F t₀ hB hg X b S M hM hE.aux_sym_1380 E hE.aux_sym_8482.1
  have aux_sym_4919 := h2 L Ω F t₀ hB X b S M hM.pre E μ 15 s t hE hP
  have nd : ∀ β ∈ E, β ∈ S.aux_decl_114 := fun β h => (Finset.mem_filter.mp (hE.aux_sym_8482.1 h)).1
  obtain ⟨u, hu, v, aux_sym_6589, e⟩ := h3 L Ω F t₀ hB X b S M hM.pre hE.aux_sym_1380 15 17 le_rfl s hP.mem.1 t hP.mem.2.1 hP.mem.2.2 μ
    hE.small.2.le (fun γ h => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact aux_sym_4919 γ 1 (M.ring T.aux_sym_6199.aux_sym_5632 γ).one_mem fun h' =>
        (h (h'.elim (nd γ) fun h' => S.aux_sym_1375.mp (nd _ h'))).elim) (μ • f) fun γ => by
      rw [smul_mul_assoc]
      refine aux_sym_4919 γ _ (((hb L Ω F t₀ hB X b S M hM.pre 32).1 f).mp hf γ) fun h => h.elim (aux_sym_5952 γ) fun h => ?_
      have := aux_sym_5952 _ h
      rwa [(hI L Ω F t₀ hB X b S M hM.pre γ).1, (T.loc.fld_450 L Ω F t₀ hB X b S M hM.pre γ
        (S.aux_sym_1375.mp (nd _ h))).1, Even.neg_pow (by decide)] at this
  rw [sq, mul_smul, e]
  exact aux_sym_10549 (aux_lem_1107 (.mulRight Ω u) (fun a h => aux_mem_lem_519 (by exact ⟨a, h, u, hu, rfl⟩)) hs)
    (aux_lem_1107 (.mulRight Ω v) (fun a h => aux_mem_lem_519 (by exact ⟨a, h, v, aux_sym_6589, rfl⟩)) ht)

end aux_sym_5167.AuxNs6225.Loc
