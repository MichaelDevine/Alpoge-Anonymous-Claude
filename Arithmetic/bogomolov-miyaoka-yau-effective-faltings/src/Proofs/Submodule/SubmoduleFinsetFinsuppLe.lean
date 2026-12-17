import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

theorem AuxNs84.aux_le_lem_931 {k F : Type} [Field k] [Field F] [Algebra k F] (D : AuxNs84 k F)
    (h : ∀ P, 0 ≤ D P) : 0 ≤ D.aux_sym_377 := by
  unfold AuxNs84.aux_sym_377 Finsupp.sum
  exact Finset.sum_nonneg fun P _ => h P

theorem aux_lem_2164 : auxDef_2856 := by
  intro hD aux_sym_5944 hI hM k F _ _ _ _ E hE
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra aux_sym_706
  rw [hI k F] at hf
  have hnn : 0 ≤ (aux_decl_448 k f + E).aux_sym_377 := by
    apply AuxNs84.aux_le_lem_931
    intro P
    rw [Finsupp.add_apply, aux_sym_171 aux_sym_5944 aux_sym_706]
    have := (hf P).resolve_left aux_sym_706
    omega
  rw [AuxNs84.aux_lem_25787, hD k F f aux_sym_706] at hnn
  omega

end aux_sym_5167.AuxNs6291
