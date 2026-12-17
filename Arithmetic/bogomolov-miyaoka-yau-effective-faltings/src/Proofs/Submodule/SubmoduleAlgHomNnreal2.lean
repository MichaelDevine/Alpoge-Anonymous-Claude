import Proofs.Finsupp.FinsuppMod
import Proofs.General.AuxModule80

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs105

open Module
open scoped NNReal Classical

open AuxNs6143 in
theorem aux_lem_23424 : aux_decl_563 → AuxNs3464 → auxDef_4424 → AuxNs105.auxDef_12398 := by
  intro G K N L Ω F _ _ _ _ _ _ t ht hg C
  have W := (AuxNs6143.done G K).1
  have aux_sym_4243 := fun γ : Ω ≃ₐ[C.N.1] Ω => (W.fld_695 Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.aux_sym_1933 γ⟩ (C.fix γ)).2
  obtain ⟨r, e, he, li, inv, -⟩ := aux_lem_4351 G.fld_761 L Ω F t ht hg C (C.X.R 1 0) (G.aux_sym_5632.fld_1753 _ _ _)
    fun γ => (aux_sym_4243 γ).1 1
  refine ⟨fun b => (aux_lem_8779 G K N W.aux_sym_5384 L Ω F t ht hg C b 1 zero_le_one).1, C.N, r, e, he,
    fun γ b b' h a => ((aux_sym_4243 γ).2 1 b.1 b'.1 h _).trans (congrArg _ ?_),
    aux_lem_33135 G K N W.aux_sym_5384 (aux_lem_15821 G.aux_sym_5632) (aux_lem_17891 G K.gaussSum) L Ω F t ht hg C 1 zero_le_one r e li
      fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩⟩
  simp only [map_sum, Algebra.smul_def, map_mul, C.aux_sym_1933, inv]

end aux_sym_5167.AuxNs6291.AuxNs105
