import Proofs.IntermediateField.IntermediateFieldMatrixFinrank12
import Proofs.Matrix.MatrixSubmoduleLinearMap66
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs64.AuxNs1728
open Matrix

theorem aux_sym_4618 (bs : auxDef_369) (aux_sym_6313 : aux_sym_122) (al : auxDef_9491) (aux_sym_3939 : F.compactDef_3) (aux_sym_5655 : F.AuxNs5713) : auxDef_5158 := fun D M M0 aux_sym_7414 t x => by
  obtain ⟨U, u, s, sp⟩ := aux_sym_2962.MatrixSubmoduleNs20.aux_sym_2926 bs aux_sym_6313 al aux_sym_3939 aux_sym_5655 D M M0 aux_sym_7414
  have top := ((aux_sym_5655 D ⊤ _).2 t).2.2 U _ u.1 fun y hy => s.ge hy.1
  refine Submodule.span_le.2 ?_ (sp x (top trivial))
  rintro _ ⟨γ, g, rfl⟩
  refine sub_mem (Submodule.subset_span ⟨γ, g, rfl⟩) (Submodule.subset_span ⟨1, one_mem (D.aux_sym_5807 M), ?_⟩)
  simp [aux_sym_5088]

end aux_sym_6671.AuxNs64.AuxNs1728
