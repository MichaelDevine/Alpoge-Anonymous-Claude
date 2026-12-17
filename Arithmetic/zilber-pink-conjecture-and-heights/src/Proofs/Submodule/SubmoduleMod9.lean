import Proofs.MvPolynomial.MvpolyMatrixSubmoduleNeZero8
import Proofs.Matrix.MatrixSubmoduleLinearMap83
import Proofs.Matrix.MatrixSubmoduleLinearMapMem12

set_option autoImplicit false
namespace AuxNs1671.Sc
open aux_sym_6671 AuxNs1671.AuxNs30 AuxNs1671.aux_sym_1764 Set
theorem aux_lem_27234 (a : AuxStruct182) (y : AuxStruct44) (aux_sym_10669 : aux_sym_924) (d : auxDef_4049) (t : auxDef_6380) (lc : compactDef_2) (aux_sym_10135 : finrankSubfieldComplexDef) (al : auxDef_11638) (aux_sym_1524 : auxDef_11238) (gp : auxDef_14198)
    (aux_sym_9054 : auxDef_4243) (fx : auxDef_13417) (im : linearMapComplexNormDef) (aux_sym_6886 : auxDef_8653) (em : auxDef_6233) : auxDef_6593 := by
  rintro n D μ₀ h₀ Γ _ ar ⟨U, μ, m, u1, aux_sym_8753, aux_sym_10939, rfl⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨l, aux_sym_10648, -, aux_sym_8790⟩ := aux_sym_7815.aux_lem_20276 a n D μ₀ h₀ g r B 𝔲 e U μ m u1 aux_sym_8753 aux_sym_10939
  refine aux_lem_10767 a y aux_sym_10669 d t lc aux_sym_10135 al aux_sym_1524 gp aux_sym_9054 fx im aux_sym_6886 h₀ e aux_sym_10648 (fun _ u => u.1) aux_sym_8790 ⟨μ, m, by simp⟩
    (fun s u p v => ⟨((aux_sym_1524 n D μ₀ h₀).2.1 p v.1).1 s (complex_mem_lem_27 u), ?_⟩) ar
  rw [aux_sym_6164.aux_sym_79 v.1 u, add_sub_right_comm]
  exact add_mem v.2 (Submodule.span_mono (image_mono aux_sym_8753) u)
end AuxNs1671.Sc
