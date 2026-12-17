import Proofs.MvPolynomial.MvpolyMatrixDet234
import Proofs.MvPolynomial.MvpolyMatrixDet232
import Proofs.Matrix.MatrixFinrankSubmodule27
import Proofs.Matrix.MatrixDetRingHom47

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open Matrix Complex aux_sym_9078 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (aux_sym_5458 g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

theorem aux_lem_15998 (H : AuxNs165) (st : mvpolySubgroupComplexDef_13) (aux_sym_5344 : matrixNormDef) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_8407 : aux_sym_10729) (hb : aux_sym_7922) (aux_sym_2324 : matrixSubgroupComplexDef_3) : subgroupDef_44 H := by
  intro g n M c 𝒯 G D Γ h hh
  obtain ⟨f, hf, e⟩ := aux_sym_7877.iff_of_subgroup_complex_lem_4 H st aux_sym_5344 aux_sym_8407 aux_sym_2324 G (hb g _ M c 𝒯 G) D (Γ := Γ) (aux_sym_5986 := aux_sym_5986 H Γ n) (fun _ a => a.1.1)
    (fun γ₀ a x => by simpa only [Int.cast_zero, zero_smul] using aux_sym_10787 (n := n) H a x) hh
  refine ⟨f, hf, fun p hp => (e p hp).trans (exists_congr fun γ => and_congr_right fun a => ?_)⟩
  obtain ⟨x, t, k⟩ := aux_sym_8085 H aux_sym_2324 a hp
  have m := (aux_sym_3387 H aux_sym_2324 hp).1
  exact (aux_lem_28813 hh ((aux_iff_lem_1136 H aux_sym_8362 D (H.aux_sym_7798 a.1.1 m) (aux_sym_3387 H aux_sym_2324 x).1).2 ⟨1, one_mem _, t, by
    rw [aux_sym_918.aux_sym_324 H.aux_sym_1247, k, eq_of_complex_lem_1010 H a.1.1 m]⟩)).symm

theorem aux_sym_1525 (aux_sym_1305 : AuxNs6594) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) (aux_sym_9427 : auxDef_12317)
    (aux_sym_8388 : complexEventuallyNhdsDef_8) (tr : auxDef_13267) (aux_sym_8407 : aux_sym_10729) (go : auxDef_1748) (hb : aux_sym_7922) (mu' : auxDef_8166) (aux_sym_10135 : auxDef_9635) (al : schemeFinrankDef) (aux_sym_10622 : complexDef_390) : auxDef_3938 :=
  have H : AuxNs165 := ⟨aux_sym_1305.fld_1768, aux_sym_1305.fld_1605, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩
  aux_lem_32894 H (aux_lem_14128 aux_sym_1305.fld_1768) aux_sym_8362 aux_sym_1305 aux_sym_4723 tr aux_sym_8407 go hb mu' aux_sym_10135 al aux_sym_10622 (aux_sym_9922 aux_sym_1305 m1 aux_sym_1112 aux_sym_9946 aux_sym_3185 aux_sym_8362 aux_sym_4723 aux_sym_6905 aux_sym_9427 aux_sym_8388 aux_sym_8407 hb)
    (aux_lem_15998 H aux_sym_1305.fld_245 aux_sym_1305.fld_1586 aux_sym_8362 aux_sym_8407 hb (aux_lem_14128 aux_sym_1305.fld_1768))

end aux_sym_2832.aux_sym_220
